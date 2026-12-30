#!/usr/bin/env python3
"""Verify the accompanying Lean snapshot in a prebuilt Mathlib environment.

Sepehr Karimi directed the work. OpenAI Codex (GPT-6.3 Astra) developed
the mathematics and formalization and prepared this replay and review.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = "leanprover/lean4:v4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PINS = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
FLAGS = ["-j2", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false"]

# This diagnostic is compiled after the unmodified proof files. It visits the
# actual local object-file constants, including private and generated ones.
INSPECT = r"""
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let wanted : List String := @@MODULES@@
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if wanted.contains name.toString then
      for ci in data.constants do
        pending := pending.push ci.name
        let kind := match ci with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .axiomInfo _ => "axiom"
        let deps ← collectAxioms ci.name
        if ci.isUnsafe || ci.isPartial || kind == "axiom" || !deps.all allowed.contains then
          throwError "rejected {ci.name} {kind} {deps}"
        IO.println s!"{name}\t{kind}\t{ci.name}\t{deps}"
  let mut seen : NameSet := {}
  let mut actual : NameSet := {}
  while !pending.isEmpty do
    let c := pending.back!
    pending := pending.pop
    if !seen.contains c then
      seen := seen.insert c
      let some ci := env.checked.get.find? c | throwError "missing {c}"
      if ci.isUnsafe || ci.isPartial then
        throwError "unexpected unsafe or partial dependency {c}"
      if let .axiomInfo _ := ci then
        unless allowed.contains c do throwError "unexpected axiom {c}"
        actual := actual.insert c
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then pending := pending.push d
  IO.println s!"Direct closure {seen.toList.length} constants {actual.toArray.qsort Name.lt}"
"""

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def run(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    require(p.returncode == 0, p.stdout or "Command failed: " + " ".join(map(str, args)))
    return p.stdout.strip()

def configure(args):
    project = args.project.resolve()
    require((project / "lean-toolchain").read_text().strip() == VERSION,
            "Expected " + VERSION)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env["LEAN_NUM_THREADS"] = "2"
    root = args.toolchain or Path(run(["lean", "--print-prefix"], project, env))
    tools = root.resolve() / "bin"
    # leanchecker starts another lean process by name. Pin that process too.
    env["PATH"] = os.pathsep.join([str(tools), env.get("PATH", os.defpath)])
    require(run([tools / "lean", "--short-version"], project, env) == "4.33.1",
            "Unexpected Lean version")
    require(run([tools / "lean", "--githash"], project, env) == COMMIT,
            "Unexpected Lean build")
    print(VERSION, COMMIT)
    libs = []
    for name, rev in PINS.items():
        dep = project / ".lake" / "packages" / name
        if name == "mathlib" and not dep.exists():
            dep = project
        git = ["git", "--no-optional-locks"]
        require(run(git + ["rev-parse", "HEAD"], dep, env) == rev,
                "Wrong revision for " + name)
        run(git + ["diff", "--quiet", "--no-ext-diff", "HEAD", "--"], dep, env)
        print(name, rev, "tracked files match")
        lib = dep / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libs.append(str(lib.resolve()))
    print("lean", *FLAGS)
    return tools, libs, env

def source_names(text):
    # A convenience index for the syntax used in this fixed snapshot. Trust
    # checks above operate on *all* module constants and do not use this index.
    namespaces = []
    for i, line in enumerate(text.splitlines(), 1):
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        if line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        m = re.match(r"(?:@\[simp\] )?(private )?(theorem|def|abbrev|structure) ([^\s:(]+)", line)
        if m:
            yield i, bool(m[1]), m[2], ".".join(namespaces + [m[3]])

def audit(group, stage, config, quick):
    tools, libs, env = config
    paths = [str(stage)] + libs
    require(all(os.pathsep not in p for p in paths), "Unsupported path separator")
    env = dict(env, LEAN_PATH=os.pathsep.join(paths))
    def lean(*args):
        return run([tools / "lean", *FLAGS, *args], stage, env)

    mods, declared = [], {}
    print("\n==", group["title"], "==")
    for rel, digest in group["sources"].items():
        src = HERE / rel
        data = src.read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, "Hash mismatch for " + rel)
        print(digest, rel, flush=True)
        name = src.stem
        require(re.fullmatch("[a-zA-Z][a-zA-Z0-9]*", name) and name not in mods, rel)
        text = data.decode("utf-8")
        imports = re.findall(r"^import (.+)$", text, re.M)
        require(imports and all(i.startswith("Mathlib.") or i in mods for i in imports),
                "Unexpected import in " + rel)
        mods.append(name)
        for line, private, kind, ident in source_names(text):
            key = name, ident
            require(key not in declared, "Duplicate in declaration index: " + ident)
            declared[key] = (line, private, kind)
        (stage / src.name).write_bytes(data)
        report = lean("-o", name + ".olean", src.name)
        if report:
            print(report)

    # The last module in each chain imports all preceding ones transitively.
    last = mods[-1]
    if not quick:
        print("Running leanchecker --fresh", last, flush=True)
        print(run([tools / "leanchecker", "-v", "--fresh", last], stage, env))
    check = "import " + last + "\n" + INSPECT.replace("@@MODULES@@", json.dumps(mods))
    (stage / "Inspect.lean").write_text(check, encoding="utf-8")
    rows = lean("Inspect.lean").splitlines()
    closure = rows.pop()
    require(re.fullmatch(r"Direct closure [1-9][0-9]* constants #\[propext, Classical\.choice, Quot\.sound\]", closure),
            "Unexpected dependency report: " + closure)
    seen = {}
    for row in rows:
        module, tag, ident, deps = row.split("\t")
        actual = re.sub(r"^_private\." + re.escape(module) + r"\.\d+\.", "", ident)
        key = module, actual
        if key in declared:
            line, private, kind = declared[key]
            expected = {"abbrev": "def", "structure": "inductive"}.get(kind, kind)
            require(tag == expected and private == (actual != ident) and key not in seen,
                    "Mismatch at " + ident)
            seen[key] = deps
    require(set(seen) == set(declared), "Missing names: " + str(set(declared) - set(seen)))
    require(set(mods) == {m for m, _ in seen}, "Missing module in import chain")
    counts = collections.Counter(kind for _, _, kind in declared.values())
    require(counts == group["counts"], "Unexpected counts: " + str(counts))
    print("Axiom dependencies of source declarations")
    for key, (line, private, kind) in declared.items():
        print(f"{key[0]}.lean:{line}", "private " * private + kind, key[1], seen[key])
    print("PASS", len(rows), "module constants audited, including generated declarations")
    print(closure)
    print("Source declarations", json.dumps(counts, sort_keys=True))
    print("Endpoint types")
    queries = ["import " + last] + ["#check @" + name for name in group["endpoints"]]
    (stage / "Types.lean").write_text("\n".join(queries) + "\n", encoding="utf-8")
    print(lean("Types.lean"))
    return {key[1]: deps for key, deps in seen.items()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Pinned Mathlib or Lake project directory")
    parser.add_argument("--toolchain", type=Path, help="Installed Lean root containing bin/")
    parser.add_argument("--quick", action="store_true", help="Skip leanchecker --fresh")
    args = parser.parse_args()
    config = configure(args)
    groups = json.loads((HERE / "sources.json").read_text(encoding="utf-8"))
    results = []
    for g in groups:
        with tempfile.TemporaryDirectory(dir=HERE, prefix=".replay-") as d:
            result = audit(g, Path(d), config, args.quick)
        if "compare" in g:
            ns = g["namespace"]
            refs = results[g["compare"]]
            require(result == {k: v for k, v in refs.items() if k.startswith(ns)},
                    "Axiom reports differ for " + ns)
            print("PASS matching named declarations and axiom sets in", ns)
        results.append(result)
    print("\nPASS", "quick replay, omitted leanchecker" if args.quick else "full replay")

if __name__ == "__main__":
    main()
