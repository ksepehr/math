# Reproducing the local checks

**Research preprint · v1 · 30 December 2026** · [Claim and limitations](README.md) · [Structured results](evidence.json)

Each check concerns a finite test or a formal statement under its hypotheses. The [source indexes](#lean-replay) give individual hashes and endpoint names. The remaining mathematical arguments require independent review.

## Files and PDF

Use Python 3.10 or newer, pdfLaTeX and the packages imported by [paper.tex](tex/paper.tex). Run these commands from the directory containing this page.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB build.py
cmp manuscript.pdf recompiled.pdf
python3 -ISB checks/verify.py
```

On Linux, `sha256sum -c SHA256SUMS` also works. Two local builds with pdfTeX 1.40.29 in TeX Live 2026 gave SHA-256 `2b42d60e6c9cba5cd7b5edfd8482c99cad21115cdae011e336e57cd236e754cf`. Package or font differences can change the PDF bytes. The [finite test](checks/verify.py) uses only the Python standard library.

## Lean replay

| Group | Terminal module | Sources | Local constants | Dependency closure | Check date (UTC) |
| --- | --- | ---: | ---: | ---: | --- |
| [Digit construction](lean/digits/sources.json) | `Excess` | 4 | 102 | 8915 | 2026-12-30 |
| [Subquadratic square mass on a valuation plane](lean/plane/sources.json) | `PlaneGrowth` | 29 | 589 | 57313 | 2026-12-29 |

The formalization of Proposition 5.1 uses the direct row method. See the [analytic supplement](lean/plane/README.md) for its differences from the paper. There is no formal claim here about the application in §6.

Use [Lean 4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) with a prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and the dependency revisions in [evidence.json](evidence.json). In that checkout, use the pinned toolchain and run `lake build Mathlib` to prepare the imports if needed. Use Git checkouts with unchanged tracked files and the normal Lake layout. A project with that Mathlib checkout under `.lake/packages/mathlib` also works.

Set `TOOLCHAIN` to the absolute installation directory containing `bin/lean` and `bin/leanchecker`. Set `PROJECT` to the absolute path of the prepared checkout or project. Run from a writable copy of the preprint directory.

```sh
python3 -IB lean/digits/replay.py --toolchain "$TOOLCHAIN" "$PROJECT"
python3 -IB lean/plane/replay.py --toolchain "$TOOLCHAIN" "$PROJECT"
```

Each script checks the toolchain, package revisions and source hashes, compiles the local modules with warnings as errors, then runs `leanchecker --fresh`. Check for `PASS full replay`. Inspect the displayed types and axiom reports.

The audit covers generated local declarations and traverses dependencies in types and bodies. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axioms in the reported closures. The two passes share Lean’s kernel implementation. They trust the installed binaries, local environment and prebuilt dependency objects. The scripts do not authenticate cached objects by rebuilding the toolchain.
