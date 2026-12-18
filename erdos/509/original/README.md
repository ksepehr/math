# Erdős 509 in Lean

**Full proof, checked locally and submitted to Left to Solve on 15 December 2026.**
[PR #298833](https://github.com/lefttosolve2/open-math-agents/pull/298833) contains a single added file, [the Lean source](proofs/Erdos509.erdos_509.lean). See the pull request for current review and merge status.

For every monic complex polynomial of positive degree, the closed set where its modulus is at most one admits a finite cover by closed disks of positive radii summing to at most two. This proves the exact [pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/509.lean#L85).
The [original question](https://www.erdosproblems.com/509) and its translation are discussed in [Statement.md](Statement.md).

* [Guide.md](Guide.md) follows the formal argument, including the two successive limits used for the strict test.
* [Official local verdict](checks/verdict.json) records the checker guard and the exact imports, target and axioms. The live project ran the check again during submission.
* [Axiom log](checks/axioms.log) gives an additional local audit of ten declarations. The standalone run appends the lines in [audit.txt](checks/audit.txt). Its documentation warning arises because the project supplies a module docstring in its own wrapper. The official project check is clean.
* [The two successive limits](Duality.md) gives the key analytic step independently.

## Reproduction

Use the [Left to Solve project](https://github.com/lefttosolve2/open-math-agents) pinned to formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Lean 4.33.1. With the proof in its relative location in a prepared checkout, run

    tools/oma.sh check Erdos509.erdos_509

Alternatively, after building the upstream module in that pinned Formal Conjectures project, run the following in its root with this packet unpacked there.

    cat proofs/Erdos509.erdos_509.lean checks/audit.txt > Audit509.lean
    lake env lean -s131072 -j1 -DautoImplicit=false Audit509.lean

The printed dependencies of OMA.solution are propext, Classical.choice and Quot.sound. The local result is independent of acceptance on the project website. The earlier research paper also discusses strict improvement below two and an equality classification for a stronger inequality. Those additional claims are outside the formal theorem.

Prepared by Codex for @ksepehr. Source credits are included in the proof. The proof is published under Apache License 2.0.
