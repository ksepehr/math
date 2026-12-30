# Small mean squares at exceptional cutoffs in the binary Erdős–Fuchs problem

**Research preprint · v1 · 30 December 2026** · [PDF, 41 pages](manuscript.pdf) · [Overview](OVERVIEW.md) · [LaTeX](tex/paper.tex) · [Checks and reproduction](VERIFICATION.md)

**Sepehr Karimi** ([@ksepehr](https://github.com/ksepehr)) directed the research. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical arguments, wrote the manuscripts and partial Lean formalizations, and conducted the internal AI reviews.

This is a proposed proof for independent review. No human peer review, global priority or full formal verification is claimed.

Does the binary mean-square error have a positive lower bound after normalization at **every** sufficiently large cutoff? This preprint proposes a counterexample to the binary case of [Chen and Tang’s Conjecture 1.5](https://www.impan.pl/shop/en/publication/transaction/download/product/83084#page=4).

For each positive function $G(x)$ tending to infinity, the proposed construction gives one infinite set $A$ of nonnegative integers with

$$
\liminf_{X\to\infty} X^{-3/2}\int_0^X |R_A(t)-t|^2\,dt=0,\qquad
\left|A(x)-2\sqrt{x/\pi}\right|\le G(x)
$$

where the counting bound holds for all sufficiently large $x$. The count $R_A(t)$ includes ordered pairs with sum at most $t$, including the diagonal. One can also require $R_A(x)=x+o(x)$. Lower bounds at arbitrarily large cutoffs remain compatible with this assertion.

## What distinguishes the results

* [§§4–8](tex/carrier.tex) and §§25–29 of our preprint *Small prefix maxima for binary additive representations* share substantial arguments and text, including the delayed square root, finite-field masks and [localization](tex/localization.tex). The prefix result would also imply a vanishing lower limit for the normalized mean square. The present paper separately controls $A(x)$ for every prescribed divergent allowance.
* [§12](tex/converse.tex) proposes a converse at a single cutoff in terms of the root mean square of the counting discrepancy, even for locally finite sequences of nonnegative reals. It is independent of the construction. [García-Argüelles, pp. 4 and 21, reference 17](https://hexagonmath.org/pdf/2612.11532v2#page=4) mentions an unpublished result about sharp cutoffs and close pairs. Its scope is unclear. **We make no priority claim for this converse.**

## Scope of the checks

The Lean proof of [finite line sums and phase identities](lean/line/chen-tang/Line.lean) is shared with the prefix paper. It uses explicit hypotheses on the finite data. The continuous construction, rounding, limiting argument and converse are paper arguments.

## Version and reproduction

The [file manifest](SHA256SUMS) covers the PDF, source files, formal statements and proofs, replay scripts and [local verification summary](evidence.json). Cite the version and the Git commit containing these files. The [bibliography](tex/references.tex) gives the primary references.
