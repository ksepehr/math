# Eventually constant representation counts for positive linear forms

**Research preprint · v1 · 30 December 2026** · [PDF, 36 pages](manuscript.pdf) · [Overview](OVERVIEW.md) · [LaTeX](tex/paper.tex) · [Checks and reproduction](VERIFICATION.md)

**Sepehr Karimi** ([@ksepehr](https://github.com/ksepehr)) directed the research. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical arguments, wrote the manuscripts and partial Lean formalizations, and conducted the internal AI reviews.

This is a proposed proof for independent review. No human peer review, global priority or full formal verification is claimed.

For which positive integer weights can one infinite set of nonnegative integers give exactly the same number of ordered representations of every sufficiently large integer?

**Proposed criterion.** For at least two weights, this happens exactly when the weights are distinct powers of a single integer base $q\ge2$, one weight is $1$, and the exponents tile the integers by translation. Each position is labelled and entries may repeat. The eventual constant is allowed to depend on the set.

For example, $1,2,32$ have exponents $0,1,5$ in base two. They occupy the three different residue classes modulo three. Repairing one missing initial position creates two spare binary choices and gives four representations from 136 onward.

The preprint addresses the **positive-coefficient case** of [Sárközy–Sós 7.1](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=17). The signed case remains separate. Theorems 2–4 concern attainable constants, the inverse problem for prescribed eventually periodic counts, and all witnessing sets.

## Reading the proof

* [§2](tex/digits.tex) constructs the set from a tiling. For related constructions and obstructions see the [discussion in §1](tex/problem.tex), including Kiss–Sándor, Táfula and Johnson.
* [§5](tex/planes.tex) uses a uniform logarithmic bound to rule out positive density of nonzero integer exponents on a valuation plane. It gives a direct argument and explains a shorter route using [Levin’s finite moment estimate](https://www.impan.pl/shop/publication/transaction/download/product/86822#page=9). The normal limit has substantial precedents.
* [§6](tex/rays.tex) applies this estimate to a product retaining every factor group in a selected plane. Keeping whole groups preserves the real logarithmic estimate. Bounded coefficients come from induction. The support lies in finitely many translates of the plane. [§§7–8](tex/axes.tex) then compare orders at roots of unity and [force one common base](tex/slopes.tex).

## Scope of the checks

Lean proves [sufficiency](lean/digits/supplement/TilingStatement.lean), the [digit count](lean/digits/supplement/Excess.lean), the [four-count example](lean/digits/weighted/Example.lean) and [Proposition 5.1](lean/plane/proof/PlaneGrowth.lean) from its stated hypotheses. The [valuation-plane supplement](lean/plane/README.md) explains the complete formal proof of that proposition. The §6 application, the full necessity direction and the later classifications are paper arguments. The formal example does not rule out smaller constants.

## Version and reproduction

The [file manifest](SHA256SUMS) covers the PDF, source files, formal statements and proofs, replay scripts and [local verification summary](evidence.json). Cite the version and the Git commit containing these files. The [bibliography](tex/references.tex) gives the primary references.
