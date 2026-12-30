# Spectral sets in cyclic groups of order four times two prime powers

**Research preprint · v1 · 30 December 2026** · [PDF, 30 pages](manuscript.pdf) · [Overview](OVERVIEW.md) · [LaTeX](tex/paper.tex) · [Checks and reproduction](VERIFICATION.md)

**Sepehr Karimi** ([@ksepehr](https://github.com/ksepehr)) directed the research. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical arguments, wrote the manuscripts and partial Lean formalizations, and conducted the internal AI reviews.

This is a proposed proof for independent review. No human peer review, global priority or full formal verification is claimed.

Let $p,q$ be distinct odd primes and $a,b\ge1$. In the cyclic group of order $4p^a q^b$, fix a spectrum $Y$. Can the **same** set of translations tile the group with every set having spectrum $Y$?

The paper proposes an affirmative answer for this family. Its main theorem treats spectral pairs of cardinality **divisible by four**. It asserts reflected digit positions for the two partners and a first-difference condition. It also says that all sixteen choices of one residue class modulo four on each side give spectral pairs on the odd part. This is a spectrum-to-tiling statement for the indicated groups. The unrestricted cyclic problem and the real-line problem remain outside the claim.

## What uses earlier work

* The [all-sizes corollary](tex/theorem.tex) uses [Liang’s size-two-modulo-four result](https://github.com/LingYi-Liang/four-cyclic-checks/blob/253f98bbe0abaed69aae5b16ba35f40227436b47/OrderFour/TheoremOne.lean#L21-L29). For odd sizes it uses [Cui’s projection](https://doi.org/10.5281/zenodo.25177122) and the two-prime theorem. Cui also gives a common complement whenever the cardinality has at most two distinct prime divisors.
* [Liang’s replacement argument](https://doi.org/10.5281/zenodo.25594049) already yields all sixteen section pairs when an odd exponent is one. The three-square case has a [formal common-complement result](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Fuglede/Main.lean#L29-L39). [Wang’s §9](https://doi.org/10.5281/zenodo.25735658) covers further extensive ranges. The paper seeks uniform coverage and the section conclusion for the original partners.

## Scope of the checks

Lean checks a [partial Gram matrix calculation](lean/packets/PacketGram.lean) and two **conditional** exclusions. [The positive sign](lean/packets/PacketObstruction.lean#L153) uses weighted frame and rank hypotheses together with orbit-sum and mixed-column conditions. [The negative sign](lean/packets/PacketNegative.lean#L343) uses the prescribed initial populations, weights and finite-tree rules. Constructing these inputs from a spectral pair, the main theorem and the all-sizes corollary are paper arguments.

## Version and reproduction

The [file manifest](SHA256SUMS) covers the PDF, source files, formal statements and proofs, replay scripts and [local verification summary](evidence.json). Cite the version and the Git commit containing these files. The [bibliography](tex/references.tex) gives the primary references.
