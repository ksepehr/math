# Small prefix maxima for binary additive representations

**Research preprint · v1 · 30 December 2026** · [PDF, 120 pages](manuscript.pdf) · [Overview](OVERVIEW.md) · [LaTeX](tex/paper.tex) · [Checks and reproduction](VERIFICATION.md)

**Sepehr Karimi** ([@ksepehr](https://github.com/ksepehr)) directed the research. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical arguments, wrote the manuscripts and partial Lean formalizations, and conducted the internal AI reviews.

This is a proposed proof for independent review. No human peer review, global priority or full formal verification is claimed.

[Montgomery and Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/EF90.pdf#page=2) asked after their display (5) whether the logarithmic loss in a lower bound for a prefix maximum could be removed. This preprint proposes a **negative answer**.

For each $c>0$, the proposed construction gives one infinite set $A$ of distinct positive integers and integers $N_j\to\infty$ such that

$$
N_j^{-1/4}\sup_{0\le t\le N_j}|R_A(t)-ct|\longrightarrow 0.
$$

The count includes all ordered pairs with sum at most $t$, including the diagonal. The same normalization applies to every threshold in a prefix. Large errors relative to $t^{1/4}$ can still occur at arbitrarily large individual thresholds. The theorem would also yield the binary mean-square and increment counterexamples in [§1](tex/start.tex).

## Where to check the argument

The [finite formulation](tex/start.tex) asks for arbitrarily large real scales and finite lists that approximate an entire interval of pair counts simultaneously. The [reduction](tex/transfer.tex) passes between lists and an infinite set. The [guide](tex/guide.tex) maps the construction, including the continuous model, correlated rounding and corrections by triples with fixed sums.

## Shared material

* Sections 25–29 and §§4–8 of *Small mean squares at exceptional cutoffs in the binary Erdős–Fuchs problem* share substantial arguments and text, including the [localization proof](tex/localization.tex). The companion separately controls the number of individual elements and gives a converse.
* [§8](tex/covariance.tex) shares text, sign comparison and opposite translations with §2 of *A sharp inverse to the binary Erdős–Fuchs theorem*. Here the covariance argument requires a more general matrix and a diagonal comparison. The companion’s finite covariance check does not establish this version.

## Scope of the checks

Lean verifies the [finite reduction](lean/prefix/binary-prefix/Cutoff.lean), [statements about the slopes](lean/prefix/binary-prefix/Slopes.lean), [consequences for common cutoffs](lean/prefix/supplement/PrefixLimits.lean) and [finite Fourier identities](lean/line/chen-tang/Line.lean) shared with the mean-square paper. For a fixed set, the good slopes form a $G_\delta$ set of Hausdorff dimension zero. The construction of the lists in Proposition 1.2 remains a paper proof. The formal implications that assume such lists do not supply them.

## Version and reproduction

The [file manifest](SHA256SUMS) covers the PDF, source files, formal statements and proofs, replay scripts and [local verification summary](evidence.json). Cite the version and the Git commit containing these files. The [bibliography](tex/references.tex) gives the primary references.
