# A sharp inverse to the binary Erdős–Fuchs theorem

**Research preprint · v1 · 30 December 2026** · [PDF, 22 pages](manuscript.pdf) · [Overview](OVERVIEW.md) · [LaTeX](tex/paper.tex) · [Checks and reproduction](VERIFICATION.md)

**Sepehr Karimi** ([@ksepehr](https://github.com/ksepehr)) directed the research. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical arguments, wrote the manuscripts and partial Lean formalizations, and conducted the internal AI reviews.

This is a proposed proof for independent review. No human peer review, global priority or full formal verification is claimed.

How closely can the cumulative number of ordered pairs from one infinite set follow a straight line at **every** large cutoff?

For any $\alpha>0$ and real $\beta$, the preprint proposes one set $A$ of distinct positive integers satisfying

$$
A(x)=\alpha\sqrt{x}+O(1),\qquad
R_A(x)=\frac{\pi\alpha^2}{4}x+2\alpha\beta\sqrt{x}+O(x^{1/4})
$$

for all sufficiently large real $x$. Here $A(x)$ counts elements through $x$ and $R_A(x)$ counts ordered pairs with sum at most $x$, including the diagonal. **Sharpness concerns $\beta=0$**, the purely linear main term. The construction may depend on both parameters.

## How the proposed proof works

The [covariance lemma](tex/covariance.tex) controls quadratic bias when many variables move together. The [walk](tex/walk.tex) protects thresholds whose errors have begun to grow. The argument must still keep enough variables moving, protect future scales and control the step that could first breach a bound. See [§5](tex/progress.tex), [§6](tex/net.tex), [§7](tex/control.tex) and the [final assembly](tex/conclusion.tex).

[Yang and Zhao](https://arxiv.org/pdf/2609.27673v1#page=1) give the upper bound with a square root of a logarithm. [García-Argüelles](https://hexagonmath.org/2612.11532v2) gives related examples for finite means. Section 1 explains the counting conventions. Section 2 shares text, sign comparison and opposite translations with §8 of our preprint *Small prefix maxima for binary additive representations*. That preprint uses a more general covariance argument for a different conclusion at selected cutoffs.

## Scope of the checks

* Lean verifies the [finite covariance bound](lean/inverse/supplement/CovarianceBound.lean). Its application to the walk is a paper argument.
* The [deterministic transfer](lean/inverse/supplement/AnalyticInput.lean) assumes estimates for real measures. The [reverse implication](lean/inverse/supplement/ShellBoundary.lean) shows that existence under those general assumptions is equivalent to the integer assertion. Establishing the estimates remains the essential task.
* The adaptive probability estimates and construction of the infinite set have no complete Lean proof here. The [formal index](lean/inverse/sources.json) lists the exact endpoints.

## Version and reproduction

The [file manifest](SHA256SUMS) covers the PDF, source files, formal statements and proofs, replay scripts and [local verification summary](evidence.json). Cite the version and the Git commit containing these files. The [bibliography](tex/references.tex) gives the primary references.
