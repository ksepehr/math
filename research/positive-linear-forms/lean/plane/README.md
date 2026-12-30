# Subquadratic growth on a valuation plane

**Formal supplement · 29 December 2026.** Sepehr Karimi ([@ksepehr](https://github.com/ksepehr)) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized it in Lean and drafted the paper and this supplement.

## The checked result

Take a finite set $S$ of primes. Form the positive integers all of whose prime factors belong to $S$, including $1$. Record each integer by its vector of prime exponents. Suppose the nonzero terms of a bounded real sequence $f_n$ occur only at such integers, on a finite union of translates of one two-dimensional rational subspace. Set $f_0=0$.

For $|z|<1$ put $L(z)=\sum_{n\ge1}f_n\log(1-z^n)$ with each logarithm zero at the origin. Suppose a constant $B\ge0$ works throughout the disk in

$$
|\Re L(z)|\le B\log\frac{2}{1-|z|}.
$$

Then, as the real parameter $T$ tends to infinity,

$$
\sum_{1\le n\le e^T} f_n^2=o(T^2).
$$

The formal statement and proof are in [PlaneGrowth.lean](proof/PlaneGrowth.lean) under `PositiveForms.Frequency.plane_growth` and its imports. It uses rational translates and a rational subspace. An occupied translate can be based at any one of its lattice points. The elementary comparison with the real span is explained in [Geometry](GEOMETRY.md).

This proves the analytic proposition in §5 of *Eventually constant representation counts for positive linear forms*. It supplies one step in the proposed necessity argument. The deduction of the disk and support hypotheses in that application and the classification of representation counts remain separate mathematical questions for review.

## Why the conclusion follows

On a circle of radius $\exp(-e^{-T})$, divide the real part of $L$ by $T$. The hypothesis confines these functions to a fixed bounded interval for large $T$. If their mean squares stayed away from zero on a subsequence, the frequency structure would force a further subsequence to approach a normal distribution with positive variance. That distribution puts positive mass beyond any bounded interval. Therefore the mean squares tend to zero. A divisor inversion then recovers the desired coefficient estimate.

1. [Geometry](GEOMETRY.md) proves a quadratic count and groups each fixed finite harmonic truncation into rows by one prime valuation. Empty rows, gaps and repeated frequencies across lists are allowed.
2. [Truncation](TRUNCATION.md) proves a uniform approximation in mean square. It also obtains the common pointwise bound from the disk hypothesis.
3. [Rows](ROWS.md) gives the finite characteristic-function estimate and explains how bounded support excludes a nondegenerate Gaussian limit. Its general approximation criterion does not require a fixed finite prime set containing every prime factor of every frequency.
4. [Coefficient recovery](RECOVERY.md) uses Parseval and Möbius inversion to go back from a small mean square to the original coefficients.
5. The final file combines all four arguments and passes from arbitrary sequences to the real limit. The window count, finite representations, approximation and vanishing profile energy are proved internally.

## Comparison with the paper and earlier work

The paper uses ratios above three, a logarithmic projection depth and a stopping argument. The formalization uses ratios above two, a larger depth of order $\sqrt T$ at fixed truncation, a bounded exponential that telescopes, and the continuity theorem for characteristic functions. Both arguments give the same implication. See [Rows](ROWS.md) for the quantitative inequality in Lean.

The finite moment estimates of [Levin, Lemma 3](https://www.impan.pl/shop/publication/transaction/download/product/86822#page=9) and the cumulant method of [Cohen and Conze, §4](https://arxiv.org/pdf/1411.3540v1#page=26) also lead to the qualitative normal limit for each fixed truncation. This observation about the reach of earlier methods is an informal comparison. We make no priority claim for the normal limit or assertion that planarity is necessary.

## Local verification

The recorded full replay passed on 29 December 2026 UTC. The 29 source files contain 211 named theorem declarations. The audit covered 589 local constants and a transitive closure of 57,313 constants. The only axioms found were propositional extensionality, classical choice and quotient soundness. No human peer review, public registry result or verification of the entire paper is implied.

See [reproduction instructions](../../VERIFICATION.md) and the [source index](sources.json) for the exact check.
