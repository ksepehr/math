# The lower implication in the plane estimate

A Lean supplement to Section 5 of *Eventually constant representation counts for positive linear forms*

**Sepehr Karimi** directed the work. **OpenAI Codex (GPT-6.3 Astra)** developed the mathematical argument, formalized it in Lean, and prepared this explanation and replay.

## Scope

Let $S$ be a finite set of primes. Let $f$ be a bounded real sequence, extended by zero off the positive integers whose prime factors lie in $S$. For $T>0$ put

$$
R=\exp(-\exp(-T)),\qquad
Z_T(x)=\frac{1}{T}\Re\sum_{n\ge 1}f_n
        \log\!\bigl(1-(R e^{2\pi i x})^n\bigr).
$$

The logarithm uses the principal branch. Its argument has positive real part because the subtracted power has modulus strictly less than one. Integration uses probability Haar measure on the period-one circle. Let $D$ be the number of distinct products of subsets of $S$, including the empty product. Lean permits a finite set $S$ with extra nonprime entries, since only its primes are needed for the support condition.

The main finite estimate in [LowerEnergy.lean](proof/LowerEnergy.lean#L52) holds for every $T>0$.

$$
\frac{1}{T^2}\sum_{1\le n\le \exp T} f_n^2
   \ \le\ 2e^2D^2\int Z_T(x)^2\,dx.
$$

Thus vanishing mean square of the profile implies $\sum_{1\le n\le\exp T} f_n^2=o(T^2)$. The real-parameter conclusion follows even when mean-square convergence is supplied separately along each sequence tending to infinity.

The [other steps](README.md) supply the required convergence from the disk and plane hypotheses.

## Proof map

All four files in this part use the namespace `PositiveForms.Frequency.Lower`. The [profile](proof/TruncationDefs.lean#L35) is defined using the infinite logarithmic series itself. The [energy](proof/Scaling.lean#L87) is the integral of the real square.

1. **Invert the divisor sum.** Define $a_j=-j^{-1}\sum_{n\mid j}nf_n$ for $j\ge1$ and set $a_0=0$. [Möbius inversion](proof/LowerInversion.lean#L41) gives $-f_n=\sum_{d\mid n}\mu(d)a_{n/d}/d$. For a supported index, only squarefree divisors formed from $S$ contribute. Cauchy–Schwarz costs a factor $D$. For fixed $d$, division by $d$ is injective on its multiples. Summing over $d$ costs another factor $D$. The [finite estimate](proof/LowerInversion.lean#L124) follows for every cutoff.
2. **Extract the actual Fourier coefficients.** For fixed $T$, the [convergent series](proof/TruncationSeries.lean#L48) allow continuous coefficient extraction first across $n$, then across the multiplier $m$. The [logarithm identity](proof/TruncationSeries.lean#L74) handles the branch and normalization. At frequency $j>0$ only $mn=j$ survives, giving [the coefficient](proof/LowerCoefficients.lean#L88) $a_jR^j/T$ in the complex series. [All nonpositive frequencies vanish](proof/LowerCoefficients.lean#L31). The proof keeps the two infinite sums in their original order.
3. **Pass to the real part.** Taking real parts places half the coefficient at the positive frequency and half its complex conjugate at the negative frequency. [Parseval on the circle](proof/LowerParseval.lean#L70) therefore yields [the exact identity](proof/LowerCoefficients.lean#L104)
   $$
      2\int Z_T(x)^2\,dx
      =\sum_{j\ge1}\bigl(a_j R^j/T\bigr)^2.
   $$
4. **Remove the radial factor.** For $j\le \exp T$ we have $R^j\ge e^{-1}$. [Combining the estimates](proof/LowerEnergy.lean#L20) proves the displayed inequality. The [filter limit](proof/LowerEnergy.lean#L62), [real little-o](proof/LowerEnergy.lean#L76), and [sequential criterion](proof/LowerEnergy.lean#L86) then follow.
