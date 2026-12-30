# Why the logarithmic truncation is uniform

**Mathematical reconstruction, 29 December 2026.** Sepehr Karimi directed the work. OpenAI Codex (GPT-6.3 Astra) developed the mathematics, formalized the proof in Lean and drafted this note. The note reconstructs the argument separately from the code. It is an AI review by the same system that wrote the formalization.

## Statement

Let $S$ be a finite set of primes, and let $\mathcal N$ denote the set of positive integers whose prime factors all lie in $S$, including $1$. Assume $f_n$ is real, $|f_n|\le A$, and $f_n=0$ off $\mathcal N$. Represent the sequence in Lean by a function on natural numbers with $f_0=0$. For $|w|<1$ put

$$L(w)=\sum_{n\ge1}f_n\log(1-w^n).$$

Fix real $T\ge1$ and integer $K\ge1$. Put $R=\exp(-e^{-T})$, $M=\lfloor e^{2T}\rfloor$, and $N=\{1\le n\le M:f_n\ne0\}$. Write $e(x)=\exp(2\pi i x)$ and use probability Haar measure on $\mathbb R/\mathbb Z$. Define

$$Z_T(x)=\frac{\Re L(R e(x))}{T},\qquad
Z_{T,K}(x)=-\sum_{n\in N}\sum_{1\le m\le K}
\frac{f_nR^{mn}}{Tm}\cos(2\pi mnx).$$

If $D\ge0$ and $|N|\le DT^2$, [`planetrunc_norm`](proof/Truncation.lean#L55) gives

$$
\|Z_T-Z_{T,K}\|_2\le
\frac{\sqrt{2DA^2}}{\sqrt K}
\prod_{p\in S}(1-p^{-1/2})^{-1}
+4A e^{2T-e^T}.
$$

The coefficient of $K^{-1/2}$ depends only on $A,D,S$. The second term tends to zero as $T\to\infty$, independently of $K$. No uniform bound on $L$ enters this inequality. The Lean statement allows a finite set containing composite numbers too, with the Euler product restricted to its prime members.

## Proof

**1. Expand before truncating.** Since $1-w^n$ has positive real part for $|w|<1$, the principal logarithm agrees with the branch vanishing at $w=0$. On the circle of radius $R<1$ the complex summands of $L/T$ are

$$a_{n,m}(x)=-\frac{f_nR^{mn}}{Tm}e(mnx),\qquad n,m\ge1.$$

The elementary inequality $mn\ge n+m-1$ gives $\|a_{n,m}\|_\infty\le (A/T)R^nR^{m-1}$. Both geometric series converge. For each $n$, the Taylor series of $-\log(1-w)$ identifies the sum over $m$. Summing these columns over $n$ gives a continuous function whose real part equals $Z_T$. The proof keeps this order of summation throughout. See [`atom_bound` through `profile_eq`](proof/TruncationSeries.lean#L29). The auxiliary [`summable_diskLog`](proof/Truncation.lean#L134) also establishes convergence directly for every $|w|<1$.

**2. Discard the large base frequencies.** The omitted columns with $n>M$ have total supremum norm at most

$$\frac{A}{T}\,\frac{R^{M+1}}{(1-R)^2}.$$

This also bounds the complex $L^2$ norm since the measure has mass one. Now $(M+1)e^{-T}\ge e^T$, so $R^{M+1}\le\exp(-e^T)$. In addition $\exp(e^{-T})\ge1+e^{-T}$ implies $(1-R)^{-1}\le1+e^T\le2e^T$. Since $T\ge1$, the bound is at most $4A e^{2T-e^T}$. See [`full_column_tail`](proof/TruncationLimits.lean#L78), [`radius_gap` and `radius_power`](proof/TruncationLimits.lean#L93), and [`base_tail`](proof/TruncationLimits.lean#L126).

**3. Group the remaining multipliers.** First consider any finite set $I$ of multipliers greater than $K$. Write $b(m)$ for the product of the prime factors of $m$ belonging to $S$, with their multiplicities. On each class $I_b=\{m\in I:b(m)=b\}$ the map $(n,m)\mapsto mn$ is injective on $N\times I_b$. Indeed $b(mn)=bn$. Equality of frequencies thus recovers $n$ since $b>0$, then $m$ since $n>0$. Distinct classes can share frequencies. See [`fibre_injective`](proof/TruncationArithmetic.lean#L43).

Every $m\in I_b$ is a positive multiple of $b$, so successive members in increasing order differ by at least $b$. For $m\ge b$,

$$\frac1{m^2}\le\frac2b\left(\frac1m-\frac1{m+b}\right).$$

Summing in order and using the spacing gives $\sum_{m\in I_b}m^{-2}\le2/(bK)$, including when $b>K$. This is the induction in [`reciprocal_tail`](proof/TruncationArithmetic.lean#L65). It also covers an empty class.

**4. Apply Parseval within each class.** Orthogonality of the distinct complex exponentials gives

$$\left\|\sum_{n\in N}\sum_{m\in I_b}a_{n,m}\right\|_2^2
=\sum_{n\in N}\sum_{m\in I_b}\frac{|f_n|^2 R^{2mn}}{T^2m^2}
\le\frac{2DA^2}{bK}.$$

The triangle inequality across classes and the finite Euler product

$$\sum_{b\in\mathcal N} b^{-1/2}=\prod_{p\in S}(1-p^{-1/2})^{-1}$$

give the first term of the claimed estimate. This holds for every finite $I\subset(K,\infty)$. See [`fibre_parseval`](proof/TruncationParseval.lean#L26), [`hasSum_smooth`](proof/TruncationArithmetic.lean#L94), and [`finite_tail`](proof/TruncationParseval.lean#L77).

**5. Pass to the limit.** Take $I=\{K+1,\ldots,J\}$ and let $J\to\infty$ with $N$ fixed. Step 1 gives convergence in supremum norm, hence also in $L^2$. The bound passes to the limit by continuity of the norm. Combine the two tails and use $|\Re w|\le|w|$. Reversing the sign of the difference leaves its square unchanged. See [`multiplier_tail`](proof/TruncationLimits.lean#L60), [`real_energy_le`](proof/TruncationLimits.lean#L37), and [`planetrunc`](proof/Truncation.lean#L29).

## Consequence for bounded logarithmic profiles

Let $T_i\to+\infty$ be any real sequence. Suppose the count above holds eventually for a single $D$. Suppose also that for every fixed $K\ge1$, $Z_{T_i,K}$ has the exact representation required by [`FiniteRows`](proof/TruncationDefs.lean#L41). For each $K$ this fixes a prime $p$, a ratio $x/y>2$ with positive integers $x,y$ prime to $p$, a list count $d$, and a coefficient budget $C\ge0$. For every positive integer lower bound on $q$, all sufficiently large $i$ admit such a representation with $q$ at least that large. Rows $0\le k<q^2$ have $d$ signed geometric lists with indices from $0$ through $q^2-1$, possibly with gaps or empty lists. The absolute coefficients are at most $C/q^2$. Frequencies after removing $p^k$ and the sign are positive integers prime to $p$, with common ratio $x/y$ per index step. Each row is real-valued, and the sum of the rows agrees pointwise with the truncated polynomial. Unused rows can be set to zero with empty lists.

For any $\delta>0$, first choose a fixed $K$ making the first truncation cost less than $\delta/2$. Then for all sufficiently large $i$ the second cost is less than $\delta/2$. Thus the exact rows approximate $Z_{T_i}$ to within $\delta$ in $L^2$, in the required order of quantifiers. This proves [`profile_rowApprox`](proof/Truncation.lean#L70).

Finally, the disk hypothesis $|\Re L(w)|\le B\log(2/(1-|w|))$ with $B\ge0$ implies $|Z_T|\le B(1+\log4)$ for $T\ge1$ by the bound for $(1-R)^{-1}$ in Step 2. Replace any exceptional initial profiles by zero. This leaves eventual approximation intact, and the sequence is now uniformly bounded and continuous. Applying [`bounded_row_energy`](proof/Approximation.lean#L140) and restoring the finite prefix gives $\int Z_{T_i}^2\to0$. See [`profile_energy_of_disk`](proof/Truncation.lean#L176).

The required count and exact rows are proved in [Geometry](GEOMETRY.md). The converse estimate for the coefficients is in [Coefficient recovery](RECOVERY.md).
