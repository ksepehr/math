# Valuation planes and finite logarithmic rows

Formal supplement, 29 December 2026 UTC. Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, wrote the Lean formalization and prepared this explanation and verification record.

## Scope

This part of the proof supplies the count and the finite Fourier representation used in [Truncation](TRUNCATION.md).

Let $S$ be a finite set of primes, $W\le\mathbb Q^S$ have dimension two, and $t_1,\ldots,t_d$ be any finite list of rational vectors. For each $a$ with $f(a)\ne 0$, assume $a$ is positive, its prime divisors lie in $S$, and its valuation vector $v(a)$ lies in some $t_j+W$. In Lean, the first two conditions are membership in `Nat.factoredNumbers S`. The support condition forces $f(0)=0$. No integrality or sign condition is imposed on the real values of $f$.

The Lean statement uses rational coordinates throughout. To translate a formulation over the reals, discard any translate with no support point and use a valuation vector on each remaining translate as its origin. Differences of such vectors have rational coefficients in a rational basis of the plane, by solving on an invertible two-coordinate minor. This comparison of formulations is informal.

Write $N(u)=\{1\le a\le \exp(2u): f(a)\ne 0\}$ and $b(u)=\lfloor (2/\log 2)u\rfloor_+$, using natural floor. The following two conclusions are checked.

1. **Counting.** For every real $u$, $\#N(u)\le d(b(u)+1)^2$. Along any real sequence $T_i\to+\infty$, eventually
   $$
   \#N(T_i)\le d(2/\log 2+1)^2T_i^2.
   $$
   Theorems `window_card_nat` and `plane_window_card` in [PlaneCount.lean](proof/PlaneCount.lean).
2. **Exact rows.** In addition assume $|f(a)|\le A$ for all $a$. Fix any positive harmonic cutoff $K$. Put $R=\exp(-\exp(-u))$. For each fixed $M$, for all sufficiently late $u=T_i$ there is $r\ge M$ such that
   $$
   \sum_{a\in N(u)}\sum_{m=1}^{K}
   \frac{-f(a)R^{ma}}{mu}\cos(2\pi ma z)
   $$
   is exactly a sum of $r^2$ rows. The formal expression for the cosine is the real part of the Fourier character on the circle of period one. Row $k$ uses frequencies of exact $p$-valuation $k$ and a fixed finite number of signed lists. After $p^k$ is removed each list has a common rational ratio $x/y>2$, prime to $p$ in numerator and denominator. Exponents lie in $[0,r^2-1]$. The absolute coefficient bound is $C/r^2$ where $C=A(4/\log 2+6)$. The prime, ratio, list count and $C$ are independent of $M$ and $i$. Theorem `plane_finite_rows` in [PlaneRows.lean](proof/PlaneRows.lean) returns `FiniteRows f T`.

These finite statements enter the [analytic argument](README.md).

## Proof map and points to check

- [PlaneGeometry.lean](proof/PlaneGeometry.lean) chooses a nonzero coordinate functional $p$ on $W$. Its kernel has dimension one. Choose $q$ nonzero on a generator of that kernel. A difference in $W$ vanishes if its $p$ and $q$ coordinates vanish. Unique factorization makes the valuation vector injective on positive $S$-smooth numbers.
- [PlaneCount.lean](proof/PlaneCount.lean) assigns each support element one translate label, even if more than one label would work. Each prime valuation is bounded by $b(u)$ because $2^{v_p(a)}\le a$. The label and two bounded coordinates therefore give the stated upper bound. The empty union is allowed.
- [PlaneRatio.lean](proof/PlaneRatio.lean) clears denominators of a nonzero rational kernel vector. Positive and negative coordinates give two smooth numbers prime to $p$. Orient their quotient above one and take a power above two. For these integers $x,y$, put $D=|v_q(x)-v_q(y)|$. This is positive by injectivity on the two coordinates. A primitive generator is unnecessary.
- [PlaneSteps.lean](proof/PlaneSteps.lean) divides each $q$-valuation by $D$, keeping the residue as a separate label. The quotient is the list index when $v_q(x)>v_q(y)$. Otherwise subtract the quotient from the exponent bound. For points $a,b$ in the same translate, $p$-row and residue, with indices $i,j$, the two products $a x^j y^i$ and $b x^i y^j$ have equal $p,q$ coordinates. Their valuation difference lies in $W$, so they are equal. In particular, equal indices within a list identify the original point.
- [PlaneLists.lean](proof/PlaneLists.lean) removes the exact common $p$-power, indexes by the image of the exponent map, and splits a real Fourier term into two half-weight terms of opposite sign. The proof reassembles the sum pointwise on the circle. Empty cells and coincident frequencies across distinct lists are permitted.
- [PlaneRows.lean](proof/PlaneRows.lean) takes $k=v_p(ma)$ and labels by $m$, the chosen translate, the residue and the sign. Thus there are $2KdD$ list slots per row. Fixing $m,k$ fixes $v_p(a)$. The list identity survives multiplication by $m$ and division by $p^k$. Both the row and exponent bounds fit in a square by taking $r=1+\lfloor\sqrt{b(u)+K+M^2}\rfloor$. Once $u\ge\max(1,K,M^2)$, $r^2\le(4/\log 2+6)u$. The analytic estimate used here is only $|-f(a)R^{ma}/(mu)|\le A/u$.

The manuscript takes a ratio above three for its four-term pairing argument. The checked finite-row estimates use a collision bound for which a ratio above two suffices. See [Collision.lean](proof/Collision.lean) and [Rows.lean](proof/Rows.lean).
