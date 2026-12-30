# Why bounded approximable rows have vanishing second moment

**Positive linear forms, §5. Mathematical explanation, 29 December 2026.** Sepehr Karimi directed this research. OpenAI Codex (GPT-6.3 Astra) developed the argument, wrote the Lean formalization and drafted this note.

## The finite comparison

The finite estimate is **PositiveForms.Frequency.finite_normal** in [Gaussian.lean](proof/Gaussian.lean). It bounds the difference between two characteristic functions at any real test parameter. One is the characteristic function of the actual trigonometric polynomial. The other is Gaussian with the same second moment. The estimate is finite and nonasymptotic. Dependence among the frequencies is allowed.

Use probability Haar measure on $\mathbb R/\mathbb Z$. Let $p$ be prime. Write $Z=\sum_{k<s}X_k$ with real rows. Row $k$ is a sum over at most $d$ lists of terms

$$c_j\exp(2\pi i\,\epsilon p^k f(j)z).$$

Each list has its own sign $\epsilon\in\{-1,1\}$, coefficients $|c_j|\le K$ and support in $\{0,\ldots,L\}$. Every $f(j)$ on the support is a positive integer prime to $p$. The ratio $x/y>2$ is common, with $x,y$ positive integers prime to $p$. Require $f(j)/f(i)=(x/y)^{j-i}$ for indices on a single list. Empty lists are allowed. Different lists may overlap. The hypothesis **Represents** means the displayed complex sum equals the given real row pointwise.

For an integer $B$ strictly greater than

$$\operatorname{liftCost}(p,x,y)+\lfloor\log_p(4L)\rfloor,$$

put $D=d^2$, $C=|t|K$, $M=D(L+1)C^2$, $V=D\sqrt{2(L+1)^2 C^4}$ and $U=D\sqrt{(L+1)C^4}$. The integer logarithm has value zero at argument zero. The fixed cost in [Frequency.lean](proof/Frequency.lean) is $\nu_2(x+y)+\nu_2(x-y)$ at two and $\nu_p(x^{p-1}-y^{p-1})$ otherwise. The estimate is

$$\left|\mathbb E e^{itZ}-\exp(-t^2\mathbb E Z^2/2)\right|\le 3s\sqrt M(V+M)+\tfrac12\sqrt{s(2BV^2+sUV)}.$$

The script also proves zero expectation of each row and pairwise orthogonality between distinct rows.

## Reading the proof

1. **Separation.** [Frequency.lean](proof/Frequency.lean) uses lifting of exponents, with a separate argument at two. In the product of two signed lists, any two terms remaining after projection onto multiples of $p^{k+B}$ have the same exponent difference. Once constant terms are removed, the surviving frequencies within each ordered list pair are distinct. [Filtered.lean](proof/Filtered.lean) implements this projection by translation averages and applies Parseval.
2. **Unfiltered products.** [Collision.lean](proof/Collision.lean) counts coincidences of frequencies before projection. For lists $I,J$ there are at most $|I||J|+|J|^2$ ordered collisions. Apart from the diagonal, two second indices fix a nonzero difference of first-list frequencies. It has at most one realization by separation of successive values.
3. **Variance.** [Rows.lean](proof/Rows.lean) and [Square.lean](proof/Square.lean) bound each centered square of the scaled rows $Y_k=tX_k$ in $L^2$ by $V$ and its deeper projection by $U$. For $l\ge k+B$ the inner product against the centered square of row $l$ is unchanged by this projection. The centered sum of squares therefore has squared norm at most $s(2BV^2+sUV)$. This uses direct Fourier orthogonality.
4. **Gaussian comparison.** [Clipped.lean](proof/Clipped.lean) exposes rows in decreasing order of $k$. Let $S,Q$ be the sums of the previous increments and their squares. Put $v=\sum_k\mathbb E Y_k^2$, $r(Q)=(v-Q)_+/2$ and $W=\exp(iS-r(Q))$. Initially $W=e^{-v/2}$. When the new increment is $w$, put $\Delta=r(Q)-r(Q+w^2)$. Thus $0\le\Delta\le w^2/2$. Taylor's inequality for $|w|\le1$ and a direct bound otherwise give

   $$|W_{\rm new}-W-iwW|\le 3|w|^3+w^2/2-\Delta.$$

   The linear costs in the squares telescope. Restoring modulus one at the end costs at most $r(Q_{\rm final})$, leaving $|Q_{\rm final}-v|/2$ in all.
5. **Cancellation.** [Shift.lean](proof/Shift.lean) treats $W$ as a function of the circle variable. Translation by $1/p^{k+1}$ fixes every earlier increment and hence $W$. It multiplies each mode of row $k$ by a root of unity different from one. Haar invariance gives $\mathbb E(iY_k W)=0$ one mode at a time.
6. **Costs.** In [Moments.lean](proof/Moments.lean), Parseval and the triangle inequality give $\mathbb E Y_k^2\le M$. Separate $Y_k^2$ into its mean and centered part and apply Cauchy–Schwarz to obtain $\mathbb E|Y_k|^3\le\sqrt M(V+M)$. Cauchy–Schwarz also bounds the absolute error of the sum of squares in expectation by its centered norm. [Gaussian.lean](proof/Gaussian.lean) identifies the variance and restores $t$ explicitly.

## Passing to bounded functions

[Scaling.lean](proof/Scaling.lean) uses $n\ge1$, $s=n^2$, $L=n^2-1$, coefficients bounded by $K_0/n^2$ and $B=\operatorname{liftCost}(p,x,y)+2(n+1)$. This depth is large enough for the finite estimate. At each fixed $t$, the estimate tends to zero as $n$ tends to infinity with $p,x,y,d,K_0$ fixed.

Let $F_i$ be continuous real functions on the circle, uniformly bounded in absolute value. Their approximation hypothesis, **RowApprox** in [Approximation.lean](proof/Approximation.lean), has the following order of choices.

* For each $\delta>0$, fix $p,x,y,d,K_0$ as above. They may depend on $\delta$.
* For each lower bound $M$, all sufficiently large indices $i$ admit an array of the scaled type with $n\ge M$ and $\mathbb E(Z-F_i)^2\le\delta^2$. The lists and $n$ may vary. No single array has to work for all accuracies.

**PositiveForms.Frequency.bounded_row_energy** proves $\mathbb E F_i^2\longrightarrow0$ under these hypotheses. If the conclusion fails, pass to a subsequence with second moments tending to a positive number $v$. A mean-square error at most $\delta^2$ costs at most $|t|\delta$ in the characteristic function and $\delta^2+2A\delta$ in the second moment, where $A$ bounds the $F_i$. Apply the scaled estimate and let the tolerance go to zero. The characteristic functions converge to that of a centered normal law of variance $v$. [Support.lean](proof/Support.lean) uses Lévy's continuity theorem and the open ray $(A,\infty)$ to exclude this limit. All the original laws give the ray measure zero, while the normal law gives it positive measure.

For the derivation of the rows from the logarithmic series see [Geometry](GEOMETRY.md) and [Truncation](TRUNCATION.md).
