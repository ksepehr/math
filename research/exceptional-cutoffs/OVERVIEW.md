# How small can the mean square become?

**Research preprint · v1 · 30 December 2026**

Sepehr Karimi ([@ksepehr](https://github.com/ksepehr)) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized parts in Lean, wrote the manuscript and prepared this guide. Reviews so far have been by AI. No external acceptance or priority is asserted.

Count ordered pairs drawn from one infinite set $A$ of nonnegative integers. Let $R_A(t)$ be the number with sum at most $t$. Count a pair of equal entries once and count both orders of unequal entries. Compare the result with the straight line $t$.

Chen and Tang asked whether the average of the squared errors over $0\le t\le X$ must be at least a fixed positive multiple of $\sqrt X$ at every sufficiently large cutoff. The proposed counterexample has
$$
\liminf_{X\to\infty}\frac{1}{X^{3/2}}\int_0^X |R_A(t)-t|^2\,dt=0.
$$
The same set works along a sequence of cutoffs tending to infinity. In between, the normalized integral must exceed a positive constant infinitely often by Chen and Tang's lower bound.

## Why the cutoff matters

A bound based on an exponentially weighted integral over the entire half-line can receive a large contribution from just beyond a cutoff. Here the error is measured only up to the cutoff. The paper exploits that difference to send some of the interactions from the construction into the unobserved future.

There is a simple continuous model. A density of $1/\sqrt{\pi t}$ on the positive half-line has cumulative mass $2\sqrt{t/\pi}$. Two copies convolved together give constant density, so the pair count is exactly $t$. The difficulty is to replace this mass by distinct integers without spoiling the pair count.

First change the density so that its cumulative mass often lies very near an integer. Changing the density also changes its convolution square. To cancel the changes, the argument arranges oscillations in narrow frequency bands. It uses a finite expansion of a square root to match the desired products up to the cutoff. Further corrections protect nonnegativity and take effect at successively later times.

## Making the set discrete

The construction reserves small portions of mass in long intervals. A joint random choice of locations keeps each individual distribution intact while reducing fluctuations at the frequencies where rounding is most costly. Moving the points to distinct integers and keeping the old prefix then yields a longer initial segment. Repeating this at larger scales is meant to give one fixed infinite set.

For any prescribed positive function $G(x)$ tending to infinity, the paper claims that the set can be chosen so that
$$
|A(x)-2\sqrt{x/\pi}|\le G(x)
$$
for all sufficiently large $x$, where $A(x)$ counts the elements through $x$. Here $G$ is chosen before the set. The count of pairs can also satisfy $R_A(x)=x+o(x)$ over the entire tail.

## A separate lower bound

How close can the individual count stay? Let $C_X$ be the root mean square of $A(t)-2\sqrt{t/\pi}$ over $[0,X]$. The proposed converse bounds the normalized pair integral from below by an absolute positive constant times $(\log(2+C_X))^{-3/2}$ for all sufficiently large $X$. Consequently $C_X$ must tend to infinity where that integral tends to zero. This proof uses holes in the underlying point distribution and a smoothed Fourier comparison. It requires no part of the construction.

The [discussion in §12](tex/converse.tex) credits related work and identifies an unresolved reference to unpublished results that could bear on the converse. The formal check covers selected [finite Fourier identities](lean/line/chen-tang/Line.lean).
