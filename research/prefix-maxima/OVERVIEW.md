# When must the largest error grow?

**Research preprint · v1 · 30 December 2026**

Sepehr Karimi ([@ksepehr](https://github.com/ksepehr)) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized parts in Lean, wrote the manuscript and prepared this guide. Reviews so far have been by AI. No external acceptance or priority is asserted.

For a set $A$ of positive integers, let $R_A(t)$ count ordered pairs from $A$ whose sum is at most $t$, including equal entries. Compare this count with $ct$ for some fixed $c>0$.

Montgomery and Vaughan proved that the absolute error reaches at least a fixed multiple of the fourth root of $t$ at arbitrarily large thresholds $t$. For the maximum over a whole prefix ending at $N$, they proved a lower bound of order $(N/\log N)^{1/4}$ at every sufficiently large $N$. Could the logarithm be removed there?

The proposed answer is **no**. For each $c>0$ the paper proposes one infinite set of distinct positive integers and a sequence of cutoffs $N_j$ tending to infinity such that
$$
\frac{\sup_{0\le t\le N_j}|R_A(t)-ct|}{N_j^{1/4}}\longrightarrow 0 .
$$
Each cutoff uses the same denominator for all earlier thresholds. A record error can remain a record for so long that this denominator overtakes it. The construction must allow occasional very large errors on their own fourth-root scale. Dai and Pan's theorem rules out the additional requirement of a global fourth-root upper bound on that same set.

## A finite problem with the same difficulty

The target is equivalent to a statement about finite lists of nonnegative real numbers. For any prescribed $\delta>0$, one needs arbitrarily large $T$ and a list whose pair count differs from $Tt$ by at most $\delta\sqrt T$ for **every** $t$ between zero and $T/5$. Repetitions are allowed in the list. The [Lean reduction](lean/prefix/sources.json) includes the passage to a single infinite set. To see why one can keep making progress, fix any initial segment, rescale a much larger list, spread collisions out onto distinct integers and retain the prescribed beginning. Later choices leave all the earlier counts at their frozen thresholds unchanged.

## What must still be checked

The long part of the paper proposes the finite lists. It begins with a continuous distribution that can be rounded with relatively little disturbance. Adjustments made to its frequencies delay some unwanted interactions until after the cutoff. The construction deliberately keeps some mass for a final correction.

Moving mass independently creates too much fluctuation. The paper coordinates the moves, freezing directions that threaten thresholds already near their limits. Because pair counts are quadratic, the same restrictions can introduce systematic drift. An auxiliary family of moves controls that drift. After rounding most of the distribution, the construction uses its remaining freedom to correct the residual and place the final points in triples whose centers stay fixed.

The proof has to keep enough directions free, pay for the drift at all steps, and protect the entire interval at once. The finite-list construction is a paper proof. Lean checks the [equivalence and consequences](lean/prefix/sources.json) and some [finite Fourier identities](lean/line/chen-tang/Line.lean).

## What would follow

A small maximum also makes the mean square small, giving a counterexample to the binary question of Chen and Tang. It controls differences of the error at two thresholds as well. A separate mean-square preprint seeks much tighter control of the number of individual elements and gives a converse of its own. See the [discussion of companion preprints](tex/costs.tex) for the precise overlap and the older results these claims leave intact.
