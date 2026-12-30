# Can the fourth-root error be attained at every large cutoff?

**A proposed sharp binary inverse Erdős–Fuchs theorem**

Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized parts in Lean and drafted the manuscript and this explanation.

Count the ordered pairs of elements of an infinite set of distinct positive integers whose sum is at most $x$. A pair of equal elements counts once. Can these counts stay within a constant times $x^{1/4}$ of a straight line of positive slope for **every** sufficiently large $x$?

Erdős and Fuchs raised this possibility in [1956, p. 68](https://www.renyi.hu/~p_erdos/1956-07.pdf#page=2). The [Montgomery–Vaughan lower bound](https://personal.science.psu.edu/rcv4/personal/Publications/EF90.pdf#page=2) rules out an error of smaller order. [Yang and Zhao](https://arxiv.org/pdf/2609.27673v1#page=1) obtained the upper bound with an extra factor of $\sqrt{\log x}$.

**Proposed answer.** Yes, at any prescribed slope. More generally, for every $\alpha>0$ and $\beta\in\mathbb R$, one set $A$ would satisfy

$$A(x)=\alpha\sqrt x+O(1),\qquad R_A(x)=\frac{\pi\alpha^2}{4}x+2\alpha\beta\sqrt x+O(x^{1/4})$$

through all large real $x$. Here $A(x)$ counts elements and $R_A(x)$ counts pairs. The sharpness assertion concerns $\beta=0$. Different parameters can require different sets.

## Where the logarithm enters

A random placement can have the right typical error at a single threshold. Keeping the largest of many such errors small by a union bound can cost a square root of a logarithm. The construction gradually converts a smooth distribution into individual points. As a threshold approaches its error allowance, later moves have to preserve the part of its count that depends linearly on the move.

Both entries of a pair can move. Even if each move has mean zero, products of moves can have nonzero means. The linear restrictions correlate the choices, and these correlations can push a threshold consistently in the wrong direction.

## How the proof controls these correlations

Index the moving mass by consecutive integers. The expected product of the changes at two indices is an entry of their covariance matrix. To find the total expected change at a given sum, add the entries along an antidiagonal. Protecting a threshold now requires control over sums of entries as well as ordinary variances.

The finite matrix lemma chooses two covariances together. One keeps enough movement to finish rounding the active coordinates. The other spreads a smaller movement over a longer interval of reserve coordinates. Both obey their own linear restrictions. The combined antidiagonal sums stay small simultaneously. A spectral comparison for matrices constant on antidiagonals makes this balance possible.

The rest of the proof has to make that finite idea work repeatedly. It bounds the number of protected thresholds, controls the bias and fluctuations at each scale, and places points in successive intervals without spoiling earlier cutoffs. A final adjustment gives distinct integers.

**Verification boundary.** Lean checks the finite matrix lemma and a deterministic implication from the required estimates on measures to the displayed conclusion. The general existence assumption about those measures is itself equivalent to the displayed conclusion. The paper's probabilistic construction has to prove existence from scratch. That is the main burden for a referee. The [formal statements](lean/inverse/sources.json) and [paper](manuscript.pdf) separate these steps.
