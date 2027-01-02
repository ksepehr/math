# Tang’s fixed-degree conjecture on polynomial lemniscates

**Erdős #1044 · Complete Lean 4 proof for every positive degree**

[Palomar registration · 2 January 2027](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000028) · [Theorem](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Challenge.lean) · [Proof](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Solution.lean) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52035527588)

Fix a positive integer $n$. Among all monic complex polynomials of degree $n$ with roots in the closed unit disk, **$z^n-1$ minimizes the largest boundary length of a connected component** of the region where the polynomial has absolute value less than one.

## Why fixing the degree matters

[Quanyu Tang](https://github.com/QuanyuTang/erdos-problem-1044/blob/0ed8c1394b71ef728abd2c801c833a913029a8d0/On_Erd%C5%91s_Problem_1044.tex#L379-L386) showed that the infimum over all degrees is two, answering [Erdős #1044](https://www.erdosproblems.com/1044). For fixed degree, Tang proposed $z^n-1$ and proved the claim in degrees one and two. The Lean proof establishes that conjecture for every $n \ge 1$. The theorem makes no uniqueness claim.

## The statement

Write $\Omega_p = \{z \in \mathbb C : |p(z)| < 1\}$. For each connected component $U$ of $\Omega_p$, measure the length of its boundary $\partial U$ using one-dimensional Hausdorff measure. Let $\Lambda(p)$ be the supremum of these lengths. For every admissible $p$ of degree $n$, the theorem gives

$$
\Lambda(z^n-1) \le \Lambda(p).
$$

The strict inequality in the definition of $\Omega_p$ matters. For $p(z)=z^2-1$, the two lobes touch at zero in their closures. Since $|p(0)|=1$, zero belongs to neither open component. The two lobes have equal boundary length by symmetry, so either one gives $\Lambda(p)$.

## How the proof works

1. **Degrees 1 through 7.** A [determinant estimate and finite bounds](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Tang/Small.lean) give the comparison directly.
2. **Degrees 8 and above.** Suppose a competitor has shorter boundaries. The [geometric argument](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Tang/Geometry.lean) finds a component whose closure contains zero and proves that it contains a single simple root. An inverse branch on that component turns the length bound into an inequality for an analytic function.
3. **Excluding a better competitor.** The [coefficient estimates](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Tang/Defect.lean) force a quantity called the defect to exceed $10^{-7}$. The remaining estimates rule this out with [finite certificates for degrees 8 through 99](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Tang/Finite.lean) and [one uniform argument for every degree from 100 onward](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Tang/Witnesses.lean). Lean checks the certificates and the coverage of the parameter ranges.

## Verification

Palomar registered [the modular proof](https://github.com/ksepehr/math/tree/e86c5913479d8ebf77f7db55f314a3f650404448) under **Sepehr Karimi**. Its [verification record](https://data.palomar-registry.org/entries/PALOMAR-2027-01-02-000028-v1.json) identifies the exact revision and the theorem `Erdos1044.erdos_1044.variants.fixed_degree`. The [replay instructions](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/README.md#replay) use Lean 4.37.1.

The [original single-file proof](https://github.com/ksepehr/open-math-agents/blob/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree/Root.lean) targets the [fixed-degree statement in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1044.lean#L85-L93). Its [reading guide](https://github.com/ksepehr/open-math-agents/blob/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree/Guide.md) and [local replay report](https://github.com/ksepehr/open-math-agents/blob/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree/Evidence.json) document that version.

[Sepehr Karimi](https://github.com/ksepehr) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the argument and Lean formalization. See the [source credits](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/README.md#provenance) and [acknowledgements](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/NOTICE) for earlier contributions.
