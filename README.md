# Tang’s fixed-degree conjecture on polynomial lemniscates

**For every positive integer $n$, the polynomial $z^n-1$ minimizes the largest component boundary length among monic complex polynomials of degree $n$ whose roots lie in the closed unit disk.**

Let $\Omega_p=\{z\in\mathbb C:|p(z)|<1\}$. For every connected component $U$ of this open set, measure its frontier $\partial U$ by one-dimensional Hausdorff measure. Write $\Lambda(p)$ for the supremum of those lengths. The theorem gives

$$
\Lambda(X^n-1)=\min\left\{\Lambda(p)\ \middle|\ p(X)=\prod_{j=1}^n (X-z_j),\quad |z_j|\leq 1\right\}.
$$

Roots may repeat. The strict inequality defining $\Omega_p$ matters. For $X^2-1$ the two components have zero in both closures, while zero belongs to neither open component. In degree one all allowed polynomials give translated unit disks. There is no uniqueness claim.

[Quanyu Tang](https://github.com/QuanyuTang/erdos-problem-1044/blob/0ed8c1394b71ef728abd2c801c833a913029a8d0/On_Erd%C5%91s_Problem_1044.tex#L379-L386) proposed this minimizer and treated degrees one and two. Tang’s result that the infimum over **all** degrees is two answers [Erdős problem 1044](https://www.erdosproblems.com/1044). That infimum alone does not determine any of the individual fixed-degree minima.

## What Lean checks

[Challenge.lean](Challenge.lean) states the single claim selected by [comparator-erdos1044.json](comparator-erdos1044.json). [Solution.lean](Solution.lean) proves it under the same name, `Erdos1044.erdos_1044.variants.fixed_degree`. Compare the [original theorem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1044.lean#L85-L93), [definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1044.lean#L33-L55) and [length convention](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1041.lean#L39-L43) in Formal Conjectures.

* `IsAdmissible` uses a product of monic linear factors. Its factor count equals its degree, so `f.natDegree = n` fixes the count. Conversely, a monic complex polynomial splits into such a product when its roots satisfy the stated bounds.
* `maxBoundaryLength` takes a supremum in the extended nonnegative reals over points of $\Omega_p$. Every point indexes its component, and repetition has no effect. Each component contains a zero because its image under $p$ is the open unit disk, as proved in `polynomial_component_surj`. Thus only finitely many components occur.
* `IsLeast` states membership and a lower bound. The proof exhibits $X^n-1$ itself as the admissible witness and proves the comparison against every competitor.

The only intentional proof hole is the Challenge theorem. The Solution depends on Mathlib and the proof modules here. It imports neither the Challenge nor Formal Conjectures. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How the proof works

Start with the reduction `main` in [Geometry](Tang/Geometry.lean). [Small](Tang/Small.lean) establishes the comparison through degree seven, using a determinant estimate and finite bounds. For $n\geq8$, suppose a competitor beats the model. Choose a component whose closure contains zero. Its boundary is shorter than the model bound, so `uniqueRoots` shows that it contains a single simple root. The inverse branch $F$ on the unit disk extends continuously to the closed disk and satisfies $F(p(0))=0$. Integrating $|F'(re^{it})|$ over $0\leq t\leq2\pi$ gives at most the component’s boundary length for every $0<r<1$.

[Defect](Tang/Defect.lean) normalizes the inverse and takes an analytic square root of its scaled derivative. A short inverse would produce a strict square-sum improvement over the model. The estimates in `Spin.gap` force the associated defect above $10^{-7}$. [Interpolation](Tang/Interpolation.lean), [Variance](Tang/Variance.lean) and [Coverage](Tang/Coverage.lean) derive tests that exclude such a defect on regions of the remaining parameter space.

[Finite](Tang/Finite.lean) certifies the cover for degrees 8 through 99. [Witnesses](Tang/Witnesses.lean) supplies a uniform cover for every degree at least 100 and combines the two contradictions. Lean checks the integer witnesses, local inequalities and coverage. Replay needs no search programs.

## Replay

Use Elan with the pinned Lean 4.37.1 release and the committed Lake manifest. From this directory run

```sh
lake exe cache get
lake build Challenge Solution
printf 'import Solution\n#print axioms Erdos1044.erdos_1044.variants.fixed_degree\n' | lake env lean --stdin
```

For a sandboxed comparison on Linux with Bubblewrap, start from a separate fresh checkout without a pre-existing Lake build directory and run `lake comparator --config comparator-erdos1044.json`. The [Palomar workflow](.github/workflows/preflight.yml) also runs the registry’s mechanical checks, including independent kernel replay.

## Provenance

[@ksepehr](https://github.com/ksepehr) directed the project and is the responsible maintainer. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument and Lean formalization. Codex also prepared this port of the [public single-file proof](https://github.com/ksepehr/open-math-agents/tree/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree). The port extracts the statement, splits the proof into modules and updates library calls. No separate submission files are required.

See [GreatL’s low-degree work](https://github.com/itzGreatL/erdos-1044-cubic/tree/71da558bf814529f29d713d9d1f5242702d74d32), [@RiverMint78’s separated-root argument](https://github.com/lefttosolve2/open-math-agents/pull/263572), the inline source links and [NOTICE](NOTICE) for antecedents. Novelty and priority have not been established. No external human review is claimed. The project is licensed under [Apache 2.0](LICENSE).
