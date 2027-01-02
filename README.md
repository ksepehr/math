# Mathematical proofs and research

**Two complete Lean 4 proofs, both verified and registered by Palomar.** [Sepehr Karimi](https://github.com/ksepehr) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical arguments and formalized the proofs.

<a name="complex-analysis"></a>

## Fully formalized results

### [Erdős #509 · A disk cover of total radius at most two](erdos/509/)

For every nonconstant monic complex polynomial $p$, finitely many closed disks of positive radii cover the entire set $\{z \in \mathbb C : |p(z)| \le 1\}$, with **sum of radii at most two**. The same bound holds even when the set splits into many disconnected pieces.

The [original Lean proof](erdos/509/original/proofs/Erdos509.erdos_509.lean) was [submitted publicly on 15 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/298833). It answers the full catalogue question. The registered version also makes the finiteness of the cover explicit.

[Palomar registration · 20 Dec 2026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000028) · [Verified Lean proof](https://github.com/ksepehr/math/blob/ae3e72d458abd7a70c5b14254c64e2abf5e80218/Solution.lean) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50521102368) · [Proof guide](erdos/509/original/Guide.md)

### [Tang’s fixed-degree conjecture · Erdős #1044](erdos/1044/)

**For every positive degree $n$, the polynomial $z^n-1$ minimizes the largest component boundary length.** The comparison covers all monic degree-$n$ polynomials $p$ with roots in the closed unit disk. The components are those of $\{z \in \mathbb C : |p(z)| < 1\}$.

Tang proved the fixed-degree result for degrees one and two. The Lean proof covers every degree, with a single argument for all $n \ge 100$.

[Palomar registration · 2 Jan 2027](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000028) · [Verified Lean proof](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/Solution.lean) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52035527588) · [Proof guide](erdos/1044/#how-the-proof-works)

## Research preprints

**Partial Lean formalizations · Version 1 · 30 December 2026**

These five papers present proposed proofs for independent review. Lean verifies selected steps. Each main result still depends on arguments given only in the manuscript.

| Preprint | What Lean proves | What remains on paper |
| --- | --- | --- |
| [Sárközy–Sós 7.1 · Positive linear forms](research/positive-linear-forms/) · [PDF](research/positive-linear-forms/manuscript.pdf) · [Overview](research/positive-linear-forms/OVERVIEW.md) · [Checks](research/positive-linear-forms/VERIFICATION.md) | Sufficiency of the proposed criterion, digit counts and Proposition 5.1 | The application in §6, full necessity and the classifications |
| [Sharp binary inverse Erdős–Fuchs](research/binary-inverse/) · [PDF](research/binary-inverse/manuscript.pdf) · [Overview](research/binary-inverse/OVERVIEW.md) · [Checks](research/binary-inverse/VERIFICATION.md) | A finite covariance bound and a conditional transfer theorem | The probability estimates and construction of an infinite set attaining the fourth-root error bound |
| [Cyclic Fuglede · Orders $4p^a q^b$](research/cyclic-spectral-sets/) · [PDF](research/cyclic-spectral-sets/manuscript.pdf) · [Overview](research/cyclic-spectral-sets/OVERVIEW.md) · [Checks](research/cyclic-spectral-sets/VERIFICATION.md) | A partial Gram matrix calculation and two conditional exclusions | Deriving the hypotheses from spectral pairs, the main theorem and the all-sizes corollary |
| [Chen–Tang · Exceptional cutoffs](research/exceptional-cutoffs/) · [PDF](research/exceptional-cutoffs/manuscript.pdf) · [Overview](research/exceptional-cutoffs/OVERVIEW.md) · [Checks](research/exceptional-cutoffs/VERIFICATION.md) | Finite line sums and Fourier phase identities | The continuous construction, rounding, limiting argument and converse |
| [Montgomery–Vaughan · Prefix maxima](research/prefix-maxima/) · [PDF](research/prefix-maxima/manuscript.pdf) · [Overview](research/prefix-maxima/OVERVIEW.md) · [Checks](research/prefix-maxima/VERIFICATION.md) | The finite reduction, results on slopes and consequences for common cutoffs | The construction of the lists required by Proposition 1.2 |

<a name="reading-the-record"></a>

## Verification and credits

Both registered proofs use Lean 4.37.1. Each Palomar record identifies the exact statement, source revision and mechanical checks. The original submissions and later ports have separate dates. Machine verification establishes the formal claims under their stated hypotheses. It does not establish publication priority or constitute human peer review.

Under Karimi’s direction, OpenAI Codex wrote the preprints and partial formalizations and conducted the internal AI reviews. For earlier contributions, see the source credits, the [Erdős #509 acknowledgements](NOTICE) and the [Tang acknowledgements](https://github.com/ksepehr/math/blob/e86c5913479d8ebf77f7db55f314a3f650404448/NOTICE).
