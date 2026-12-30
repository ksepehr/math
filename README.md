# Mathematical proofs

A collection of mathematical proofs and verification notes maintained by [@ksepehr](https://github.com/ksepehr). Each entry identifies the exact statement, the public source and the checks a reader can reproduce.

## Complex analysis

| Problem | Result | Proof and checks |
| --- | --- | --- |
| [Erdős 509](erdos/509/) | The closed unit sublevel set of every nonconstant monic complex polynomial admits a finite disk cover with total radius at most two. | [Original Lean proof](erdos/509/original/proofs/Erdos509.erdos_509.lean) · [December 15 submission](https://github.com/lefttosolve2/open-math-agents/pull/298833) · [Verification record](erdos/509/#verification) |
| [Erdős 1044, Tang’s fixed-degree variant](https://github.com/ksepehr/open-math-agents/tree/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree) | Among monic degree-$n$ polynomials with all roots in the closed unit disk, $z^n-1$ minimizes the largest component boundary length of the open unit sublevel set. | [Standalone Lean proof](https://github.com/ksepehr/open-math-agents/blob/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree/Root.lean) · [Local verification](https://github.com/ksepehr/open-math-agents/blob/faac1126d69d07ae6342d493a09f70e4404939dc/research/tang-fixed-degree/Evidence.json) |

## Research preprints

**Version 1 · 30 December 2026** · Proposed proofs for independent review. The Lean files check selected parts of each argument. No human peer review, complete formalization or priority determination is claimed.

[@ksepehr](https://github.com/ksepehr) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematics, wrote the preprints and partial formalizations, and carried out the internal AI reviews.

| Subject | Question and scope | Read and verify |
| --- | --- | --- |
| [Positive linear forms](research/positive-linear-forms/) | Positive-coefficient Sárközy–Sós 7.1. A proposed criterion for eventual constancy, with classifications of counts and sets. | [PDF](research/positive-linear-forms/manuscript.pdf) · [Overview](research/positive-linear-forms/OVERVIEW.md) · [Checks](research/positive-linear-forms/VERIFICATION.md) |
| [Sharp binary inverse Erdős–Fuchs](research/binary-inverse/) | A proposed fourth-root error bound at all large cutoffs for a single set of distinct integers. | [PDF](research/binary-inverse/manuscript.pdf) · [Overview](research/binary-inverse/OVERVIEW.md) · [Checks](research/binary-inverse/VERIFICATION.md) |
| [Cyclic Fuglede](research/cyclic-spectral-sets/) | Spectral pairs and common tiling complements for cyclic groups of order $4p^a q^b$ with distinct odd primes. | [PDF](research/cyclic-spectral-sets/manuscript.pdf) · [Overview](research/cyclic-spectral-sets/OVERVIEW.md) · [Checks](research/cyclic-spectral-sets/VERIFICATION.md) |
| [Exceptional cutoffs](research/exceptional-cutoffs/) | Small mean-square errors along a sequence of cutoffs in the binary Chen–Tang question. | [PDF](research/exceptional-cutoffs/manuscript.pdf) · [Overview](research/exceptional-cutoffs/OVERVIEW.md) · [Checks](research/exceptional-cutoffs/VERIFICATION.md) |
| [Prefix maxima](research/prefix-maxima/) | A proposed answer to the Montgomery–Vaughan prefix question at exceptional cutoffs. | [PDF](research/prefix-maxima/manuscript.pdf) · [Overview](research/prefix-maxima/OVERVIEW.md) · [Checks](research/prefix-maxima/VERIFICATION.md) |

## Reading the record

The original submission dates refer to the linked artifacts. Later ports may use different Lean versions or make the mathematical statement more explicit. Verification establishes what follows from the formal hypotheses. It does not determine publication priority or replace expert review.

OpenAI Codex developed the arguments and formalizations under @ksepehr’s direction. See the individual proof files for source credits and [NOTICE](NOTICE) for acknowledgements.
