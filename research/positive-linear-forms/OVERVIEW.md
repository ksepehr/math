# When do weighted sums have a constant number of representations?

**Proposed solution for positive coefficients in Sárközy–Sós 7.1**  
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized parts in Lean, and drafted the manuscript and this explanation.

Fix a list of at least two positive integer weights. Can we choose one infinite set of nonnegative integers so that every sufficiently large integer occurs equally often as a weighted sum? We take one element from the set for each position. We count positions separately and allow repeated entries.

**The proposed answer.** All the weights must be distinct powers of the same integer base. The base must be at least two, and one of the weights must be one. Their exponents must tile the whole integer line by translation. In other words, shifted copies of that finite list of positions must cover each integer exactly once. These conditions also suffice. The original question introduces integer coefficients. The manuscript treats positive coefficients.

## Why digit positions matter

Multiplication by a power of the base shifts the digits. Start with a tiling by the exponent set. Use the nonnegative translation positions as the places where the elements of our set can have arbitrary digits. Set the other digits equal to zero. Away from the origin, each place in the sum receives precisely one free digit. A finite repair covers any gaps at the beginning. The spare digits in the resulting overlaps can be chosen freely once the target is large enough. Each choice determines all the other digits.

For weights **1, 2, 32**, the shift lengths are 0, 1 and 5. Translates by multiples of three tile the integers. On the nonnegative side the first missing place is 2. Adding that place makes positions 3 and 7 double. These two spare binary digits give four representations of every sufficiently large integer. The paper's proposed rule for multiplicities says that four is the least possible eventual count here.

## Why a different construction cannot evade the criterion

The hard part is to start with an arbitrary witness and force the common base. The generating function of the counts is a product of copies of one series evaluated at different powers. A periodic tail makes this product rational. After removing noncyclotomic factors, the argument records divisibility by primes as integer coordinates. The remaining information is encoded by a rational function in those coordinates.

Two restrictions drive the proof. First, suppose the nonzero integer coefficients occupied a positive fraction of a lattice plane at arbitrarily large scales. Along a suitable subsequence a normalized logarithmic expression would approach a nondegenerate Gaussian distribution. The product equation gives a uniform bound on the same quantity. To obtain the Gaussian approximation, group frequencies by the number of times a chosen prime divides them. A deeper average eliminates most frequency pairs in a group. The contradiction, applied to the intersections of the denominator factors, leaves only finitely many periodic rays.

Second, comparisons at roots of unity produce quantities between zero and one on the tail. Two different essential directions would introduce two independent integer variations into that range. This forces a single direction. It gives the common base, and the resulting one-dimensional recurrence supplies the tiling.

The paper also proposes a rule for every attainable constant, a decision procedure for specified eventually periodic counts and a description of all witnessing sets by a finite initial choice and repeating digit rules.

**Verification boundary.** Lean checks the digit construction and the four-count example. It also proves the [valuation-plane proposition](lean/plane/README.md) from its stated assumptions on the logarithms. Applying it to the appropriate factors of the product, completing necessity and proving the later classifications still require mathematical review. For the application, see [§6](tex/rays.tex), especially the proof of Lemma 6.1.
