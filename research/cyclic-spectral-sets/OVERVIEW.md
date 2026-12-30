# One complement shared by every partner of a spectrum

**Research preprint · v1 · 30 December 2026**

Sepehr Karimi ([@ksepehr](https://github.com/ksepehr)) directed the research. OpenAI Codex (GPT-6.3 Astra) developed the mathematical argument, formalized parts in Lean, wrote the manuscript and prepared this guide. Reviews so far have been by AI. No external acceptance or priority is asserted.

## The question

Mark positions on a circle divided into $N$ equally spaced places. A tiling is a collection of translations of this pattern in which each place occurs exactly once. A spectrum is another kind of description. Take as many frequencies as there are marked positions, draw the corresponding waves around the circle, and record their values on just the marks. A list of frequencies is a spectrum if the resulting columns are mutually orthogonal.

Fix a spectrum $Y$. There may be many sets $X$ that have this spectrum. Can one choose translations **using only $Y$** that tile with every such $X$? We propose an affirmative answer when $N=4p^a q^b$ for distinct odd primes $p,q$ and positive integers $a,b$. The argument handles the case where the size of the spectrum is divisible by four. The [all-sizes corollary](tex/theorem.tex) uses results of Cui and Liang for the other sizes.

## Where to look for the translations

Think of each position as three addresses, its residues modulo $4$, $p^a$ and $q^b$. On each axis read digits starting with the units. A digit is marked for a set when, at every earlier prefix, the points divide equally among the next letters. There is a matching zero among the sums of waves over the set.

We aim to prove that each marked digit of $Y$ specifies a marked digit of $X$, by reversing the order of the places on its axis. This gives one candidate complement. Fix these specified places to zero and let the other digits vary freely.

## Why this would work

If two sums of a point and a translation coincide, the difference of the points must equal a difference of translations. For two distinct points in $X$, the proof seeks an axis where they **first** differ at a specified place. A difference of translations cannot start there. Two translations agreeing through the preceding digits must also agree at this fixed digit. This rules out collisions even though addition can involve carries. Once the count of marked places is known, the numbers of points and translations multiply to $N$, so there are enough sums to cover the circle.

## The difficulty with four

The proof divides the wave table into rectangles. In each rectangle the entries are products of a row factor and a column factor. The rectangles change as one reads the digits on the two odd axes. The process needs to respect the actual fourth roots of unity. The two binary digits of the residue modulo four must be handled in a definite order, sometimes undoing an earlier split.

The last obstruction has two whole rectangles with one column label. Each carries a group of original columns. The row digits lie on two crossing lines. A mixed frequency has one of two signs. Comparing an original column with a later one gives a different restriction for each sign. For one key inequality, form a matrix of inner products using only part of the columns. The omitted columns contribute a nonnegative quadratic form. Equality in a bound on the constant vector would force the sum of the rows to vanish in characteristic two, contradicting full row rank. The resulting restrictions allow a descent through the remaining digits until the exceptional configuration becomes impossible.

The paper also predicts that, at sizes divisible by four, **every one of the sixteen pairings** of a residue class of $X$ and a residue class of $Y$ gives a spectral pair after removing the binary coordinate. Balance in the four classes alone would be insufficient. See the [scope and prior cases](README.md) and the [local checks](VERIFICATION.md).

The proposed result covers one family of cyclic groups and one implication. The full cyclic and real-line questions are outside its scope.
