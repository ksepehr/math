"""Finite diagnostic for a proposed proof. Run with Python 3.12, no arguments.
Research directed by Sepehr Karimi (@ksepehr). OpenAI Codex (GPT-6.3 Astra)
developed the mathematics, partial Lean proof, manuscript and this check.
A pass checks the items reported below only. No infinite theorem is verified.
"""

from collections import Counter
from itertools import product

def check(actual, expected, subject):
    if actual != expected:
        raise ValueError((subject, actual, expected))

def digits(radix, allowed, limit):
    xs = [0]
    place = 1
    while place <= limit:
        xs = [x+place*a for x in xs for a in allowed if x+place*a <= limit]
        place *= radix
    return xs

# The example in digits.tex, E = {0,1,5}. Generate A independently of any
# representation counts by reading binary digits at positions 3k and 2.
limit = 8191
A = [0]
for j in range(limit.bit_length()):
    if j % 3 == 0 or j == 2:
        A += [x + 2**j for x in A]
R = Counter(a+2*b+32*c for a,b,c in product(A,A,A) if a+2*b+32*c <= limit)
for n in range(limit+1):
    check(R[n], sum(n >= s for s in [0,8,128,136]), ("1,2,32", n))
check(R[135], 3, "before stabilization")
check(R[136], 4, "stabilization")
print("PASS  (1,2,32) counts through 8191. First four at 136 for this example.")

# The composite-base illustration at the end of return.tex.
D = {a+6*b+60*c for a,b,c in product(range(2),range(5),range(3))}
check(len(D), 30, "digit cardinality")
limit = 50000
A = [3*x+r for x in digits(900, D, limit//3) for r in range(3) if 3*x+r<=limit]
R = Counter(a+30*b for b in A if 30*b<=limit for a in A if a+30*b<=limit)
holes = [n for n in range(limit+1) if R[n]==0]
check(holes, [*range(6,18),*range(24,30),*range(42,48)], "three intervals")
check(max(R.values()), 1, "no excess")
print("PASS  (1,30) counts through 50000. Holes 6–17, 24–29 and 42–47.")
print("Finite checks only. They do not prove necessity, minimality or either tail.")
