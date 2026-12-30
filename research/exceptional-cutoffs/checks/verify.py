"""Finite diagnostic for a proposed proof. Run with Python 3.12, no arguments.
Research directed by Sepehr Karimi (@ksepehr). OpenAI Codex (GPT-6.3 Astra)
developed the mathematics, partial Lean proof, manuscript and this check.
A pass checks the items reported below only. No infinite theorem is verified.
"""

from collections import Counter
from itertools import product

def check(condition, detail):
    if not condition:
        raise ValueError(detail)

# Compute a Fourier transform in a primitive p-th root basis. Reduction
# uses 1+w+...+w^(p-1)=0. No floating point calculation is used.
def transform(p):
    F = range(p)
    lines = [(1,i) for i in F]+[(0,1)]
    for sign in [-1,1]:
        for x,y in product(F,repeat=2):
            raw = []
            for a,b in lines:
                counts = Counter((sign*t*(a*x+b*y))%p for t in range(1,p))
                poly = [counts[i]-counts[p-1] for i in range(p-1)]
                check(not any(poly[1:]),("nonconstant term",p,x,y,sign))
                raw.append(poly[0])
            expected = p*p*(x==0 and y==0)-1
            check(sum(raw)==expected,("collapsed transform",p,x,y))
            # Test a basis of all zero-sum weights. This covers every
            # noncollapsing label, also when C and p+1 have a common factor.
            perp = [int((a*x+b*y)%p==0) for a,b in lines]
            check(sum(perp)==(p+1 if (x,y)==(0,0) else 1),"perpendicular directions")
            for i in F:
                check(raw[i]-raw[-1]==p*(perp[i]-perp[-1]),("line",p,x,y,i))

for p in [2,3,5,7,11,13]:
    transform(p)
print("PASS  Both signs and both line identities over F_p for p = 2,3,5,7,11,13.")
print("All grid points including zero. The interpolation and rounding are outside this check.")
