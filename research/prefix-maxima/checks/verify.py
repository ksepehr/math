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

# Carry b*(R-c*t) with c=a/b. The squared error is quadratic between
# consecutive integers. At jumps test both one-sided values.
sets = good = 0
for flags in product([0,1], repeat=10):
    A = [i+1 for i,v in enumerate(flags) if v]
    counts = Counter(i+j for i,j in product(A,repeat=2))
    R = [sum(v for k,v in counts.items() if k <= j) for j in range(41)]
    sets += 1
    for a,b in [(1,5),(1,2),(1,1),(3,2),(2,1)]:
        err = [b*n-a*j for j,n in enumerate(R)]
        sup = integral3 = 0
        for N in range(1,41):
            left,right = err[N-1],err[N-1]-a
            sup = max(sup,abs(left),abs(right),abs(err[N]))
            integral3 += left**2+left*right+right**2
            if N < 4:
                continue
            check(integral3 <= 3*N*sup**2,("integral",flags,a,b,N))
            for H in (1,3,8,42):
                ss = sum((v-(err[j-H] if j>=H else 0))**2
                         for j,v in enumerate(err[:N+1]))
                check(ss<=4*(N+1)*sup**2,("increment",flags,a,b,N,H))
            if sup**4 <= b**4*N:
                good += 1
                M = 2 if N < 16 else 4
                check(M**2<=N<M**4 and M*abs(a*M**2-b*R[M**2])<=b*M**2,
                      ("slope interval",flags,a,b,N,M))
check(sets==1024 and good>0,"coverage")
print("PASS  1024 subsets, five slopes, N = 4 through 40, four increments.")
print("Slope interval checks with normalized maximum at most one:",good)
print("Only finite inequalities in the corollary and slope proof are checked. No existence claim.")
