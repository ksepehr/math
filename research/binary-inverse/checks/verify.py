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

def test(n):
    # Exact entries of n*J as coefficient vectors in Z[w]/(w^n+1).
    # n is a power of two, w = exp(pi*i/n) and i = w^(n/2).
    def entry(d):
        p = [0]*n
        for k in range(n):
            j = ((2*k+1)*d+n//2) % (2*n)
            p[j%n] += (-1 if 2*k<n else 1) * (-1 if j>=n else 1)
        return p
    J = {d:entry(d) for d in range(-n+1,n)}
    I = range(n)
    for a,b in product(I, repeat=2):
        # Exact orthogonality for the scaled real entries.
        dot = [0]*n
        for x in I:
            for j,u in enumerate(J[x-a]):
                if not u:
                    continue
                for k,v in enumerate(J[x-b]):
                    dot[(j+k)%n] += u*v*(-1 if j+k>=n else 1)
        check(dot == [n*n*(a==b)]+[0]*(n-1), ("J*J",n,a,b))
        for s in I:
            # K_s = H_s - H_{s+n}, H_t(a,b) = 1[a+b=t].
            def signed(i):
                return (s-i)%n, 1 if i<=s else -1
            j,u = signed(b)
            i,v = signed(a)
            check(all(u*x+v*y==0 for x,y in zip(J[a-j],J[i-b])),
                  ("JK + KJ",n,a,b,s))
    # Compare ordinary antidiagonal labels coefficient by coefficient.
    # Do not reduce site sums modulo anything.
    for t in range(n//2,n):
        check({x+t for x in I}.isdisjoint({x-t for x in I}),("overlap",t))
        for a,b in product(I,repeat=2):
            plus = Counter((a+x*t)+(b+y*t) for x,y in product([-1,1],repeat=2))
            minus = Counter()
            for x,y in product([-1,1],repeat=2):
                minus[(a+x*t)+(b+y*t)] += x*y
            check(plus == Counter([a+b+2*t,a+b-2*t,a+b,a+b]),("F",a,b,t))
            check(minus == Counter({a+b+2*t:1,a+b-2*t:1,a+b:-2}),("G",a,b,t))

for N in (2,4,8,16):
    test(N)
print("PASS  Exact orthogonality, JK_s + K_s J = 0, and opposite-shift signs for N = 2,4,8,16.")
print("Checks finite identities in the covariance section only. No probabilistic step is tested.")
