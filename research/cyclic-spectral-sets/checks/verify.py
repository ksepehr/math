"""Finite diagnostic for a proposed proof. Run with Python 3.12, no arguments.
Research directed by Sepehr Karimi (@ksepehr). OpenAI Codex (GPT-6.3 Astra)
developed the mathematics, partial Lean proof, manuscript and this check.
A pass checks the items reported below only. No infinite theorem is verified.
"""

from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import prod

def check(condition, detail):
    if not condition:
        raise ValueError(detail)

# G = C4 x C9 x C25. Each coordinate has prime-power order p^2.
P = (2,3,5)
M = tuple(p*p for p in P)
Y = [(c,3*k,5*l+(c+k*k)%5) for c,k,l in product(range(4),range(3),range(5))]

# A monomial for a primitive p^2-th root. Eliminate the top p-digit
# p-1 using 1 + w^p + ... + w^((p-1)p) = 0. Tensor across axes.
@lru_cache(None)
def monomial(p,t):
    a,b = divmod(t,p)
    return [(t,1)] if a<p-1 else [(j*p+b,-1) for j in range(p-1)]

@lru_cache(None)
def phase(primes,residues):
    terms = [monomial(p,t) for p,t in zip(primes,residues)]
    return [(tuple(x for x,_ in c),prod(y for _,y in c)) for c in product(*terms)]

def zero(points,d,primes):
    coefficients = Counter()
    for x in points:
        r = tuple((a*b)%(p*p) for a,b,p in zip(x,d,primes))
        for key,sgn in phase(primes,r):
            coefficients[key] += sgn
    return not any(coefficients.values())

def spectrum(X,Y,primes):
    check(len(set(X))==len(X)==len(set(Y))==len(Y),"cardinality")
    for a,b in combinations(Y,2):
        check(zero(X,tuple(x-y for x,y in zip(a,b)),primes),("nonzero Gram entry",a,b))

def marks(X):
    return {(axis,k) for axis,p in enumerate(P) for k in [1,2]
            if zero(X,tuple(p**(2-k) if j==axis else 0 for j in range(3)),P)}

marked = marks(Y)
check(marked=={(0,1),(0,2),(1,2),(2,2)},marked)
T = [x for x in product(*map(range,M))
     if all((x[i]//(P[i]**(2-k)))%P[i]==0 for i,k in marked)]
check(len(T)==15,"reflected complement")
for u in [0,1,2]:
    X = [(c,i+3*((u*c+i*i)%3),j+5*((j*j+u)%5))
         for c,i,j in product(range(4),range(3),range(5))]
    spectrum(X,Y,P)
    check(marks(X)=={(i,3-k) for i,k in marked},"mark reflection")
    for c,d in product(range(4),repeat=2):
        spectrum([x[1:] for x in X if x[0]==c],[y[1:] for y in Y if y[0]==d],P[1:])
    sums = Counter(tuple((a+b)%m for a,b,m in zip(x,t,M)) for x,t in product(X,T))
    check(len(sums)==900 and set(sums.values())=={1}, "tiling")
print("PASS  One spectrum, three 60-point sets, 48 section tests and one 15-point complement.")
print("Only instances in C4 x C9 x C25. This order overlaps earlier results.")
