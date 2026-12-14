"""Rational checks and small counting experiments for logarithmic levels."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random
from graph_checks import check, require


def bounds():
    # exp(1)>2 and exp(1)<3. The crude power-of-two tests suffice.
    for l in range(2,1025):
        require(4*(3*(512*l+1)*2**(2*l)+1) < 2**(20*l-2))
        require(2*(1+(512*l+1)*1000*l)-1 <= (1<<21)*l*l)
        require(4*120**(1000*l)<1000**(1000*l) if l==2 else 4*120**2<1000**2)
        for tD in [Q(1,2),Q(1),Q(2048*l),Q(2**l),Q(2**l,3)]:
            A = tD/4 + 512*l
            require(4*(tD/128+20*l)<A)
            require(tD/1024<=A)
            require(tD/4+512*l>=1)
            if tD>2048*l:
                require(tD/16>20*l)
    return 1023


def count():
    # A scaled family with an actual binding cap. There is a common head z
    # with color i available only to sender i. Each sender has one adjacent
    # partner within its batch. Check every restriction of each instance.
    cases = full = 0
    for n,q,h in [(6,11,3),(6,12,3),(7,10,4)]:
        require((2*Q(n,q))**h/factorial(h) < Q(1,4))
        f = {}
        for mask in range(1<<n):
            # DP by pairs for the exact distribution of requests.
            counts=[1]
            for i in range(0,n,2):
                guys=[j for j in (i,i+1) if j<n and mask>>j&1]
                by=[0]*(len(guys)+1)
                for lab in product(range(q),repeat=len(guys)):
                    if len(set(lab))==len(lab):
                        by[sum(c==j for j,c in zip(guys,lab))]+=1
                out=[0]*(len(counts)+len(guys))
                for k,a in enumerate(counts):
                    for j,b in enumerate(by):
                        out[k+j]+=a*b
                counts=out
            f[mask]=sum(counts[:h+1])
            full+=int(sum(counts)>f[mask])
            for j in range(n):
                if mask>>j&1:
                    require(2*f[mask]>=q*f[mask^(1<<j)])
                    cases+=1
    return cases,full


def loads():
    rng=Random(81)
    maximum=tests=0
    for n in range(2,13):
        for m in (1,2,7,40):
            # Cyclic factorization, a fresh label for each physical layer.
            E=[(x,y) for j in range(m) for x in range(n) for y in range(x+1,n)]
            q=m*n
            seed=[j*n+(x+y)%n for j in range(m) for x in range(n) for y in range(x+1,n)]
            at=check(n,E,seed,q)
            for _ in range(12):
                vc=rng.sample(range(q),n)
                loads=[0]*n
                change=[]
                for i,((x,y),c) in enumerate(zip(E,seed)):
                    if vc[x]==c or vc[y]==c:
                        change.append(i)
                        loads[y if vc[x]==c else x]+=1
                k=max(loads)
                maximum=max(k,maximum)
                result=seed[:]
                used=[set() for _ in range(n)]
                for i in change:
                    x,y=E[i]
                    a=min(set(range(q,q+2*k+1))-used[x]-used[y])
                    result[i]=a
                    used[x].add(a)
                    used[y].add(a)
                check(n,E,result,q+2*k+1,vc)
                tests+=1
    return tests,maximum


if __name__=="__main__":
    print("levels",bounds(),"ratios and binding cases",count(),"cleanup and max load",loads())
