"""Exact finite checks of the marked-set and arrival estimates, Sections 24–25."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as R
from itertools import combinations, product
from math import comb
from random import Random
from graph_checks import require

rng=Random(105731)


def discounts():
    stats=Counter()
    # Includes a one-layer step. All large powers are integers even at the
    # very small absolute marking rate in the proof.
    for p in (R(1,100000),R(1,81),R(1,23)):
        for u in [10**4,10**5,10**9,10**30]:
            for s in (1,u//2,u):
                k=u**8
                ell=k//s
                for M in (k,k*101,k*k):
                    rate=1000*s*s/(p*p*M)
                    require(0<rate<1)
                    for n in (M+1,2*M,M**2):
                        first=((n-10/p)*p*ell/(4*s)-ell)/ell
                        require(first>=p*n/(5*s))
                        sec=((p*n/(5*s)-10/p)*p*ell/(4*s)-ell)/2
                        require(sec>=p*p*n*ell/(100*s*s))
                        # For every set needing a discount, removing ell/2
                        # units suffices even with all degrees saturated.
                        require(sec*rate>=ell/2)
                        require(2*rate/s==2000*s/(p*p*M))
                        stats['scales']+=1
    # Exact double count for each induced subgraph of small marking patterns.
    # Two identical cycles counted as separate physical copies.
    for v in (5,6,7,8):
        edges=[(x,(x+1)%v) for x in range(v)]*2
        d=4
        for bits in range(1<<v):
            Z={i for i in range(v) if bits>>i&1}
            for X in [set(range(v)),set(range(v-1)),set(range(1,v-1))]:
                boundary=sum((i in X)!=(j in X) for i,j in edges)
                zz=sum(i in X&Z and j in X&Z for i,j in edges)
                into={i:sum((i==x and y in Z) or (i==y and x in Z)
                            for x,y in edges) for i in X}
                for a in range(1,d+1):
                    good={i for i in X if into[i]>=a}
                    require(d*len(X&Z)>=a*len(good)-boundary)
                    require(2*zz>=a*len(good&Z)-boundary)
                    stats['marking']+=1
    return stats


def transfers():
    # Two copies of the same 1-factorization, independent name labels.
    # Count gate influences on full K1 options, allowing rectangular arms.
    stats=Counter()
    for n in [7,9,12,15]:
        d=2*n
        def mate(i,x):
            return n+(x+i)%n if x<n else (x-n-i)%n
        x,y=0,n+1
        a,b=0,2
        options=[]
        atoms=Counter()
        for k in range(d):
            if k in (a,b):continue
            u,v=mate(k,x),mate(k,y)
            p,q=mate(a,u),mate(b,v)
            initial={x,y,u,v,p,q}
            if x in {u,v,p,q} or y in {u,v,p,q}:continue
            def arms(c,h,X):
                for j in range(d):
                    if j in (a,b,k):continue
                    w,t=mate(j,h),mate(j,X)
                    r=mate(c,t)
                    if not ({w,t,r}&initial):
                        yield j,w,t,r
            for (i,w,t,r),(j,z,l,s) in product(arms(a,u,p),arms(b,v,q)):
                if i==j or {w,t,r}&{z,l,s}:continue
                roles=(u,p,w,t,r,v,q,z,l,s)
                used=frozenset(roles)
                require(used.isdisjoint((x,y)))
                options.append(used)
                for index,site in enumerate(roles):
                    atoms[index,site]+=1
        require(options and max(atoms.values())<=2*d*d)
        affected=Counter(z for A in options for z in A)
        require(max(affected.values())<=20*d*d)
        require(sum(affected.values())<=10*d**3)
        require(sum(w*w for w in affected.values())<=200*d**5)
        p0=R(1,100000)
        freq=Counter(map(len,options))
        require(sum(m*p0**k for k,m in freq.items())>=len(options)*p0**10)
        if n==7:
            # Full distribution over independent binary gates, p=1/2.
            weights=Counter(sum(1<<z for z in A) for A in options)
            total=sum(sum(m for mask,m in weights.items() if mask&bits==mask)
                      for bits in range(1<<(2*n)))
            require(R(total,1<<(2*n))==sum(R(m,2**k) for k,m in freq.items()))
            stats['gate_masks']+=1<<(2*n)
        stats['menus']+=1
        stats['options']+=len(options)
    return stats


def one_stage(f,ell,events):
    # A good layout has at most v neighbors per name. A neighbor chooses
    # at most one name from the given set, with probability 1/ell per entry.
    v=max(sum(i in row for row in events) for i in range(f))
    z=(1-1/ell)**v
    l=f*z
    # survival probabilities on each subset, before independent thinning,
    # computed from the actual product of the avoidance probabilities
    Q={}
    active={i:sum(i in row for row in events) for i in range(f)}
    for bits in range(1<<f):
        S=[i for i in range(f) if bits>>i&1]
        pr=R(1)
        for row in events:
            pr*=1-len(set(row)&set(S))/ell
        for i in S:
            pr*=z/(1-1/ell)**active[i]
        Q[bits]=pr
        require(0<=pr<=z**len(S))
    # Superset inversion gives exact probabilities of complete live sets.
    probs=Q.copy()
    for i in range(f):
        for bits in probs:
            if not bits>>i&1:
                probs[bits]-=probs[bits|1<<i]
    require(sum(probs.values())==1 and min(probs.values())>=0)
    sizes={m:bin(m).count('1') for m in probs}
    require(sum(p*sizes[m] for m,p in probs.items())==l)
    var=sum(p*(sizes[m]-l)**2 for m,p in probs.items())
    require(var<=f)
    err=sum(p*abs(sizes[m]-l) for m,p in probs.items())
    require(err**2<=var)
    for i in range(f):
        prob=sum(p/max(sizes[m],l) for m,p in probs.items() if m>>i&1)
        require(R(1,f)-err/l**2<=prob<=R(1,f))
    return len(probs)


def arrivals():
    stats=Counter()
    for f in range(3,9):
        for _ in range(27):
            events=[rng.sample(range(f),rng.randrange(1,f+1)) for _ in range(rng.randrange(1,5))]
            stats['live_masks']+=one_stage(f,R(f),events)
    for m in range(1,11):
        for r in range(1,m+1):
            for f in range(1,r+1):
                counts=Counter(E for L in combinations(range(m),r) for E in combinations(L,f))
                den=comb(m,r)*comb(r,f)
                require(len(counts)==comb(m,f))
                require(set(counts.values())=={den//comb(m,f)})
                require(sum(w for E,w in counts.items() if 0 in E)*m==den*f)
                stats['truncations']+=den
    # Exhaust subsets of the direct and reverse comparison supports.
    for _ in range(2000):
        n=rng.randrange(3,25)
        w=[R(rng.randint(1,32),32) for _ in range(n)]
        sets=[set(rng.sample(range(n),rng.randrange(1,n+1))) for _ in range(9)]
        B=max(max(map(len,sets)),max(sum(i in S for S in sets) for i in range(n)))
        require(sum(sum(w[i] for i in S)**2 for S in sets)<=B**2*sum(w))
        stats['comparisons']+=1
    # Exact numerical margins in the first 99% of stages.
    for k in [10**3,10**6,10**17]:
        for lam in (R(999,1000),R(1)-R(1,10**7)):
            for j in [0,k//2,99*k//100-1]:
                p=1-lam*j/k
                require(p>=R(1,100))
                require(R(995,1000)*R(998,1000)>=R(99,100))
                require(R(99,100)<=lam)
                stats['stage_margins']+=1
            require(R(99*k//100,k)*R(99,100)*R(998,1000)>R(96,100))
    # Distinct old labels are charged against their own portions of the
    # main partition including weights on two parallel copies.
    for k in (100,250,500):
        m=10000
        K=R(99,100)
        L=R(999,1000)
        p=[1-L*j/k for j in range(99*k//100)]
        b=R(1,1000)
        bad=Counter(rng.randrange(k) for _ in range(int(k*m*b)))
        marginal=sum(R(bad[j],k)/(p[j]*K*m) for j in bad if j<len(p))
        require(marginal<=300*b)
        stats['bad_color_partitions']+=1
    # A geometric class can have cardinality below d. One interval per
    # occupied scale is already included in the additive bound.
    for _ in range(500):
        d=rng.randrange(5,50)
        mult=Counter(rng.randrange(40) for j in range(rng.randrange(10,d*d)))
        load=sum(R(m,2**j) for j,m in mult.items())
        weighted=sum(R((m+d-1)//d,2**j) for j,m in mult.items())
        require(weighted<=2+load/d)
        stats['short_cycle_classes']+=1
    return stats


if __name__=="__main__":
    print("Sections 24–25", dict(discounts()+transfers()+arrivals()))

