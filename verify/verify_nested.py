"""Exact examples and exhaustive checks for successive minimum-deficiency lifts."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from math import comb
from random import Random

from graph_checks import (check, degrees, density, graph, matchings,
                          pairs, quotient, require, weighted_subsets)


def choice(n, E, q):
    rows = list(weighted_subsets(n, E))
    k = max([q] + [(2*e+len(X)-2)//(len(X)-1) for X,e,_ in rows])
    if k == q:
        return None
    near = [(k*(len(X)-1)-2*e,len(X),tuple(sorted(X)))
            for X,e,B in rows if 2*e>(k-1)*(len(X)-1)]
    f,h,H = min(near)
    require(0<=f<h-1 and f%2==0)
    for Y,e,_ in rows:
        require(k*(len(Y)-1)-2*e >= min(f,len(Y)-1))
    m,F,_ = quotient(n,E,[H])
    require(density(m,F)<=k)
    return f,H,k


def wrong_order():
    E=3*pairs(5)
    ec=[5*j+(x+y)%5 for j in range(3) for x,y in pairs(5)]
    E.pop(0)
    ec.pop(0)
    # The deleted 01 of color 1 gives two extra holes.
    cross=[(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)]
    cc=[1,2,4,0,1,6]
    spare=sorted(set(range(15))-set(cc))
    require(len(spare)==10)
    E+=cross+[(5,6)]*10
    ec+=cc+spare
    check(7,E,ec,15)
    require(max(degrees(7,E))==13 and density(7,E)==15)
    sets=[X for X,e,_ in weighted_subsets(7,E) if 2*e>14*(len(X)-1)]
    require(sets==[frozenset(range(5)),frozenset(range(7))])
    m,F,_=quotient(7,E,[sets[0]])
    require(m==3 and len(F)==16 and density(m,F)==16)
    require(choice(7,E,14)==(0,tuple(range(7)),15))
    return 15,16


def sweep():
    seen=proper=choices=pad=0
    for n,t in [(3,7),(4,4),(5,2),(6,1)]:
        for weights in product(range(t+1),repeat=comb(n,2)):
            E=graph(n,weights)
            D=max(degrees(n,E))
            q=D+1
            seen+=1
            data=choice(n,E,q)
            if data is None:
                continue
            f,H,k=data
            choices+=1
            proper+=int(len(H)<n)
            idx={v:i for i,v in enumerate(H)}
            h=len(H)
            inside=[(idx[x],idx[y]) for x,y in E if x in idx and y in idx]
            for M in matchings(list(range(h)),f//2):
                require(density(h,inside+M)==k and max(degrees(h,inside+M))<k)
                pad+=int(bool(M))
    return seen,choices,proper,pad


def tower(rng,h,g,depth,same,pad):
    gap=g+1+(0 if same else depth)
    a=gap+(2*gap*depth+5+h-1)//h
    k0=a*h
    D=k0-gap
    q=D+g
    erased={(2*i,2*i+1) for i in range(pad)}
    E=[]
    cyc=[]
    for j in range(a):
        for x,y in pairs(h):
            if j==0 and (x,y) in erased:
                continue
            E.append((x,y))
            cyc.append(j*h+(x+y)%h)
    base=len(E)
    n=h
    # Add a sequence of pairs whose compressed triangle indices decrease
    # by one at each level, or stay the same. End with one outside unit.
    slack=[x for x,b in enumerate(degrees(h,E)) for _ in range(D-b)]
    rng.shuffle(slack)
    for level in range(1,depth+1):
        excess=gap-(0 if same else level)
        E += [(n,n+1)]*(D-excess)
        for t in (n,n+1):
            E += [(slack.pop(),t) for _ in range(excess)]
        n+=2
    last=rng.randint(1,min(len(slack),5))
    E += [(slack.pop(),n) for _ in range(last)]
    n+=1
    require(max(degrees(n,E))==D)
    parts=[(x,) for x in range(n)]
    entries=list(enumerate(E))
    records=[]
    for level in range(depth+1):
        m=len(parts)
        F=[edge for _,edge in entries]
        B=degrees(m,F)
        require(all(b<=D-g*(len(part)-1) for b,part in zip(B,parts)))
        data=choice(m,F,q)
        require(data is not None)
        f,H,k=data
        width=h if level==0 else 3
        require(k==k0-(0 if same else level))
        require(H==tuple(range(width)) and f==2*(pad if level==0 else 0))
        inside=[(t,(x,y)) for t,(x,y) in entries if x<width and y<width]
        old=[t for t,_ in inside]
        core=[edge for _,edge in inside]
        if not level:
            require(old==list(range(base)))
            augmented=core+sorted(erased)
            word=cyc+[(x+y)%h for x,y in sorted(erased)]
            # For every possible padding, independently verify all odd sets.
            for M in matchings(list(range(h)),pad):
                require(density(h,core+M)==k and max(degrees(h,core+M))<k)
        else:
            augmented=core
            word=list(range(k))
        at=check(width,augmented,word,k)
        omit=[set(range(k))-x for x in at]
        require(sum(map(len,omit))==len(set.union(*omit))==k)
        boundary=[[] for _ in range(width)]
        rest=[]
        def image(i):
            return max(0,i-width+1)
        for t,(x,y) in entries:
            if x<width and y<width:
                continue
            if min(x,y)<width:
                boundary[min(x,y)].append(t)
            rest.append((t,(image(x),image(y))))
        require(all(len(O)>=g*len(P)+len(L) for O,P,L in
                    zip(omit,parts[:width],boundary)))
        records.append((k,old,word[:len(old)],omit,boundary,parts[:width]))
        entries=rest
        parts=[sum(parts[:width],())]+parts[width:]
    require(choice(len(parts),[e for _,e in entries],q) is None)
    require(len(parts)==2 and len(entries)==last)
    require(q>=n+last)
    names=list(range(q))
    rng.shuffle(names)
    vc=names[:n]
    ec=[None]*len(E)
    for c,(t,_) in zip(names[n:],entries):
        ec[t]=c
    for k,old,word,omit,boundary,children in reversed(records):
        renaming={}
        for O,L,P in zip(omit,boundary,children):
            holes=sorted(O)
            rng.shuffle(holes)
            prescriptions=[ec[t] for t in L]+[vc[x] for x in P]
            require(None not in prescriptions and len(holes)>=len(prescriptions))
            for i,c in zip(holes,prescriptions):
                require(i not in renaming and c not in renaming.values())
                renaming[i]=c
        left=sorted(set(range(k))-set(renaming))
        pool=sorted(set(range(k0))-set(renaming.values()))
        rng.shuffle(pool)
        renaming.update(zip(left,pool))
        for t,i in zip(old,word):
            require(ec[t] is None)
            ec[t]=renaming[i]
    check(n,E,ec,k0,vc)
    return len(records),len(E),max(len(P) for P in parts)


def lifts():
    rng=Random(1581)
    results=[tower(rng,h,g,d,s,p) for _ in range(3) for h in (3,5,7)
             for g in (1,2,3) for d in range(1,1+(12-h)//2)
             for s in (False,True) for p in range(1 if s else (h-1)//2)]
    return len(results),sum(z[0] for z in results),sum(z[1] for z in results),max(z[2] for z in results)


if __name__=="__main__":
    print("minimum-size loss",wrong_order(),flush=True)
    print("lifts, contractions, edges, max order",lifts(),flush=True)
    print("scanned, selected, proper, nonempty augmentations",sweep())
