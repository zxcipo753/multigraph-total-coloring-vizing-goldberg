"""Exact proposal, cancellation, reserve and path checks, including two-cycles."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial
from graph_checks import check,require,expect_bad


def intervals():
    # l reduces by the Bernoulli rule. Test a site with a prescribed layout
    # by complete enumeration of the neighbors' proposal distributions.
    tested=0
    for v in range(1,5):
        for l in (F(6),F(23,4),F(9,2)):
            z=(1-1/l)**v
            for probs in product([(F(0),F(0)),(1/l,F(0)),(F(0),1/l),
                                   (1/l,1/l),(1/l/2,1/l/3)],repeat=v):
                p1=p2=p12=F(1)
                for a,b in probs:
                    p1*=1-a
                    p2*=1-b
                    p12*=1-a-b
                require(min(p1,p2)>=z and p12<=p1*p2)
                keep=p12*(z/p1)*(z/p2)
                require(keep<=z*z)
                tested+=1
    return tested


def status(E,edge_colors,selected,n,q):
    out={};inc=set();used=set()
    for x,j in selected.items():
        require(j not in used,"same physical copy twice")
        used.add(j)
        require(x in E[j])
        y=sum(E[j])-x
        require(y not in inc)
        inc.add(y)
        out[x]=y
    cycles=[]
    paths=[]
    live=set(out)
    for start in sorted(set(out)-inc):
        u=start
        path=[]
        while u in out:
            path.append(u)
            live.remove(u)
            u=out[u]
        paths.append(path)
    while live:
        v=min(live);u=v;cyc=[]
        while u in live:
            live.remove(u)
            cyc.append(u)
            u=out[u]
        require(u==v)
        cycles.append(cyc)
    return cycles,paths


def forest():
    hist=Counter()
    for n in range(2,7):
        # Two disjoint color layers, one for initial sends and one for a
        # reserve. Filler private leaves make every canceled site feasible.
        ed=list(combinations(range(n),2))
        E=ed+ed+[(i,n+i) for i in range(n)]
        ec=[(x+y)%n for x,y in ed]+[n+(x+y)%n for x,y in ed]+[2*n+i for i in range(n)]
        q=3*n
        check(2*n,E,ec,q)
        inc=[[i for i in range(2*len(ed)) if x in E[i]] for x in range(n)]
        # Canonical injections of heads with arbitrary first/second copy.
        for dest in __import__('itertools').permutations(range(n)):
            if any(x==y for x,y in enumerate(dest)):
                continue
            for bits in product(range(2),repeat=n):
                S={x:next(i for i in inc[x] if dest[x] in E[i] and i//len(ed)==bits[x])
                   for x in range(n)}
                if len({ec[j] for j in S.values()})!=n:
                    continue
                cycles,_=status(E,ec,S,n,q)
                for cyc in cycles:
                    hist[len(cyc)]+=1
                    S[cyc[0]]=2*len(ed)+cyc[0]
                left,paths=status(E,ec,S,n,q)
                require(not left)
                new=ec[:]
                for path in paths:
                    for j,x in enumerate(path):
                        new[S[x]]=q+j%2
                vc=[ec[S[i]] for i in range(n)]
                for i in range(n):
                    vc.append(min(set(range(q))-{vc[i],new[2*len(ed)+i]}))
                check(2*n,E,new,q+2,vc)
    require(hist[2]>0 and hist[3]>0)
    return sorted(hist.items())


def backwards():
    # Once incoming positions are distinct and the graph is acyclic,
    # a new sender can have at most one target closing a cycle.
    checked=0
    for n in range(2,7):
        for multi in product(range(-1,n),repeat=n-1):
            f={x:y for x,y in enumerate(multi) if y!=-1}
            if len(set(f.values()))!=len(f) or any(x==y for x,y in f.items()):
                continue
            def cycle(d):
                for x in d:
                    trail=set()
                    u=x
                    while u in d:
                        if u in trail:
                            return True
                        trail.add(u)
                        u=d[u]
                return False
            if cycle(f):
                continue
            bad=sum(cycle({**f,n-1:y}) for y in set(range(n-1))-set(f.values()))
            require(bad<=1)
            checked+=1
    return checked


def quotas():
    # Chain tradeoff in the clipping calculation, scheduling and closing,
    # and all cap-binding assignments in two overlapping tiny cut tests.
    cases=0
    for h in range(1,13):
        for raw in product(range(h+1),repeat=2):
            r,s=map(lambda x:F(x,h),raw)
            if r<=s and r<1:
                ghost=(s-r)/(1-r)
                require(0<=ghost<=1 and (1-r)*(1-ghost)==1-s)
                cases+=1
    n=6; cols=range(5)
    cuts=[{0,1,2,3},{2,3,4,5}]
    allowed={};bind=0
    for mask in range(1<<n):
        U=[x for x in range(n) if mask>>x&1]
        cnt=0
        for word in product(cols,repeat=len(U)):
            f=dict(zip(U,word))
            if any(max(Counter(f[x] for x in V if x in f).values(),default=0)>2 for V in cuts):
                bind+=1
                continue
            cnt+=1
        allowed[mask]=cnt
        for x in U:
            require(2*cnt>=len(cols)*allowed[mask^(1<<x)])
    require(bind>0)
    return cases,allowed[(1<<n)-1],bind


if __name__=="__main__":
    print("intervals",intervals(),"cycles",forest(),"backward paths",backwards(),
          "closing and quotas",quotas())
