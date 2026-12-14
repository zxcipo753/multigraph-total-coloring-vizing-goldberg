"""Obstructions to naive transfers, path mixing, and independent activation checks."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import combinations,product
from fractions import Fraction as Q
from collections import Counter,defaultdict

def need(ok,m):
    if not ok:raise ValueError(m)

def pentagons(n):
    # n pentagons meeting only on the blank xy
    old={}
    add=lambda x,y,c:old.update({(min(x,y),max(x,y)):c})
    x=0
    y=1
    for j in range(n):
        u,v,t=2+3*j,3+3*j,4+3*j
        add(x,u,2+j);add(y,v,2+j);add(u,t,0);add(v,t,1)
    graph={e for e in old}|{(0,1)}
    g=[set() for _ in range(3*n+2)]
    pal=[set() for _ in g]
    for a,b in graph:
        g[a].add(b);g[b].add(a)
        if (a,b) in old:
            for z in (a,b):
                need(old[a,b] not in pal[z],"old collision")
                pal[z].add(old[a,b])
    need(all(len(g[a]&g[b])<=1 for a,b in combinations(range(len(g)),2)),'square')
    hits=0
    for j in range(n):
        u,v,t=2+3*j,3+3*j,4+3*j
        need(g[u]&g[v]=={t},'unique intersection')
        hits+=int(old[u,t]==0 and old[v,t]==1)
    need(hits==n,'carrier failure')
    return hits

def mix(n,cycle):
    edges=[(i,i+1) for i in range(n-1)]
    if cycle: edges.append((n-1,0))
    total=0
    for mask in range(1<<n):
        E={i for i in range(n) if (mask>>i)&1}
        ordinary=[(x,y) for x,y in edges if {x,y}.isdisjoint(E)]
        vals=[]
        for b in range(2):
            mate={v:w for j,(x,y) in enumerate(edges) if j%2==b
                     for v,w in [(x,y),(y,x)]}
            vals.append({x for x in range(n) if x not in E and mate.get(x) in E})
        changes=vals[0]^vals[1]
        need(len(changes)<=2*len(ordinary)+2,'uncut long runs')
        need(all(any(x in e for e in ordinary) or
                 (not cycle and x in (0,n-1)) for x in changes),'interior responsiveness')
        total+=1
    return total

def trial(n):
    edges=[(x,n+y) for x in range(n) for y in range(n)]
    total=0
    one=Counter()
    for mask in range(1<<len(edges)):
        selected=[e for j,e in enumerate(edges) if (mask>>j)&1]
        d=Counter(x for e in selected for x in e)
        out=[(x,y) for x,y in selected if d[x]==1 and d[y]==1]
        need(len({z for e in out for z in e})==2*len(out),'isolated edges')
        for e in out:one[e]+=1
        total+=1
    need(all(Q(one[e],total)==Q(1,1<<(2*n-1)) for e in edges),'isolation probability')
    return total
def main():
    print('PASS bad overlapping outputs',[pentagons(i) for i in (3,7,17,43)])
    print('PASS E-run switches',sum(mix(n,b) for n in range(2,13) for b in (0,1)
                                        if b==0 or n>=4 and n%2==0))
    print('PASS proposal layouts',[trial(n) for n in (2,3,4)])
if __name__=='__main__':main()
