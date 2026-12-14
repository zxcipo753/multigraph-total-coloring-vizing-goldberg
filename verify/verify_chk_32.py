"""Power-of-two lifts, the isolated completion for missing colors, and local cut tests."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product,combinations
from collections import Counter,defaultdict

def need(ok,why):
    if not ok:raise ArithmeticError(why)
def edge(x,y):
    need(x!=y,'loop')
    return (min(x,y),max(x,y))
def shifts():
    total=0
    for k in (1,2,4,7,9,16,31,63,127,255):
        m=4*(1<<(k-1))+1
        diff=Counter(((1<<i)-(1<<j))%m for i,j in product(range(k),repeat=2) if i!=j)
        need(len(diff)==k*(k-1) and 0 not in diff,'unique differences')
        total+=len(diff)
    return total

def gadgets(d):
    n=d+3
    # Proper partial seed consisting of a subset of d matchings.
    E={edge(x,n+(x+c)%n):c for x in range(n) for c in range(d) if (x+c*2)%3!=0}
    for x in range(n):
        f=edge(x,n+(x+1)%n)
        if f in E and x%2==0:E[f]=None
    H={}
    for offset in (0,2*n):
        for (x,y),c in E.items():H[x+offset,y+offset]=c
    move=set();graph=defaultdict(set)
    def add(x,y,c):
        f=edge(x,y);need(f not in H,'parallel')
        H[f]=c;graph[x].add(y);graph[y].add(x)
    cur=4*n
    m=4*(1<<(d-1))+1
    roots={}
    for v in range(2*n):
        available=set(range(d))-{c for f,c in E.items() if v in f}
        missing=sum(1 for f,c in E.items() if v in f and c is None)
        labels=sorted(available)
        for hole in labels[missing:]:
            roots[cur]=v
            for i,c in product(range(m),range(d)):
                a=cur+i;b=cur+m+(i+(1<<c))%m
                if (i,c)==(0,hole):
                    add(v,a,c);add(v+2*n,b,c)
                else:add(a,b,c)
            cur+=2*m
    degree=Counter();seen=defaultdict(set)
    for f,c in H.items():
        for x in f:
            degree[x]+=1
            if c is not None:need(c not in seen[x],'old name collision');seen[x].add(c)
    need(len(degree)==cur and min(degree.values())==max(degree.values())==d,'regular')
    pairs=Counter()
    for row in graph.values():pairs.update(combinations(sorted(row),2))
    need(max(pairs.values(),default=0)==1,'codegree one in added edges')
    # Only the two copies of an attachment can be joined by a projected edge.
    def project(x):
        if x<4*n:return x%(2*n)
        return roots[4*n+((x-4*n)//(2*m))*(2*m)]
    need(all(project(u)==project(v) for u,L in graph.items() for v in L),'ambient distance')
    return cur,len(roots),len(H),len(pairs)

def cuts():
    # Check (D6) for the specified W sets and incident edges in a small circulant
    # family, taking the best gap for W subject to the cap 1/2.
    tally=0
    for n,d in ((8,4),(9,6),(10,6),(11,8)):
        V=range(n)
        graph={edge(i,(i+t)%n) for i in V for t in range(1,d//2+1)}
        sets=[{v for v in V if z>>v&1} for z in range(1,1<<n)]
        ordered={tuple(sorted(Z)):2*sum(u in Z and v in Z for u,v in graph) for Z in sets}
        for k in (1,2,3,4):
            for w in combinations(V,k):
                W=set(w)
                S={f for f in graph if W&set(f)}
                cap=max([sum(x in f for f in S) for x in V if x not in W])
                if 4*cap>d:continue
                # For |W|<=4 the internal density is at most d/2 here,
                # but retain the rational maximum to check the full comparison.
                top,bot=d,2
                for j in range(1,k+1):
                    for Y in combinations(w,j):
                        z=ordered[Y]
                        if z*bot>top*j:top,bot=z,j
                for Z in sets:
                    I=2*sum(u in Z and v in Z for u,v in S)
                    need(I*bot<=top*len(Z),'exterior bound')
                    tally+=1
    return tally

if __name__=='__main__':
    print('ordered differences',shifts())
    print('gadget sites, copies, edges and pair tests',[gadgets(d) for d in range(2,8)])
    print('cut checks',cuts())
