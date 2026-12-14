"""Prime cuts, endpoint-aware paths, and a two-round transfer model."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as Q

def require(ok,m):
    if not ok:raise ValueError(m)
def edge(x,y):
    require(x!=y,'loop')
    return (min(x,y),max(x,y))
def paths(p):
    g=defaultdict(set)
    old={}
    holes=set()
    D=set()
    def put(x,y,col):
        g[x].add(y);g[y].add(x)
        e=edge(x,y)
        if col is None:
            holes.add(e)
            D.update(e)
        else:
            old[e]=col
    for j in range(1,(p+1)//2):
        todo=set(range(p*p))
        x=-j*pow(2,-1,p)%p
        y=-x*x*pow(2,-1,p)%p
        r=p*x+y
        while todo:
            root=r if r in todo else min(todo)
            v=root
            k=0
            while v in todo:
                todo.remove(v)
                x,y=divmod(v,p)
                z=(x+j)%p
                w=z*p+(x*z-y)%p
                put(v,w,None if v==r else 2*j-2+(k%2))
                v=w;k+=1
    d=p-1
    adj=defaultdict(dict)
    for (x,y),c in old.items():
        require(c not in adj[x] and c not in adj[y],'not proper')
        adj[x][c]=y
        adj[y][c]=x
    found=Counter()
    charge=Counter()
    for x in g:
        for i,u in adj[x].items():
            if u in D:continue
            for j,v in adj[u].items():
                if j==i or v in D:continue
                z=adj[v][i]
                if x in D and z in D:continue
                require(x not in g[z] and len({x,u,v,z})==4,'chord or repeat')
                P={x:i,z:i,(v if z in D else u):j}
                Z=(u if z in D else v)
                found[int(x in D),int(z in D)]+=1
                require(Z not in P and Z not in D,'occupied')
                require((x in D and u in P) or (z in D and v in P) or
                        all(y not in D for y in P),'special endpoint failure')
                for a in P:
                    require(all(P[a]!=P[b] or b not in g[a] for b in P if b!=a),'pin pair')
                    charge[a]+=1
                charge[Z]-=1
    return p,sorted(found.values()),min(charge[x] for x in g if x not in D)

def move(col,blank,task):
    for e,c in col.items():
        require(e not in blank,"already colored")
    new=col.copy()
    newblank=blank.copy()
    for x,y,i,a,b in task:
        def mate(x,i):
            return next((u+v-x for (u,v),c in col.items() if x in (u,v) and c==i),None)
        u=mate(x,i);v=mate(y,i)
        require(u is not None and v is not None and u!=v,'carrier')
        require(mate(x,a) is None and mate(y,b) is None,'missing')
        newblank.remove(edge(x,y))
        new[edge(x,y)]=i
        for r,s,h in [(x,u,a),(y,v,b)]:
            new[edge(r,s)]=h
            t=mate(s,h)
            if t is not None:
                del new[edge(s,t)]
                newblank.add(edge(s,t))
    star=defaultdict(set)
    for e,c in new.items():
        for x in e:
            require(c not in star[x],'broken at a row')
            star[x].add(c)
    require(set(new)|newblank==set(col)|blank,'domain')
    return new,newblank

def demo():
    # xy=01 with shared further vertex 4; the second transfer must separate it.
    old={(0,2):2,(1,3):2,(2,4):0,(3,4):1}
    for a,b,c in [(2,5,3),(4,6,3),(3,7,4),(4,8,4),(5,9,2),(6,10,0),(7,11,2),(8,12,1)]:
        old[a,b]=c
    a,b=move(old,{(0,1)},[(0,1,2,0,1)])
    require(b=={(2,4),(3,4)},'first collision')
    a,b=move(a,b,[(2,4,3,2,0),(3,4,4,2,1)])
    require(len(b)==4 and len(set(x for e in b for x in e))==8,'uncleared')
    return sorted(b)
def main():
    print('PASS endpoint exchange on primes', [paths(i) for i in (11,13,17,19,23)])
    print('PASS two transfers',demo())
if __name__=='__main__':main()
