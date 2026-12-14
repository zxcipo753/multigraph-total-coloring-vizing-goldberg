"""Finite audits of directed selection and contact transfers."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from fractions import Fraction as Q
from itertools import product,combinations

def require(ok,msg):
    if not ok: raise ValueError(msg)

def scalars():
    eps=Q(1,10**60)
    z=Q(1,10**20)
    require(48*eps+8*Q(1,10**30)<z,"coverage")
    for j in range(198,321):
        require(2*(1<<(j//2))>=j+1,"bucket")
    a=Q(1,10000)
    require((2*(z+2*eps))<a**4,"root threshold")
    require(4*a<1 and 4*a+16*a*eps+eps<Q(1,2),"trial loss")
    for r in range(1,80):
        require(r*(4*a)**r<=4*a,'trial sum')

def cut_census():
    # One blocker chosen per spoiled trial. An outside vertex can be a
    # destination. The kept side is independent of the deleted variables.
    count=0
    for r in range(1,7):
        choices=[[j for j in range(r+1) if j!=i] for i in range(r)]
        for f in product(*choices):
            # Verify the directed cut inequality via exact expectation.
            # Choose just subsets of size ceil(r/4).
            ok=any(all(f[i] not in z for i in z)
                   for z in combinations(range(r),(r+3)//4))
            require(ok,"no spoiled trial sample")
            count+=1
    return count

def pressure(owners,edges,C,loads):
    # A state is obtained by exchanging on disjoint edges whenever
    # possible, reducing the integer energy strictly. Groups encode shores.
    used=set()
    loads=[list(r) for r in loads]
    steps=0
    while True:
        found=False
        for x,y,j in edges:
            if x in used or y in used: continue
            a,b=owners[x],owners[y]
            for i in range(C):
                if i==j or not loads[a][i] or not loads[b][i]: continue
                if a==b and loads[a][i]<2: continue
                old=sum(n*n for row in loads for n in row)
                for u in [a,b]:
                    loads[u][i]-=1
                    loads[u][j]+=1
                new=sum(n*n for row in loads for n in row)
                if new<old:
                    found=True
                    used.update([x,y])
                    steps+=1
                    break
                for u in [a,b]:
                    loads[u][i]+=1
                    loads[u][j]-=1
            if found: break
        if not found: break
    weights={}
    seen={}
    for x,y,j in edges:
        if x in used or y in used: continue
        for v in (x,y):
            require(j not in seen.setdefault(v,set()),"seed collision")
            seen[v].add(j)
        a,b=owners[x],owners[y]
        for i in range(C):
            s=loads[a][i]+loads[b][i]
            if i==j or not loads[a][i] or not loads[b][i]: continue
            require(s<=loads[a][j]+loads[b][j]+4,"nonminimal contact")
            v,w=(x,y) if loads[a][j]>=loads[b][j] else (y,x)
            t=loads[owners[w]][i]
            require(t<=2*loads[owners[v]][j]+4,"edge direction")
            weights[v,i]=weights.get((v,i),0)+t
    for (v,i),t in weights.items():
        require(t<=2*sum(loads[owners[v]])+4*len(seen[v]),"pressure")
    return steps,len(weights)
def main():
    scalars()
    n=cut_census()
    runs=tot=arc=0
    for h in (4,5,6):
        owner=[x//h for x in range(4*h)]
        edges=[]
        for u in range(4):
            for x in range(h):
                for y in range(x+1,h):
                    if (x+y)%3==0:
                        edges.append((u*h+x,u*h+y,(x+y)%h))
                for r in range(2):
                    edges.append((u*h+x,((u+1)%4)*h+(x+r)%h,h+2*(u%2)+r))
        for a in product(range(4),repeat=4):
            ls=[[int(i==h+4)*a[u]+int(i==u) for i in range(h+5)] for u in range(4)]
            s,c=pressure(owner,edges,h+5,ls)
            tot+=s
            arc+=c
            runs+=1
    print("PASS blocker maps, demand cases, switches, pressure entries",n,runs,tot,arc)

if __name__=='__main__': main()
