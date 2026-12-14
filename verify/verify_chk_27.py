"""The half-overlap criterion (M1)-(M4), with actual row deletions.
No bipartite completion is inferred from these tests.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from random import Random
from collections import Counter,defaultdict

def need(c,m):
    if not c:raise ArithmeticError(m)

def half():
    configs=list(product(range(-2,3),repeat=4))
    bins=defaultdict(list)
    for f in configs:
        a=sum(max(t,0) for t in f)
        b=a-sum(f)
        if min(a,b):bins[2*(a-b)].append((f,a,b))
    tally=Counter()
    for h in configs:
        for f,a,b in bins[sum(h)]:
            x=[u-v for u,v in zip(h,f)]
            overlap=sum(min(abs(u),abs(v)) for u,v in zip(h,f) if u*v>0)
            r=sum(map(abs,h))
            z1=a-sum(max(u,0) for u in x)
            z2=b-sum(max(-u,0) for u in x)
            need(z1==z2 and 2*z1==2*overlap-r,'exact criterion')
            need(sum(map(abs,x))==r+a+b-2*overlap,'absolute')
            need((2*overlap>=r)==(z1>=0 and z2>=0),'feasible')
            tally[(z1>0)-(z1<0)]+=1
    need(len(tally)==3,'all cases')
    return dict(tally)

def ranges():
    n=c=0
    for d in (4,5,6,7,8):
        for v in product((-1,0,1),repeat=d):
            if abs(sum(v))>1:continue
            n+=1
            for i,l in product(range(d),(-2,-1,1,2)):
                h=list(v);h[i]+=l
                e=sum(abs(x-y) for x,y in zip(h,v))
                for sign in (-1,1):
                    z=[max(sign*t,0) for t in h]
                    need(sum(max(0,t-1) for t in z)<=e,'large entries')
                    need(sum(t for t in z if t>1)<=2*e,'skips')
                    need(2*sum(z)<=d+abs(sum(v))+2*e,'total')
                    c+=1
    return n,c

def match(requests,pal,rng):
    n=len(pal)
    need(len(requests)==n,'square')
    options=[[j for j,S in enumerate(pal) if i in S] for i in requests]
    need(2*min(map(len,options))>=n,'column support')
    freq=Counter(requests)
    need(2*min(sum(freq[i] for i in S) for S in pal)>=n,'row support')
    for row in options:rng.shuffle(row)
    target={}
    def augment(i,seen):
        for j in options[i]:
            if j in seen:continue
            seen.add(j)
            if j not in target or augment(target[j],seen):
                target[j]=i;return True
        return False
    for i in range(n):need(augment(i,set()),'matching')
    return [requests[target[i]] for i in range(n)]

def concrete(d,multiple,extra,skips,seed):
    rng=Random(seed)
    q=d+2;m=d*multiple
    n=[m+extra,m]
    V=set(range(q))
    # Internal graph is the circulant of degree d-1, plus (when present)
    # an additional row joined to all but two columns.
    edge={(a,(a+i)%m) for a in range(m) for i in range(d-1)}
    if extra:
        need(m==d,'extra size')
        edge.update((m,j) for j in range(m-2))
    deg=[Counter(e[k] for e in edge) for k in range(2)]
    ext=[[set() for j in range(n[t])] for t in range(2)]
    if extra:
        A=[j for j in range(0,d,2) for _ in range(2)]
        B=[]
        ext[0][-1]={0,1};ext[1][-1]={0};ext[1][-2]={1}
    else:
        A=[j for j in range(d) for _ in range(multiple)]
        B=[j for j in range(d) for _ in range(multiple+(-1)**j)]
    for t,L in enumerate((A,B)):
        rng.shuffle(L)
        for j,c in enumerate(L):ext[t][j].add(c)
    for k in range(2):
        for v in range(n[k]):need(deg[k][v]+len(ext[k][v])==d,'regularized')
    available=[[V-S for S in side] for side in ext]
    def discrepancy():
        return [sum(i in S for S in available[0])-sum(i in S for S in available[1]) for i in V]
    h=discrepancy()
    need(sum(h)==2*extra and max(map(abs,h))==1,'initial demands')
    goal=[{i for i,a in enumerate(h) if a*s>0} for s in (1,-1)]
    own=[set(g) for g in goal]
    for i in sorted(V-own[0]-own[1]):own[i%2].add(i)
    used=[Counter(),Counter()]
    unused=[set(range(n[k])) for k in range(2)]
    for k in range(2):
        for i in sorted(goal[k])[skips:]:
            j=next(u for u in sorted(unused[k]) if i in available[k][u])
            unused[k].remove(j);used[k][i]+=1;available[k][j].remove(i)
        for j in sorted(unused[k]):
            # Skip some demanded colors to exercise both types of residual discrepancy.
            allowed=(available[k][j]&own[k])-set(sorted(goal[k])[:skips])
            need(allowed,'filler')
            i=min(allowed,key=lambda c:(used[k][c],-c))
            used[k][i]+=1;available[k][j].remove(i)
            need(used[k][i]<=1+(20*n[k]+d-1)//d,'filler capacity')
    M=sum(1 for i in goal[0] if used[0][i])+sum(1 for i in goal[1] if used[1][i])
    need(2*M>=sum(map(abs,h)),'half condition')
    z=M-sum(map(abs,h))//2
    req=discrepancy()
    common=rng.sample(sorted(V),z)
    for k,s in enumerate((1,-1)):
        requests=common+[i for i,c in enumerate(req) for _ in range(s*c)]
        deletions=match(requests,available[k],rng)
        for j,i in enumerate(deletions):
            available[k][j].remove(i)
            need(len(available[k][j])==deg[k][j],'row degree')
    need(not any(discrepancy()),'balanced final columns')
    return n[0],n[1],M,z,max(map(abs,req)),len(edge)

if __name__=='__main__':
    print('overlap criteria',half(),'range perturbations',ranges())
    for k,m in ((1,0),(1,1),(2,0),(4,0)):
        print('shore sizes, overlap, common, residual maximum, internal edges',
              [concrete(64,k,m,s,671+s) for s in (0,2,8,15)])
