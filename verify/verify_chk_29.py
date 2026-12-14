"""Exact second-moment checks for empirical matching thinning and layer discounts.
The prime examples check the odd-cut requirement directly via Hamilton cycles.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product,combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import gcd

def need(b,n):
    if not b:raise ArithmeticError(n)
def e(x,y):
    need(x!=y,'loop')
    return min(x,y),max(x,y)
def pair(n,g,miss):
    return {e((miss+g*t)%n,(miss+g*t+g)%n) for t in range(1,n,2)}

def children(A,B,cut):
    common=A&B
    D=(A^B)-cut
    groups=[]
    while D:
        f=D.pop()
        X={f}
        while True:
            used={u for a in X for u in a}
            ext={a for a in D if used.intersection(a)}
            if not ext:break
            X|=ext;D-=ext
        groups.append((X&A,X&B))
    for picks in product(*groups):
        out=common.union(*picks)
        need(len(out)*2==len({u for a in out for u in a}),'child matching')
        yield out

def bilinear(n,reps):
    V=range(n)
    L=[{e(x,(x+g)%n) for x in V} for g in (1,2)]
    E=L[0]|L[1]
    need(not L[0]&L[1],'layers')
    layer={f:i for i,G in enumerate(L) for f in G}
    N={x:{a+b-x for a,b in E if x in (a,b)} for x in V}
    triples=[(x,y,z,e(x,z),e(y,z)) for x,y in combinations(V,2) for z in N[x]&N[y]]
    trials=outcomes=products=same=zero=0
    for k in range(reps):
        W=[];mass=Counter()
        for i in range(2):
            g=i+1
            A=pair(n,g,(k+3*i)%n);B=pair(n,g,(2*k+i)%n)
            S=sorted(A^B)
            cut={a for p,a in enumerate(S) if (p+3*i+k)%5==0}
            if k%4==0:cut=set()
            for a in A|B:mass[a]=(a in A)+(a in B)-(a in cut)
            W.append(list(children(A,B,cut)))
        # Work in integer units: mass/2 is the conditional expectation of a hit.
        hit=Counter();common=Counter();res=Counter()
        den=len(W[0])*len(W[1])
        for A,B in product(*W):
            Y=A|B;hit.update(Y)
            for x,y,z,f,h in triples:
                common[f,h]+=(f in Y and h in Y)
                res[x,y]+=(f not in Y and h not in Y)
        need(all(2*hit[f]==mass[f]*den for f in E),'edge statistics')
        predicted=Counter()
        for x,y,z,f,h in triples:
            dif=layer[f]!=layer[h]
            t=mass[f]*mass[h] if dif else 0
            need(4*common[f,h]==den*t,'product across layers')
            predicted[x,y]+=4-2*(mass[f]+mass[h])+t
            products+=int(dif and t>0)
            same+=int(not dif and mass[f]*mass[h]>0)
            zero+=int(not t)
        for k,v in predicted.items():need(v*den==4*res[k],'residual codegree')
        trials+=1;outcomes+=den
    need(products and same and zero,'coverage')
    return trials,outcomes,products,same,zero

def prime_round(n,k):
    s=1<<((k.bit_length()-1)//8)
    l=2*(k//(2*s))
    M=k
    need(n%2==1 and k<n and k==l*s and 100*s*s<M,'parameters')
    need(all(gcd(n,h)==1 for h in range(1,l*s//2+1)),'Hamilton steps')
    # Every nonempty proper subset has at least two crossing edges in
    # each of l/2 edge-disjoint Hamilton cycles. This checks all those
    # cuts analytically. For the full set we test the modified weights.
    used=set();minimum=l;mass=[]
    for j in range(s):
        total=0;dd=[0]*n;full=[0]*n
        for g in range(j*l//2+1,(j+1)*l//2+1):
            walk=[(x*g)%n for x in range(n)]
            need(len(set(walk))==n,'spanning cycle')
            for a,b in zip(walk,walk[1:]+walk[:1]):
                f=e(a,b)
                need(f not in used,'simple layers')
                used.add(f)
                wa=M-100*s*s*(a%s==b%s==j)
                total+=wa;full[a]+=wa;full[b]+=wa
                dd[a]+=int(b%s==j);dd[b]+=int(a%s==j)
        need(min(dd)*2*s>=l and max(dd)*s<=2*l,'designation counts')
        for v,w in enumerate(full):
            need(0<=l*M-w<=200*s*l and (v%s==j or w==l*M),'saturated miss bound')
        need(2*total<=l*M*(n-1),'whole odd set')
        mass.append(F(n*l*M-2*total,2*l*M))
        minimum=min(minimum,min(dd))
    need(len(used)==n*k//2,'underlying graph')
    return n,k,l,minimum,[str(c) for c in mass]

def deficits():
    num=pay=0
    # For three layers of capacity four and two deferred capacity slots,
    # verify the request inequality even when multiple unsaturated layers miss.
    l=4;s=3;surplus=2;k=l*s+surplus
    for a in product(range(l+1),repeat=s):
        for deferred in range(surplus+1):
            for cut in range(s*l-sum(a)+1):
                deg=sum(a)+deferred+cut
                for hit in product(range(2),repeat=s):
                    if any(x>y for x,y in zip(hit,a)):continue
                    miss=sum(1-z for z,y in zip(hit,a) if y==l)
                    r=max(0,deg-sum(hit)-(k-s))
                    need(r<=miss+cut,'charge')
                    for designate in range(s):
                        auth=a[designate]==l and not hit[designate]
                        ordinary=int(auth and r)
                        need(r-ordinary<=cut+miss-int(auth),'exception charge')
                        pay+=int(ordinary)
                    num+=1
    return num,pay

if __name__=='__main__':
    print('thinnings, outcomes, distinct hits, same excluded, zero terms',
          [bilinear(n,2*n+1) for n in (5,7,9,11)])
    print('overfull layer discount',[prime_round(n,k) for n,k in ((521,512),(613,600),(1031,1024))])
    print('deficit configurations, ordinary payments',deficits())
