"""Linked two-color operations, signed differences, and old-name averaging.
The simulated partial graphs may have arbitrary deficits.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from random import Random
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product

def check(ok,why):
    if not ok:raise ValueError(why)

def sample(seed,n,d):
    rng=Random(seed)
    labels=list(range(n));rng.shuffle(labels)
    groups=[set(labels[i::6]) for i in range(5)]
    W=set(labels[5::6])
    # Two pairs, then one ordinary group.
    E={}
    for c in range(d):
        match=[(n-1,c)]+[((c+i)%(n-1),(c-i)%(n-1)) for i in range(1,n//2)]
        for x,y in match:
            if {x,y}&W:
                keep=(c!=x%d if x in W else c!=y%d) or (x in W and y in W)
            else:
                keep=rng.randrange(10)<(1+7*((x+2*c)%5<=2)+c%3)
            if keep:
                e=tuple(sorted((x,y)))
                check(e not in E,'parallel')
                E[e]=c
    def arrays(data):
        near=[set() for _ in range(n)]
        for (x,y),c in data.items():
            for z in (x,y):
                check(c not in near[z],'improper switch')
                near[z].add(c)
        A=[[sum(c in near[z] for z in D) for c in range(d)] for D in groups]
        B=[[len(groups[i])-a-len(groups[i+1])+b for a,b in zip(A[i],A[i+1])] for i in (0,2)]
        return A,B,near
    peak=[0,0,0];count=[0,0,0]
    def linked(i,j,paired):
        subset=sorted(e for e in E if E[e] in (i,j))
        C={e:e for e in subset}
        def find(x):
            while C[x]!=x:C[x]=C[C[x]];x=C[x]
            return x
        def join(e,f):
            C[find(e)]=find(f)
        adj=defaultdict(list)
        for e in subset:
            for v in e:adj[v].append(e)
        for L in adj.values():
            if len(L)==2:join(*L)
        ends={v:L[0] for v,L in adj.items() if len(L)==1}
        pools=[]
        for D in groups:
            P=[[ends[v] for v in sorted(D&set(ends)) if E[ends[v]]==c] for c in (i,j)]
            for x in P:rng.shuffle(x)
            pools.append(P)
            while P[0] and P[1]:join(P[0].pop(),P[1].pop())
        if paired:
            for g in (0,2):
                for p in (0,1):
                    L,M=pools[g][p],pools[g+1][p]
                    while L and M:join(L.pop(),M.pop())
        chain=defaultdict(list)
        for e in subset:chain[find(e)].append(e)
        free=[list(map(find,P[0]+P[1])) for P in pools]
        wsites=defaultdict(set)
        for z in W&set(ends):wsites[find(ends[z])].add(z)
        exposed=Counter(e for P in free for e in P)
        for a,L in wsites.items():exposed[a]+=len(L)
        check(max(exposed.values(),default=0)<=2,'unlinked ends')
        peak[0]=max([peak[0]]+list(map(len,chain.values())))
        return chain,free,wsites
    def toggle(i,j,chosen,chains,paired):
        old=arrays(E)
        for key in chosen:
            for e in chains[key]:E[e]=i+j-E[e]
        new=arrays(E)
        for t in range(2 if paired else 1):
            for a,b in zip(old[t],new[t]):
                check(min(a[i],a[j])<=b[i]<=max(a[i],a[j]) and a[i]+a[j]==b[i]+b[j],'interval')
                check(all(l in (i,j) or a[l]==b[l] for l in range(d)),'other color')
        return new
    for phase in (0,1):
        while True:
            A=arrays(E)[phase]
            targets=[g for g,a in enumerate(A) if max(a)-min(a)>2]
            if not targets:break
            g=targets[0];a=A[g];i=a.index(max(a));j=a.index(min(a))
            chains,free,w=linked(i,j,phase)
            roots=free[g] if not phase else free[2*g]+free[2*g+1]
            check(len(roots)==a[i]-a[j],'uncanceled difference')
            before=sum(v*v for L in A for v in L)
            new=toggle(i,j,[roots[0]],chains,phase)
            after=sum(v*v for L in new[phase] for v in L)
            check(before>after,'termination')
            count[phase]+=1
    check(all(max(a)-min(a)<=2 for A in arrays(E)[:2] for a in A),'two ranges')
    weights={v:F(rng.randrange(1,100),100) for v in W}
    p=1<<(d.bit_length()-1)
    av=[F(c*c+1) for c in range(d)]
    original=sum(av)
    for base in (0,d-p):
        for t in range(p.bit_length()-1):
            for i in range(base,base+p):
                if (i-base)>>t&1:continue
                j=i+(1<<t)
                av[i]=av[j]=(av[i]+av[j])/2
                chains,free,ends=linked(i,j,True)
                near=arrays(E)[2]
                def total(c):
                    return sum(weights[v] for v in W if c not in near[v])
                change=Counter()
                for a,L in ends.items():
                    for v in L:
                        change[a]+=weights[v]*(1 if i in near[v] else -1)
                check(total(i)+sum(change.values())/2==F(total(i)+total(j),2),'average')
                check(all(abs(x)<=2 for x in change.values()),'coin bound')
                chosen=[e for e in sorted(chains) if rng.randrange(2)]
                new=toggle(i,j,chosen,chains,True)
                check(total(i)+sum(change[e] for e in chosen)==sum(weights[v] for v in W if i not in new[2][v]),'weighted')
                peak[1]=max(peak[1],len(chains));peak[2]=max(peak[2],len(ends))
                count[2]+=1
                check(all(max(a)-min(a)<=2 for A in new[:2] for a in A),'invariance')
    check(max(av)<=original/p and sum(av)==original,'block means')
    return count,peak

def membership():
    # Raising the asymptotic tests to integral powers avoids numerical underflow.
    first_cut=first_weight=None
    for t in range(1,201):
        d=2**(100*t)
        T=2**t
        # Bounds for unweighted split sets, using bit length for log.
        B=(100*t+1)**5
        if first_cut is None and (1+T*(T+1))*B<=2**(5*t):first_cut=t
        if first_weight is None and 2**(99*t)*B<d:first_weight=t
        if first_cut is not None:check((1+T*(T+1))*B<=2**(5*t),'membership')
        if first_weight is not None:
            check(2**(99*t)*B<d,'weighted additive')
            check((100*t+101)**5<2*B,'monotone ratio')
        check((2**(92*t))*(2**(5*t))<d,'double charge')
    check(first_cut is not None and first_weight is not None and first_cut<first_weight,'separate thresholds')
    return (first_cut,first_weight)

if __name__=='__main__':
    for n,d in [(32,7),(46,13),(82,19),(128,33)]:
        runs=[sample(401+s,n,d) for s in range(4)]
        print('sites, names',n,d,'phase switches',[sum(a[i] for a,b in runs) for i in range(3)],
              'peak chain, coins, active coins',[max(b[i] for a,b in runs) for i in range(3)])
    print('integer power checks',membership())
