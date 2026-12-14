"""Exact tests of the fractional step and of (H2). All probabilities are rational.
Uses small concrete tripartite instances, without an existence claim from testing.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from random import Random

def need(cond,label):
    if not cond:raise ValueError(label)

def check_round():
    # lambda=-den*log(z). Activation complement z^a at weight a/den.
    # This parametrizes the exact law and update with rational quantities.
    ts=list(product(range(2),repeat=3))
    def sites(t):
        return tuple((k,t[(k+1)%3],t[(k+2)%3]) for k in range(3))
    occ=[set(sites(t)) for t in ts]
    X=sorted(set.union(*occ))
    meet=[[j for j,B in enumerate(occ) if A&B] for A in occ]
    need(max(len(occ[i]&occ[j]) for i,j in combinations(range(8),2))==1,'pair codegree')
    z=F(97,100);den=4
    for weight in ([2]*8,[3,1,1,3,1,3,3,1],[1,2,3,2,2,3,1,4]):
        s={x:sum(a for a,A in zip(weight,occ) if x in A) for x in X}
        step=[F(a,den)*z**(den-sum(weight[j] for j in meet[i])) for i,a in enumerate(weight)]
        live=Counter();mass=Counter();coll=Counter();total=0
        for mask in range(256):
            prob=F(1)
            used=set()
            for i,a in enumerate(weight):
                if mask>>i&1:prob*=1-z**a;used.update(occ[i])
                else:prob*=z**a
            total+=prob
            packed=set()
            for j,A in enumerate(occ):
                if mask>>j&1 and all(i==j or not (mask>>i&1) for i in meet[j]):
                    need(not packed&A,'packing overlaps')
                    packed.update(A)
                if not used&A:
                    for x in A:mass[x]+=prob*step[j]
            for x in X:
                if x not in used:live[x]+=prob
                elif x not in packed:coll[x]+=prob
        need(total==1,'probabilities')
        for x in X:
            need(live[x]==z**s[x],'live law')
            need(mass[x]/live[x]==F(s[x],den)*z**(den-s[x]),'H2')
            # lambda >= den*(1-z); example stronger bound.
            need(coll[x] <= 12 * den**2*(1-z)**2,'lost probability')
    return 3*256,3*len(X)

def cycles(table,n):
    # Vertex labels 0,...,n-1 are X, n,... are Y. Colors are separate nodes.
    W=Counter()
    for (x,c),t in table.items():
        if not t:continue
        a,b=(0,x),(1,c)
        if (x>=n)^(t<0):a,b=b,a
        W[a,b]+=abs(t)
    while W:
        nxt={a:b for a,b in W}
        p=[next(iter(nxt))]
        while nxt[p[-1]] not in p:p.append(nxt[p[-1]])
        loop=p[p.index(nxt[p[-1]]):]
        if not loop[0][0]:loop=loop[1:]+loop[:1]
        need(all(a==(1-t%2) for t,(a,b) in enumerate(loop)),'row/color alternation')
        edges=list(zip(loop,loop[1:]+loop[:1]))
        w=min(W[e] for e in edges)
        for e in edges:
            W[e]-=w
            if not W[e]:del W[e]
        yield [u[1] for u in loop[::2]],[u[1] for u in loop[1::2]],w

def instance(n,q,short,erase,seed):
    rng=Random(seed)
    edges={(a,n+b):(b-a)%n for a,b in product(range(n),range(n-short)) if (b-a)%n<q}
    for k in rng.sample(sorted(edges),erase):del edges[k]
    colors=set(range(q))
    vertices=list(range(2*n-short))
    palettes={v:{c for e,c in edges.items() if v in e} for v in vertices}
    N={v:{a+b-v for a,b in edges if v==a or v==b} for v in vertices}
    weights={}
    error=Counter({(v,c):1 for v in vertices for c in palettes[v]})
    variable=0
    for a,b in edges:
        ok=palettes[a]&palettes[b]
        for c in ok:
            weights[a,b,c]=F(1,len(ok))
            error[a,c]-=F(1,len(ok));error[b,c]-=F(1,len(ok))
    need(max(map(abs,error.values()))>0,'nontrivial imbalance')
    for v in vertices:need(sum(error[v,c] for c in colors)==0,'zero sum')
    for c in colors:need(sum(error[v,c]*(1 if v<n else -1) for v in vertices)==0,'balanced')
    delta=Counter()
    # Exact distribution of paths for every request, pre-aggregated by signed edge.
    def paths(a,b,i,c,loss):
        allowed={x for x in vertices if {i,c}<=palettes[x]}
        size=3 if (a<n)!=(b<n) else 4
        agg=Counter()
        def walk(prefix):
            x=prefix[-1]
            if len(prefix)==size:
                if b not in N[x]:return 0
                total=1
                for t,(u,v) in enumerate(zip(prefix,prefix[1:]+[b])):
                    r,s=sorted((u,v))
                    agg[r,s]+=1 if (t%2==0)==loss else -1
                return total
            return sum(walk(prefix+[y]) for y in N[x]&allowed if y!=b and y not in prefix)
        count=walk([a])
        need(count>0,('path unavailable',a,b,i,c))
        return [(r,s,F(z,count)) for (r,s),z in agg.items() if z]
    # Build the face measures by integrating over all choices of free diagonal rows.
    faces=Counter()
    hist=Counter()
    for cols,rows,mass in cycles(error,n):
        L=len(cols);hist[L]+=1
        transitions={(cols[i-1],cols[i]):rows[i-1] for i in range(L)}
        def reduce_list(C,W,M,side):
            if len(C)<=3:
                faces[tuple(C),tuple(W[C[i-1],C[i]] for i in range(len(C)))]+=M
                return
            if side:C=C[-1:]+C[:-1]
            a,b,c=C[-1],C[0],C[1]
            opts=[u for u in range(n) if {a,c}<=palettes[u] and u not in W.values()]
            need(opts,'diagonal row')
            for u in opts:
                w=M/len(opts)
                faces[(a,b,c),(u,W[a,b],W[b,c])]+=w
                NW=W.copy();del NW[a,b];del NW[b,c];NW[a,c]=u
                reduce_list(C[1:],NW,w,not side)
        reduce_list(cols,transitions,mass,False)
    requests=Counter()
    for (C,R),m in faces.items():
        opts=set.intersection(*(palettes[r] for r in R))-set(C)
        need(opts and len(R)==len(set(R)),'face availability')
        # In the signed table the transition i->row->next loses i at X, gains i at Y.
        for c in opts:
            for j,i in enumerate(C):
                a,b=R[(j+1)%len(R)],R[j]
                requests[a,b,i,c,a<n]+=m/len(opts)
    for (a,b,i,c,u),charge in requests.items():
        for x,y,t in paths(a,b,i,c,u):
            diff=t*charge
            delta[x,y,i]-=diff
            delta[x,y,c]+=diff
            variable+=1
    need(set(delta)<=set(weights),'unsupported triangles')
    w={key:v+delta[key] for key,v in weights.items()}
    need(min(w.values())>0,('nonpositive',n,q,short,erase,seed,min(w.values())))
    out=Counter()
    for (x,y,c),r in w.items():
        out[0,x,y]+=r;out[1,x,c]+=r;out[1,y,c]+=r
    need(set(out.values())=={1},'fractional cover')
    return len(out),len(requests),hist,variable

if __name__=='__main__':
    print('round outcomes, tested sites',check_round())
    total=changed=0;hist=Counter()
    for c in [(8,7,0,1,4),(9,8,1,1,17),(10,8,0,3,29),(11,10,1,4,52)]:
        a,z,h,k=instance(*c);total+=a;hist.update(h);changed+=k
        print(c,'tested pairs',a,'requests',z,'cycle orders',dict(h))
    print('fractional checks',total,dict(hist),changed)
