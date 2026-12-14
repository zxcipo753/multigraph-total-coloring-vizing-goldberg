"""Finite tests for the initial-piece construction and the two-release argument.

The final internal graphs in fixtures are built from the resulting palettes.
They test the parity and shore identities and actual total colorings, rather
than a universal palette-completion claim for externally prescribed graphs.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from graph_checks import check,require,expect_bad
from verify_groups import match

rng=Random(3619822)


def growth(N,D):
    # Exact sets and walk multiplicities, including different successful lengths.
    # Connected support certifies the deliberately weak gamma=1/D^2.
    n=len(N)
    C=max(2,(n+D-1)//D)
    c=F(min(D,min(map(len,N))),2*D)
    require(0<c<1)
    lam=F(1,D*D)
    rho=c*lam/(100*C**3)
    bound=int(12*C/c)+7
    stats=Counter()
    for x in range(n):
        reached=set(N[x])
        paths=[{y:1 for y in N[x]}]
        P=[reached]
        while len(reached)<n:
            new={v for v in range(n) if len(reached&N[v])>=rho*D}-reached
            require(new)
            if n-len(reached)>=c*D/4:
                require(len(new)>=lam*D/(2*C))
            if len(P)>=3 and len(P[-1])<c*D/4 and len(P[-2])<c*D/4:
                require(len(new)>=c*D/4)
                stats['large_next']+=1
            reached=reached|new
            P.append(new)
            require(len(P)<=bound+1)
            paths.append({y:sum(paths[-1].get(z,0) for z in N[y]) for y in range(n)})
            for y in new:
                require(any(counter.get(y,0)>=(rho*D/(bound+1))**j
                            for j,counter in enumerate(paths)))
        paths.append({y:sum(paths[-1].get(z,0) for z in N[y]) for y in range(n)})
        for y in range(n):
            if y!=x:
                require(any(counter.get(y,0)>=(rho*D/(bound+1))**j
                            for j,counter in enumerate(paths) if j))
                stats['ends']+=1
        stats['starts']+=1
    return stats


def growth_examples():
    stats=Counter()
    for bits in range(1<<9):
        N=[set() for _ in range(6)]
        for i in range(9):
            if bits>>i&1:
                x,y=i//3,i%3+3
                N[x].add(y)
                N[y].add(x)
        R={0}
        for _ in range(6):
            R.update(set().union(*(N[x] for x in R)))
        if len(R)==6:
            stats+=growth(N,3)
            stats['supports']+=1
    for m,k in [(5,3),(9,4),(12,5)]:
        N=[set() for _ in range(2*m*k)]
        for j in range(k):
            for a,b in product(range(m),repeat=2):
                x=j*2*m+a
                y=j*2*m+m+b
                N[x].add(y)
                N[y].add(x)
            if j:
                x=j*2*m
                N[x].add(x-1)
                N[x-1].add(x)
        # The first missing pair produces two consecutive small layers
        # just before the bridge reaches the second complete block.
        N[0].remove(2*m-1)
        N[2*m-1].remove(0)
        stats+=growth(N,m+1)
        stats['supports']+=1
    return stats


def audit_release_counts():
    # Enumerate signed data before the two releases. A protected base sign
    # cannot be changed by a release at either shore.
    stats=Counter()
    q=6
    for h in product(range(-2,3),repeat=q):
        zeros=[i for i,v in enumerate(h) if not v]
        for a,b in combinations(zeros,2):
            for direction in (-1,1):
                j=list(h)
                j[a]=j[b]=direction
                for sign in (-1,1):
                    demand=[max(0,z*sign) for z in j]
                    initial=[max(0,z*sign) for z in h]
                    actual=initial[:]
                    actual[b]+=int(sign==direction)
                    require(all(x<=y for x,y in zip(actual,demand)))
                    require(sum(demand)-sum(initial)==2*int(sign==direction))
                    require(2*sum(actual)>=sum(demand))
                stats['signed']+=1
        for a,b in combinations([i for i,v in enumerate(h) if v%2==0],2):
            odd=sum(v%2 for v in h)
            changed=list(h)
            changed[a]+=1
            changed[b]+=1
            require(sum(v%2 for v in changed)==odd+2<=2*(odd+1))
            stats['parity']+=1
    # The sign argument fails if a protected name may be selected.
    def violates():
        h=[-1,0]
        after=[h[0]+1,h[1]+1]
        require(sum(map(abs,after))==sum(map(abs,h))+2)
    expect_bad(violates)
    return stats


def complete(d,n,t,paired):
    q=d+2
    U=set(range(q))
    require(n%2==t%2==0 and d//2<n and 4*t<=n<=d-t)
    # Voters see an entire shore, so their names are genuinely unusable there.
    # 'A' denotes just one ordinary piece in the one-shore fixture.
    shorecount=2 if paired else 1
    D=[list(range(n*j,n*(j+1))) for j in range(shorecount)]
    H=[list(range(n*shorecount+t*j,n*shorecount+t*(j+1))) for j in range(shorecount)]
    N=(t+n)*shorecount
    names=[None]*N
    E=[]
    colors=[]
    aux={}
    def edge(u,v,c):
        E.append((u,v))
        colors.append(c)
        return len(E)-1
    for rows,voters in zip(D,H):
        for j,x in enumerate(voters):
            cx=n+j
            hx=n+((j+1)%t)
            names[x]=cx
            index={i:edge(x,rows[(i+j)%n],i) for i in range(n)}
            for i in sorted(U-set(index)-{cx,hx}):
                edge(x,len(names),i)
                names.append(hx)
            aux[x]=cx,hx,index
    old=check(len(names),E,colors,q)
    protected=[]
    base=[]
    for rows,voters in zip(D,H):
        for x in voters:
            cx,hx,_=aux[x]
            require(U-old[x]=={cx,hx})
        pstar=[sum(i not in old[v] for v in rows)-
               sum(i in aux[x][:2] for x in voters) for i in range(q)]
        base.append(pstar)
        protected.append({i for i,v in enumerate(pstar) if v%2})
    require(base[0]==base[-1] and not any(protected))
    chosen=set()
    occupied=set()
    plan={}
    tasks=[x for voters in H for x in voters]
    def assign(j):
        if j==len(tasks):
            return True
        x=tasks[j]
        _,_,idx=aux[x]
        opts=[i for i,e in idx.items() if i not in chosen and E[e][1] not in occupied]
        rng.shuffle(opts)
        for a,b in combinations(opts,2):
            rows={E[idx[a]][1],E[idx[b]][1]}
            plan[x]=a,b
            chosen.update([a,b])
            occupied.update(rows)
            if assign(j+1):
                return True
            chosen.difference_update([a,b])
            occupied.difference_update(rows)
        return False
    require(assign(0))
    release=[]
    for rows,voters in zip(D,H):
        A,B=set(),set()
        release.append((A,B))
        for x in voters:
            cx,hx,idx=aux[x]
            a,b=plan[x]
            A.add(a)
            B.add(b)
            names[x]=a
            for i,c in [(a,cx),(b,hx)]:
                e=idx[i]
                row=E[e][1]
                require(c not in old[row] and row in rows)
                colors[e]=c
    now=check(len(names),E,colors,q)
    available=[[sum(i not in now[v] for v in rows) for i in range(q)] for rows in D]
    for rows,voters,p0,p1,(A,B) in zip(D,H,base,available,release):
        require(all(p1[i]==p0[i]+int(i in A|B) for i in range(q)))
        for x in voters:
            require(names[x] in A and len(U-now[x])==2 and names[x] not in now[x])
        require(len(A)==len(B)==t and A.isdisjoint(B))
    if paired:
        for j,(A,B) in enumerate(release):
            r=[max(0,a-b) for a,b in zip(available[j],available[1-j])]
            require(all(v==int(i in A|B) for i,v in enumerate(r)))
            require(2*len(B)==sum(r))
        rest=sorted(U-chosen)
        rng.shuffle(rest)
        for j,rows in enumerate(D):
            A,B=release[j]
            fail=set(B)
            loads=Counter()
            for i in sorted(B):
                options=[v for v in rows if names[v] is None and i not in now[v]]
                names[rng.choice(options)]=i
                fail.remove(i)
            require(not fail)
            for v in rows:
                if names[v] is None:
                    names[v]=min((i for i in rest[j::2] if i not in now[v]),
                                 key=lambda i:(loads[i],i))
                    loads[names[v]]+=1
        require(set(names[v] for v in D[0]).isdisjoint(names[v] for v in D[1]))
    else:
        A,B=release[0]
        require(sum(v%2 for v in available[0])==2*t)
        initial=list(B)+rng.sample(sorted(U-(A|B)),n-t)
        require(len(set(initial))==n)
        assignment=match([{v for v in D[0] if i not in now[v]} for i in initial],n)
        require(assignment is not None)
        for j,v in assignment.items():
            names[v]=initial[j]
    # Calculate deletion slots from the actual incidence arrays.
    palettes={v:U-now[v]-{names[v]} for rows in D for v in rows}
    sizes=[[sum(i in palettes[v] for v in rows) for i in range(q)] for rows in D]
    if paired:
        requests=[[i for i in range(q) for _ in range(max(0,sizes[j][i]-sizes[1-j][i]))]
                  for j in range(2)]
    else:
        requests=[[i for i,z in enumerate(sizes[0]) if z%2]]
    for rows,required in zip(D,requests):
        require(len(required)==len(rows))
        slots=match([{v for v in rows if i in palettes[v]} for i in required],n)
        require(slots is not None)
        for j,v in slots.items():
            palettes[v].remove(required[j])
            require(len(palettes[v])==d-t)
    # Synthesize physical internal edges from each balanced column.
    for i in range(q):
        lists=[[v for v in rows if i in palettes[v]] for rows in D]
        for L in lists:
            rng.shuffle(L)
        if paired:
            require(len(lists[0])==len(lists[1]))
            pairs=zip(*lists)
        else:
            require(len(lists[0])%2==0)
            pairs=zip(lists[0][::2],lists[0][1::2])
        for x,y in pairs:
            edge(x,y,i)
    final=check(len(names),E,colors,q,names)
    require(all(len(final[x])==d for x in range(N)))
    def bad():
        altered=names[:]
        altered[H[0][0]]=colors[0]
        check(len(names),E,colors,q,altered)
    expect_bad(bad)
    return Counter(voters=t*shorecount,slots=n*shorecount,
                   edges=len(E),ordinary=int(not paired),paired=int(paired),
                   repeated=len(E)-len({tuple(sorted(e)) for e in E}))


def negative_controls():
    # The last parallel-shore voter has a single compatible edge if its
    # predecessors occupy colors 0,1 and 2,3 and 4,7 in that order.
    opts=lambda first:[i for i in range(4,8) if i not in first and (i+1)%8 not in first]
    require(opts({4,7})==[5])
    require(opts({4,5})==[6,7])
    # A legal edge recoloring may give a vertex the same name as a leaf.
    check(4,[(0,1),(0,2),(0,3)],[0,1,4],5,[2,3,3,0])
    check(4,[(0,1),(0,2),(0,3)],[2,3,4],5,[0,4,4,1])
    expect_bad(lambda:check(4,[(0,1),(0,2),(0,3)],[2,3,4],5,[0,4,4,0]))


if __name__=='__main__':
    negative_controls()
    stats=growth_examples()
    require(stats['large_next']>0)
    print('power and expansion',dict(stats),flush=True)
    print('release identities',dict(audit_release_counts()),flush=True)
    out=Counter()
    for d,n,t in [(12,8,2),(20,16,2),(32,24,4),(48,32,6),(64,40,6),(88,54,8)]:
        for _ in range(15):
            for paired in (False,True):
                out+=complete(d,n,t,paired)
    print('realized boards',dict(out))
