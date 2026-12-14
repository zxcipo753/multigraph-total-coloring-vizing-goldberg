"""Full physical examples for the exposed-vertex extension in Lemma 12.

One cut leaf for every contact, individual named edges and arbitrary repeated
forbidden colors. The last check is completely independent of the algorithm.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from graph_checks import check, degrees, require


def fixture(rng,n,pad,mode,run):
    # Prescribe numbers of unused colors at each row. Some rows have high
    # exterior degree. The interior is a sum of near-perfect matchings.
    k=6*n
    q=k-1
    miss=[2]*n
    for x,f in enumerate([n,3*n//4,9*n//20]):
        miss[x]+=f
    for j in range(k-sum(miss)):
        miss[3+j%(n-3)]+=1
    require(sum(miss)==k)
    owners=[v for v,d in enumerate(miss) for _ in range(d)]
    rng.shuffle(owners)
    # Ensure the extra symbol has a predetermined omission.
    idx=owners.index(n-1)
    owners[idx],owners[q]=owners[q],owners[idx]
    oldholes=[[] for x in range(n)]
    E=[]
    old=[]
    occ=[{} for x in range(n)]
    deleted=[0]*n
    pad_color=owners.index(0)
    for i,x in enumerate(owners):
        oldholes[x].append(i)
        p=[v for v in range(n) if v!=x]
        rng.shuffle(p)
        for j in range(0,n-1,2):
            v,w=p[j:j+2]
            if pad and i==pad_color and j<n-3:
                deleted[v]=deleted[w]=1
                continue
            occ[v][i]=occ[w][i]=len(E)
            E.append((v,w))
            old.append(i)
    B0=len(E)
    require(2*B0>q*(n-1))
    z=[]
    cuts=[[] for _ in range(n)]
    for v in range(n):
        L=sorted(oldholes[v])
        if v==n-1 and run%2==1:
            L.remove(q)
            L.insert(0,q)
        z.append(L.pop(0))
        need=miss[v]-2+deleted[v]
        if q in L:
            # Leave star unused on the cut. If this vertex has only one
            # spare name we use star as its reservation.
            if len(L)-1<need:
                L.append(z[-1])
                L.remove(q)
                z[-1]=q
            else:
                L.remove(q)
        require(len(L)>=need)
        for j in L[:need]:
            t=len(E)
            cuts[v].append(t)
            E.append((v,n+t-B0))
            old.append(j)
    B=len(E)-B0
    U=set(old[B0:])
    T=set(range(q))-U
    m=len(T)
    b=list(map(len,cuts))
    require(len(U)==B and m>=n+2 and z[0] in T and len(set(z))==n and not U&set(z))
    require(B*3>=q and b[0]==max(b))
    require(max(degrees(n+B,E))==q-1)
    check(n+B,E,old,k)
    # Incoming cut and optional outgoing use at the exposed row.
    changes={}
    for x in (0,1,2,5,6):
        if cuts[x] and (x or mode!=3):
            changes[cuts[x][0]]=q+(x%2)
    if mode==0:
        c=old[cuts[0][1]]
        changes[cuts[0][1]]=q+1
    elif mode==1:
        c=next(z[v] for v in range(7,n) if z[v]<q and z[v] in occ[0]
               and 4*b[v]<B and E[occ[0][z[v]]][0]+E[occ[0][z[v]]][1] not in (1,2,5,6))
        changes[occ[0][c]]=q+1
    elif mode==2:
        c=next(t for t in sorted(U) if t in occ[0] and
               sum(E[occ[0][t]]) not in (1,2,5,6))
        changes[occ[0][c]]=q+1
    else:
        c=z[0]
    require(c<q and all(z[v]!=c or 4*b[v]<B for v in range(1,n)))
    live=old[:]
    for e,a in changes.items():
        live[e]=a
    check(n+B,E,[k+1 if old[t]==q else a for t,a in enumerate(live)],k+2)
    require(all(live[t]!=c for t,(v,w) in enumerate(E) if v==0 or w==0))
    outside=[]
    F=[]
    colors=sorted(T-{c})
    for v in range(n):
        vals=[]
        for j,t in enumerate(cuts[v]):
            # If requested by the leaf, its choice is the former edge
            # name. Otherwise place many of the same T names at all rows.
            a=old[t] if (t in changes and old[t]!=c) else colors[j%len(colors)]
            if v>=3 and j>=2 and rng.randrange(2):
                a=rng.randrange(q+2)
            while a==live[t] or (v==0 and a==c):
                a=(a+1)%(q+2)
            outside.append(a)
            vals.append(a)
        F.append(set(vals))
    return dict(n=n,k=k,q=q,z=z,E=E,old=old,live=live,occ=occ,cuts=cuts,B=B,U=U,
                T=T,m=m,b=b,B0=B0,c=c,changes=changes,F=F,outside=outside)


def hall(rows,allowed):
    rev={}
    def augment(v,seen):
        for a in allowed[v]:
            if a in seen:
                continue
            seen.add(a)
            if a not in rev or augment(rev[a],seen):
                rev[a]=v
                return True
        return False
    for v in rows:
        require(augment(v,set()),"final SDR failed")
    return {v:a for a,v in rev.items()}


def realize(n,k,q,z,E,old,live,occ,cuts,B,U,T,m,b,B0,c,changes,F,outside,rng):
    stats=Counter()
    fresh={q,q+1}
    original_final=live[B0:]
    require(len(set(z))==n and all(z[v] not in occ[v] for v in range(n)))
    def mate(v,t):
        require(v in E[t])
        return sum(E[t])-v
    def oldmate(v,a):
        return mate(v,occ[v][a]) if a in occ[v] else None
    touch=defaultdict(list)
    for t in changes:
        for v in E[t]:
            if v<n:
                touch[v].append(t)
    require(all(len(touch[v])<=1 for v in range(1,n)))
    if len(touch[0])==2:
        d=next(old[t] for t in touch[0] if t>=B0 and old[t]!=c)
    else:
        d=None
    H={v for v in range(1,n) if 4*len(F[v]&T)>=m}
    stats["difficult"]+=len(H)
    H.update(v for v in range(1,n) if z[v]==c)
    r=(4*B+m-1)//m+4
    extra=[v for v in range(1,n) if 4*b[v]<B and v not in H]
    rng.shuffle(extra)
    require(len(extra)>=r)
    Y=H|set(extra[:r])
    Z=Y|{0}|{v for v in range(n) if touch[v]}
    omit={c}|{z[v] for v in range(n) if 4*b[v]>=B}
    # The first surviving split label may be assigned as a vertex label.
    def suitable(i):
        if i in omit or any(oldmate(v,i) in Z for v in Z):
            return False
        y=oldmate(0,i)
        if d is not None and y is not None and oldmate(y,d) in Z:
            return False
        return True
    candidates=sorted(T|{q},key=lambda a:(a not in z,a))
    # For tiny finite instances the set Z may cover a matching in every
    # color. Try different valid inexpensive rows, all before the split.
    for _ in range(40):
        i=next((a for a in candidates if suitable(a)),None)
        if i is not None:
            break
        rng.shuffle(extra)
        Y=H|set(extra[:r])
        Z=Y|{0}|{v for v in range(n) if touch[v]}
    require(i is not None,"no split")
    if i in z and z.index(i)!=0:
        Y.add(z.index(i))
        stats["lost split reservation"]+=1
    require(c not in {z[v] for v in range(1,n) if v not in Y})
    protect=Z|Y
    spare=None
    discarded=None
    # View the old star as a symbol distinct from both new colors.
    # Internally it is initially q, so use a symbolic code k+1 here.
    tmp=k+1
    for t in range(B0):
        if t not in changes and old[t]==q:
            live[t]=tmp
    assigned=defaultdict(set)
    def recolor(t,a):
        require(t<B0 and t not in changes)
        for v in E[t]:
            if live[t] in fresh:
                assigned[v].remove(live[t])
            require(a not in assigned[v])
            if a in fresh:
                assigned[v].add(a)
        live[t]=a
    for t,a in changes.items():
        for v in E[t]:
            assigned[v].add(a)
    if d is not None:
        y=oldmate(0,i)
        if y is not None:
            discarded=occ[0][i]
            recolor(discarded,d)
            protect.add(y)
            if d in occ[y]:
                spare=occ[y][d]
                protect.add(mate(y,spare))
                stats["two-edge displacement"]+=1
            stats["double at representative"]+=1
    for t in range(B0):
        if old[t]==i and t!=discarded:
            u,v=E[t]
            colors=fresh-assigned[u]-assigned[v]
            require(bool(colors))
            recolor(t,min(colors))
    if spare is not None:
        u,v=E[spare]
        recolor(spare,min(fresh-assigned[u]-assigned[v]))
    def split(v):
        t=occ[v].get(i)
        return None if t==discarded else t
    vc=[None]*n
    vc[0]=c
    used={old[t] for t in changes}|{c}
    def release(v,new):
        t=split(v)
        if t is not None and live[t]==new:
            w=mate(v,t)
            require(w not in protect and v not in protect)
            recolor(t,2*q+1-new)
            stats["flip split"]+=1
    for v in sorted(Y):
        bad=protect|{oldmate(u,i) for u in protect}
        avail=U-set(old[t] for t in cuts[v])-F[v]
        require(4*len(avail)>=m or 2*len(avail)>=B)
        blocking=len(assigned[v])==2
        f=None
        if blocking:
            require(len(touch[v])==1)
            f=old[touch[v][0]]
            require(f in U or f==c)
        options=sorted(avail-used)
        rng.shuffle(options)
        for e in options:
            t=occ[v].get(e)
            if t is None:
                stats["already free"]+=1
                break
            a=mate(v,t)
            if a in bad:
                continue
            require(live[t]==e)
            if not blocking:
                new=min(fresh-assigned[v])
                release(a,new)
                recolor(t,new)
                protect.add(a)
                stats["direct changes"]+=1
            else:
                if any(old[h]==f for h in cuts[a]):
                    continue
                w=oldmate(a,f)
                if w in bad:
                    continue
                recolor(t,f)
                if w is not None:
                    ff=occ[a][f]
                    require(live[ff]==f)
                    release(a,q)
                    release(w,q)
                    recolor(ff,q)
                    protect.add(w)
                    stats["shifted partner"]+=1
                protect.add(a)
                stats["blocked changes"]+=1
            break
        else:
            raise ValueError("no auxiliary row")
        vc[v]=e
        used.add(e)
    residual=[v for v in range(1,n) if v not in Y]
    require(len(residual)<=n-r-1)
    allow={v:sorted(T-F[v]-{c}) for v in residual}
    sols=hall(residual,allow)
    remap={z[v]:a for v,a in sols.items()}
    if c in T:
        remap[c]=c
    domain=(T|{q})-{i}
    require(set(remap)<=domain)
    left=T-set(remap.values())
    remap.update(zip(sorted(domain-set(remap)),sorted(left)))
    require(set(remap.values())==T and len(remap)==m)
    for v,a in sols.items():
        vc[v]=a
    for t in range(B0):
        if live[t] in fresh:
            continue
        a=q if live[t]==tmp else live[t]
        require(a!=i)
        live[t]=remap.get(a,a)
    require(all(live[t]==a for t,a in changes.items()))
    require(len(set(vc))==n and max(vc)<q and live[B0:]==original_final)
    check(n+B,E,live,k+1,vc+outside)
    stats["instances"]+=1
    stats["edges"]+=len(E)
    stats["distinct SDR names"]+=len(sols)
    return stats


if __name__=="__main__":
    rng=Random(1516)
    totals=Counter()
    for n in (151,205,281):
        for pad in (0,1):
            for mode in range(4):
                for run in range(2):
                    params=fixture(rng,n,pad,mode,run)
                    totals+=realize(rng=rng,**params)
    for name in ("blocked changes","double at representative","two-edge displacement",
                 "flip split","lost split reservation","difficult","shifted partner"):
        require(totals[name]>0)
    print(dict(totals))
