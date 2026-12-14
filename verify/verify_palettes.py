"""Exact Latin trades, balanced leaves, and prescribed ordinary palettes."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter, defaultdict
from itertools import product,combinations
from random import Random
from graph_checks import check, require, expect_bad


def latin(r,c,m):
    i,x=r; j,y=c
    return (i^j,(-1)**i*(y-x)%m)


def original(a,b,m):
    # a,b are (part,label) with parts 0=row,1=column,2=symbol.
    require(a[0]!=b[0])
    f=dict((a,b))
    if 0 not in f:
        j,y=f[1]; k,t=f[2]
        f[0]=(j^k,(y-(-1)**(j^k)*t)%m)
    elif 1 not in f:
        i,x=f[0]; k,t=f[2]
        f[1]=(i^k,(x+(-1)**i*t)%m)
    else:
        f[2]=latin(f[0],f[1],m)
    return f[0],f[1],f[2]


def sides(tri):
    return tuple(((i,tri[i]),((i+1)%3,tri[(i+1)%3])) for i in range(3))


def account(triples):
    c=Counter(edge for tri in triples for edge in sides(tri))
    require(all(a==1 for a in c.values()),"repeated pair")
    return set(c)


def trade(m,r,c,s,x):
    s0=latin(r,c,m)
    require(s!=s0)
    i,a=r; j,b=c; k,t=s
    c0=original((0,r),(2,s),m)[1]
    r0=original((1,c),(2,s),m)[0]
    c1=(1^i^k,x)
    r1=(1^j^k,(x+(-1)**(i^j^k)*(b-a))%m)
    r2=(1^i,(c0[1]+x-a)%m)
    c3=(1^j,(r0[1]+r1[1]-b)%m)
    if len({r,r0,r1,r2})<4 or len({c,c0,c1,c3})<4:
        return None
    changes={}
    for u,v,a0,b0 in ((r,r2,c0,c1),(r0,r1,c,c3),(r,r1,c,c1)):
        cells=[(u,a0),(v,b0),(u,b0),(v,a0)]
        h,l,d,e=[changes.get(z,latin(*z,m)) for z in cells]
        require(h==l and d==e and d!=h,"false intercalate")
        for z,y in zip(cells,(d,d,h,h)):
            changes[z]=y
    before={(u,v,latin(u,v,m)) for u,v in changes}
    after={(u,v,h) for (u,v),h in changes.items()}
    require(len(before)==len(after)==10 and (r,c,s) in after)
    require(account(before)==account(after))
    return before,after


def all_trades():
    targets=params=success=bad=0
    for m in (3,4,5,6,7,9):
        labels=list(product(range(2),range(m)))
        for r,c,s in product(labels,repeat=3):
            if latin(r,c,m)==s:
                continue
            targets+=1
            must={original(a,b,m) for a,b in sides((r,c,s))}
            require(len(must)==3)
            blocked=0
            # No additional triple can occur at more than seven distinct
            # parameters. In fact it must use a fixed coordinate.
            uses=Counter()
            for x in range(m):
                params+=1
                result=trade(m,r,c,s,x)
                if result is None:
                    blocked+=1
                    continue
                before,after=result
                require(must<=before)
                for tup in before-must:
                    require(any(tup[i]==v[i] for v in must for i in range(3)))
                    uses[tup]+=1
                success+=1
            require(blocked<=4 and max(uses.values(),default=0)<=7)
            bad=max(bad,blocked)
    return targets,params,success,bad


def walk(h):
    z=list(range(h+1))
    for j in reversed(range(1,h+1)):
        z.extend([j+h,j-1])
    require(z[-1]==z[0])
    require(Counter(zip(z,z[1:])) == Counter(e for j in range(1,h+1)
            for e in ((j-1,j),(j,h+j),(h+j,j-1))))
    z.pop()
    phase={}
    for j,x in enumerate(z):
        require(phase.setdefault(x,j%3)==j%3)
    require(max(Counter(z).values())<=2)
    return z


def cycles(E):
    out=defaultdict(set)
    for u,v in E:
        out[u].add(v)
    require(Counter(u for u,v in E)==Counter(v for u,v in E))
    while out:
        u=min(out)
        seen={}
        route=[]
        while u not in seen:
            seen[u]=len(route)
            route.append(u)
            u=min(out[u])
        cyc=route[seen[u]:]
        for u,v in zip(cyc,cyc[1:]+cyc[:1]):
            out[u].remove(v)
            if not out[u]:
                del out[u]
        require(len(cyc)%3==0)
        yield cyc


def triple(a,b,c):
    require({a[0],b[0],c[0]}=={0,1,2})
    return tuple(z for _,z in sorted([a,b,c]))


def patch(N,holes,rng):
    m=N//2
    labels=list(product(range(2),range(m)))
    require(N==2*m)
    damaged={original(a,b,m) for a,b in holes}
    D=account(damaged)-holes
    reserved=set(damaged)
    insert=[]; replace=[]
    for cyc in cycles(D):
        h=len(cyc)//3
        z=walk(h)
        assigned={}
        for x in dict.fromkeys(z):
            neighbors=set()
            for j,k in enumerate(z):
                if k!=x:
                    continue
                part=(cyc[j][0]+2)%3
                neighbors.update([cyc[j],cyc[(j+1)%len(z)]])
                for w in (z[j-1],z[(j+1)%len(z)]):
                    if w in assigned:
                        neighbors.add(assigned[w])
            # Distinct within the cycle suffices for these finite instances.
            for candidate in rng.sample(labels,N):
                a=part,candidate
                if a in cyc or a in assigned.values():
                    continue
                marks={original(a,b,m) for b in neighbors}
                if len(marks)==len(neighbors) and not marks & reserved:
                    assigned[x]=a
                    reserved.update(marks)
                    break
            else:
                raise ValueError("no finite embedding")
        for j,v in enumerate(cyc):
            insert.append(triple(v,assigned[z[j-1]],assigned[z[j]]))
            replace.append(triple(v,cyc[(j+1)%len(z)],assigned[z[j]]))
        for j in range(1,h+1):
            replace.append(triple(assigned[j-1],assigned[j],assigned[j+h]))
    require(len(reserved)==len(damaged)+3*len(insert))
    require(account(insert).isdisjoint(D))
    require(account(insert)|D==account(replace))
    after=list(replace)
    for tup in insert:
        must={original(a,b,m) for a,b in sides(tup)}
        for x in rng.sample(range(m),m):
            result=trade(m,*tup,x)
            if result and result[0]&reserved==must:
                reserved.update(result[0])
                after.extend(sorted(result[1]-{tup}))
                break
        else:
            raise ValueError("no finite trade")
    require(account(after).isdisjoint(holes))
    require(account(reserved)==account(after)|holes)
    all_triples={(r,c,latin(r,c,m)) for r,c in product(labels,repeat=2)}
    final=(all_triples-reserved)|set(after)
    require(account(all_triples)-holes==account(final))
    return final,len(damaged),len(insert)


def corrected(N,seed,kind):
    # Two internal round-robin systems, some omitted incidences, unequal
    # demand differences, common reservoir replacements, then an actual
    # triangle decomposition of the final tripartite graph.
    rng=Random(seed)
    n=2*N
    main=N-1
    k=2*N-1
    colors={}
    lists=[set(range(k)) for _ in range(n)]
    def add(x,y,c):
        e=min(x,y),max(x,y)
        require(e not in colors)
        colors[e]=c
    for i in range(main):
        for a in (0,N):
            add(a+i,a+N-1,i)
            for t in range(1,N//2):
                add(a+(i+t)%main,a+(i-t)%main,i)
    omit=set()
    if kind:
        for x,y in ((2,N-1),(N+4,2*N-1)):
            c=colors.pop((x,y))
            omit.add((x,y))
            lists[x].remove(c)
            lists[y].remove(c)
        for x,y,c in ((7,N+7,k-1),(11,N+9,k-2)):
            omit.add((x,y))
            lists[x].remove(c)
            lists[y].remove(c)
    def diff(c):
        return sum(c in L for L in lists[:N])-sum(c in L for L in lists[N:])
    for c in range(k):
        require(diff(c)==2*sum((int(y<N)-int(x>=N)) for (x,y),v in colors.items() if c==v))
    # Use one pair of internal main edges for a controlled two-sided trim.
    for j in range(1+kind):
        base=2*j
        group=[e for e,c in colors.items() if c==10+j]
        a,b=next(e for e in group if e[1]<N)
        x,y=next(e for e in group if e[1]<N and e!=(a,b))
        u,v=next(e for e in group if e[0]>=N)
        t,w=next(e for e in group if e[0]>=N and e!=(u,v))
        # The trim opens two requests on each side. Use distinct helpers for both.
        colors[a,b]=colors[u,v]=main+base
        for step,(A,B) in enumerate(((a,u),(b,v))):
            X,Y=next(e for e in group if e[1]<N and colors[e]==10+j
                     and (e[0],B) not in omit|set(colors))
            P,R=next(e for e in group if e[0]>=N and colors[e]==10+j
                     and (A,e[0]) not in omit|set(colors) and (Y,e[1]) not in omit|set(colors))
            colors[X,Y]=colors[P,R]=main+4+2*j+step
            for x0,y0 in ((A,P),(Y,R),(X,B)):
                add(x0,y0,10+j)
    at=check(n,list(colors),list(colors.values()),k)
    need=[L-A for L,A in zip(lists,at)]
    require(all(set(range(main))<=A for A in at)) if not kind else None
    require(all(not (A & set(range(main))) for A in need))
    require(all(sum(c in L for L in need[:N])==sum(c in L for L in need[N:])
                for c in range(main,k)))
    pts=list(product(range(2),range(N//2)))
    table=[rng.sample(pts,N) for _ in range(3)]
    inv=[{v:j for j,v in enumerate(line)} for line in table]
    holes=set()
    for x,y in set(colors)|omit:
        if x<N<=y:
            holes.add(((0,table[0][x]),(1,table[1][y-N])))
    for x,L in enumerate(need):
        for c in set(range(main,k))-L:
            z=2,table[2][c-main]
            s=x//N,table[x//N][x%N]
            holes.add((z,s) if x<N else (s,z))
    final,damage,changes=patch(N,holes,rng)
    for r,c,s in final:
        add(inv[0][r],N+inv[1][c],main+inv[2][s])
    require(len(colors)==n*(n-1)//2-len(omit) and omit.isdisjoint(colors))
    require(check(n,list(colors),list(colors.values()),k)==lists)
    return n,len(holes),damage,changes,len(colors)


if __name__=="__main__":
    for j in range(1,401):
        walk(j)
    expect_bad(lambda:list(cycles({((0,1),(1,2))})))
    print("sizes, holes, damaged, trades, assigned edges",
          [corrected(m,73+m,i) for m in (160,192,244) for i in (0,1)],flush=True)
    print("off-square triples, parameters, successful trades, maximum excluded",all_trades())
