"""Finite checks of the copy-counting modifications in Sections 18-20."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from random import Random
from graph_checks import check,require

rng=Random(1922)


def half_cycles(edges):
    # Decompose an even bipartite multigraph into simple cycles, preserving IDs.
    at=defaultdict(set)
    for i,(x,y) in enumerate(edges):
        at[x].add(i)
        at[y].add(i)
    require(all(len(a)%2==0 for a in at.values()))
    cycles=[]
    while any(at.values()):
        start=next(x for x in sorted(at) if at[x])
        seen={start:0}
        path=[]
        x=start
        while True:
            e=min(at[x])
            x,y=(edges[e] if x==edges[e][0] else edges[e][::-1])
            path.append(e)
            at[x].remove(e)
            at[y].remove(e)
            x=y
            if x in seen:
                cut=seen[x]
                for e in path[:cut]:
                    a,b=edges[e]
                    at[a].add(e)
                    at[b].add(e)
                cycles.append(path[cut:])
                break
            seen[x]=len(path)
    require(sorted(i for C in cycles for i in C)==list(range(len(edges))))
    return cycles


def splitcoins(cycles,cut):
    answer={}
    j=0
    for C in cycles:
        w=next((u for u,e in enumerate(C) if e in cut),0)
        C=C[w:]+C[:w]
        require(len(C)%2==0)
        j+=1
        parity=0
        for e in C:
            if e in cut:
                j+=1
                parity=0
            else:
                answer[e]=(j,parity)
                parity^=1
    return answer


def halving():
    result=Counter()
    # Each permutation gives a new layer of physical edge copies.
    for other in product(list(permutations(range(3))),repeat=3):
        E=[(x,3+y) for row in ((0,1,2),)+other for x,y in enumerate(row)]
        C=half_cycles(E)
        result['digons']+=sum(len(H)==2 for H in C)
        at=[[i for i,e in enumerate(E) if x in e] for x in range(6)]
        for ncut in range(3):
            for cut in combinations(range(len(E)),ncut):
                q=splitcoins(C,cut)
                for x,I in enumerate(at):
                    live=[i for i in I if i in q]
                    signs=Counter(q[i] for i in live)
                    coins={j for j,b in signs}
                    require(sum(max(signs[j,0],signs[j,1]) for j in coins)<=2)
                    for i,j in combinations(live,2):
                        if E[i]!=E[j]:
                            a,u=q[i]
                            b,v=q[j]
                            # 4 * probability that both go left.
                            prob4=1 if a!=b else 2*int(u==v)
                            require(prob4<=1)
                            result['same-piece' if a==b else 'independent']+=1
                result['splits']+=1
    return result


def multigram():
    rows=pairs=diagonal=positive=0
    for n in (5,6,7,9,12):
        for _ in range(80):
            # On layer i choose one of two matchings equiprobably and independently.
            # A physical edge may belong to both outcomes on its layer.
            layers=[]
            k=rng.randrange(2,6)
            all_edges=[]
            for _ in range(k):
                match=[]
                for b in range(2):
                    perm=rng.sample(range(n),n)
                    match.append([tuple(sorted(e)) for e in zip(perm[::2],perm[1::2])])
                union=sorted(set(match[0]+match[1]))
                start=len(all_edges)
                all_edges.extend(union)
                layers.append([set(start+union.index(e) for e in m) for m in match])
            r=[[0]*n for _ in range(n)]
            mu=[[[0]*n for _ in range(n)] for _ in range(k)]
            for x,y in all_edges:
                r[x][y]+=1
                r[y][x]+=1
            M=max(max(row) for row in r)
            for a,layer in enumerate(layers):
                for outcome in layer:
                    for i in outcome:
                        x,y=all_edges[i]
                        mu[a][x][y]+=1
                        mu[a][y][x]+=1
            dot=lambda u,v:sum(a*b for a,b in zip(u,v))
            targets={(x,y):sum(dot(mu[a][x],mu[b][y]) for a in range(k)
                        for b in range(k) if a!=b) for x,y in combinations(range(n),2)}
            total=Counter()
            for choices in product(*layers):
                Y=[[0]*n for _ in range(n)]
                for layer in choices:
                    for e in layer:
                        x,y=all_edges[e]
                        Y[x][y]+=1
                        Y[y][x]+=1
                residual=[[a-b for a,b in zip(v,u)] for v,u in zip(r,Y)]
                for v,u in zip(r,Y):
                    require(dot(v,v)<=M*sum(v) and dot(u,u)<=M*sum(u))
                    diagonal+=dot(u,u)>sum(u)
                    rows+=1
                for x,y in targets:
                    yy=dot(Y[x],Y[y])
                    total[x,y]+=yy
                    pairs+=1
                    positive+=yy>0 and M>1
                    require(dot(residual[x],residual[y])==
                            dot(r[x],r[y])-dot(r[x],Y[y])-dot(Y[x],r[y])+yy)
            require(all(total[e]*4==targets[e]*(2**k) for e in targets))
    require(positive and diagonal)
    return rows,pairs,diagonal,positive


def switch():
    # Concrete two-arm instances. When p=v and q=u both a,b edges join u,v.
    # When r=w the last two role vertices collapse to a rectangle.
    counts=Counter()
    for a,b,k,j,l in permutations(range(5)):
        for (p,q),(rect1,rect2) in product([(4,5),(3,5),(4,2),(4,4),(3,2)],
                                            product([0,1],repeat=2)):
            x,y,u,v=range(4)
            E=[(x,y)]
            before=[None]
            after=[k]
            displays=[(x,u,p,6,7,6 if rect1 else 8,a,j),
                      (y,v,q,9,10,9 if rect2 else 11,b,l)]
            for X,U,P,W,T,R,A,J in displays:
                E.extend([(X,U),(U,P),(U,W),(P,T),(T,R)])
                before.extend([k,A,J,J,A])
                after.extend([A,J,None,A,J if R==W else None])
            # Fill remaining free labels at noninitial sites with private leaves.
            used=check(12,E[1:],before[1:],5)
            n=12
            for i in range(12):
                for h in sorted(set(range(5))-used[i]):
                    if (i,h) in [(x,a),(y,b)]:
                        continue
                    E.append((i,n))
                    n+=1
                    before.append(h)
                    after.append(h)
            blanks=[e for e,c in zip(E,after) if c is None]
            ends=[x for e in blanks for x in e]
            require(len(ends)==len(set(ends)))
            old=check(n,E[1:],before[1:],5)
            new=check(n,[e for e,c in zip(E,after) if c is not None],
                             [c for c in after if c is not None],5)
            require(old[x]|{a}==new[x] and old[y]|{b}==new[y])
            for z in range(2,n):
                require(new[z]<=old[z] and len(old[z]-new[z])==int(z in ends))
            counts['switches']+=1
            counts['simultaneous']+=p==v and q==u
            counts['shared']+=p==q
            counts['rectangular']+=rect1+rect2
    return counts


def shore_conflicts():
    counts=Counter()
    # Shores paired by i^1. An edge inside a shore uses two counts.
    for _ in range(400):
        size=5
        n=4*size
        k=11
        edges=[]
        at=[set() for _ in range(n)]
        colors=[]
        for _ in range(75):
            if edges and rng.random()<.5:
                x,y=rng.choice(edges)
            else:
                x,y=sorted(rng.sample(range(n),2))
            if x//size==((y//size)^1):
                continue
            options=sorted(set(range(k))-at[x]-at[y])
            if not options:
                continue
            c=rng.choice(options)
            edges.append((x,y))
            colors.append(c)
            at[x].add(c)
            at[y].add(c)
        def availability():
            P=[[0]*k for _ in range(4)]
            for x,A in enumerate(at):
                for c in range(k):
                    P[x//size][c]+=c not in A
            return P
        P0=availability()
        T0=[[max(0,P0[i][c]-P0[i^1][c]) for c in range(k)] for i in range(4)]
        T=[row[:] for row in T0]
        seen=Counter(edges)
        while True:
            old=sum(v*v for row in T for v in row)
            moves=[]
            out=Counter()
            for e,((x,y),j) in enumerate(zip(edges,colors)):
                D,E=x//size,y//size
                for i in sorted(set(range(k))-at[x]-at[y]):
                    if min(T[D][i],T[E][i])==0:
                        continue
                    if D==E and T[D][i]==1:
                        continue
                    gain=T[D][i]+T[E][i]-T[D][j]-T[E][j]-2*(1+(D==E))
                    if gain>0:
                        moves.append((gain,e,i))
            if not moves:
                break
            gain,e,i=max(moves)
            x,y=edges[e]
            j=colors[e]
            colors[e]=i
            for z in (x,y):
                at[z].remove(j)
                at[z].add(i)
                T[z//size][j]+=1
                T[z//size][i]-=1
            require(sum(v*v for row in T for v in row)==old-2*gain)
            counts['moves']+=1
            counts['parallel_moves']+=seen[x,y]>1
        require(check(n,edges,colors,k)==at)
        P=availability()
        for D in range(4):
            require(all(t>=0 for t in T[D]))
            require(T[D]==[T0[D][i]+P[D][i]-P0[D][i] for i in range(k)])
            require(sum(T0[D])==sum(T[D]))
            require(all(P[D][i]-P[D^1][i]==T[D][i]-T[D^1][i] for i in range(k)))
        representatives={}
        for e,((x,y),j) in enumerate(zip(edges,colors)):
            representatives.setdefault((x,y),e)
            for i in sorted(set(range(k))-at[x]-at[y]):
                D,E=x//size,y//size
                if T[D][i]<=T[D^1][i] or T[E][i]<=T[E^1][i]:
                    continue
                require(T[D][i]+T[E][i]<=T[D][j]+T[E][j]+4)
                counts['eligible']+=1
                counts['parallel']+=seen[x,y]>1
                if representatives[x,y]!=e:
                    continue
                X,Y=(x,y) if T[D][j]>=T[E][j] else (y,x)
                A,B=X//size,Y//size
                r=T[B][i]-T[B^1][i]
                require(r<=2*T[A][j]+4)
                out[X,i]+=r
        for (x,i),val in out.items():
            require(val<=2*sum(T[x//size])+4*len(at[x]))
            counts['arc_tests']+=1
    require(counts['parallel_moves'] and counts['parallel'])
    return counts


if __name__=='__main__':
    print('halving',dict(halving()),flush=True)
    print('switches',dict(switch()),flush=True)
    print('Gram rows, pairs, repeated diagonal, positive',multigram(),flush=True)
    print('squared minimization',dict(shore_conflicts()))
