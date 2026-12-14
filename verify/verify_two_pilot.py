"""Exact tests of proposal algebra, collisions and physical moves in Lemma 21."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,permutations,product
from random import Random
from graph_checks import require,check,expect_bad

rng=Random(142591)


def moves():
    out=Counter()
    # Couple two regular voters on one or two parallel edges. Up to renaming,
    # the colors at their first contacts can be fixed on the first side.
    for d in [4,5,6]:
        q=d+2
        palette=set(range(q))
        for t in [1,2]:
            k=d-t
            edges=[(0,1)]*t+[(x,2+x*k+j) for x in [0,1] for j in range(k)]
            n=2+2*k
            first=list(range(t,d))
            for cy,hy in permutations(range(t,q),2):
                other=sorted(palette-set(range(t))-{cy,hy})
                cx,hx=d,d+1
                if cx==cy:continue
                old=list(range(d))+other
                initial=check(n,edges,old,q)
                require(palette-initial[0]=={cx,hx} and palette-initial[1]=={cy,hy})
                for j in range(t):
                    for i in sorted(set(first)&set(other)):
                        for bx,by in product(set(first)-{i},set(other)-{i}):
                            c=old[:]
                            for h,(choices,b,C,H) in enumerate(((first,bx,cx,hx),(other,by,cy,hy))):
                                c[t+h*k+choices.index(i)]=C
                                c[t+h*k+choices.index(b)]=H
                            c[j]=i
                            now=check(n,edges,c,q)
                            require(j!=by)
                            require(palette-now[0]=={bx,j} and palette-now[1]=={by,j})
                            for h,(C,H,B,vertex) in enumerate(((cx,hx,bx,j),(cy,hy,by,by))):
                                rows=range(2+h*k,2+(h+1)*k)
                                delta=Counter()
                                for v in rows:
                                    delta.update(initial[v])
                                    delta.subtract(now[v])
                                delta.update([C,H])
                                require(dict(+delta)==dict(Counter([i,B])) and not -delta)
                                require(bool({i,B}-{vertex}))
                            if out['pair_moves']==0:
                                wrong=old[:]
                                wrong[j]=i  # changed edge kept in both pools
                                expect_bad(lambda:check(n,edges,wrong,q))
                            out['pair_moves']+=1
                            out['parallel_moves']+=int(t==2)
                            if bx==by:out['equal_second_release']+=1
                            if k>=3:
                                # Identify two unselected or one selected and one
                                # unselected rows, realizing parallel contacts.
                                E=edges[:]
                                p1=first.index(i)
                                p2=next(jj for jj,b in enumerate(first) if b not in (i,bx))
                                E[t+p2]=E[t+p1]
                                check(n,E,old,q)
                                check(n,E,c,q)
                                out['parallel_contacts']+=1
    return out


def clique(m):
    # m+1 mutually adjacent voters, each of total degree 2m.
    # All voter pools omit precisely their distinct original vertex names
    # from a common (m+1)-set. Internal edge colors lie outside that set.
    require(m%2==1 and m>=5)
    d,q=2*m,2*m+2
    vertex=list(range(m+1))
    E=list(combinations(range(m+1),2))
    def color(x,y):
        i=x if y==m else ((x+y)*((m+1)//2))%m
        return m+1+i
    edge=[color(x,y) for x,y in E]
    where={e:j for j,e in enumerate(E)}
    pools=[]
    rows=[]
    for x in range(m+1):
        p={}
        rows.append([])
        for a in range(m+1):
            if a==x:continue
            p[a]=len(E)
            v=m+1+m*x+len(rows[-1])
            rows[-1].append(v)
            E.append((x,v))
            edge.append(a)
        pools.append(p)
    n=(m+1)**2
    before=check(n,E,edge,q)
    allnames=set(range(q))
    require(all(allnames-before[x]=={x,q-1} for x in range(m+1)))
    mark={}
    spare={}
    for x in range(0,m+1,2):
        y=x+1
        # Orient the disjoint physical edges. If the final edge repeats a
        # vertex color already taken, use two singleton moves on it.
        j=edge[where[x,y]]
        i=(x+2)%(m+1)
        bx=(x+3)%(m+1)
        by=x
        if j in vertex[:x]:
            # Two disjoint edges can still propose equal endpoint names.
            expect_bad(lambda:require(j not in vertex[:x],"equal clique proposals"))
            for v,a in ((x,y),(y,x)):
                edge[pools[v][a]]=vertex[v]
                edge[pools[v][i]]=q-1
                vertex[v]=a
                mark[v]={a,i}
                spare[v]=i
            continue
        edge[where[x,y]]=i
        for v,z in ((x,bx),(y,by)):
            edge[pools[v][i]]=vertex[v]
            edge[pools[v][z]]=q-1
            mark[v]={i,z}
        vertex[x]=j
        vertex[y]=by
        spare[x]=bx
        spare[y]=j
    now=check(n,E,edge,q)
    require(len(set(vertex))==m+1)
    if m%4==3: require(vertex[m-1]==m)
    for x in range(m+1):
        require(allnames-now[x]=={spare[x],vertex[x]})
        require(mark[x]-{vertex[x]})
        for a in range(q):
            old=sum(a not in before[z] for z in rows[x])
            new=sum(a not in now[z] for z in rows[x])
            require(new==old-int(a in (x,q-1))+int(a in mark[x]))
        savings=m-len(set(vertex[:x]+vertex[x+1:])&set(pools[x]))
        require(savings>=(m-3)//2)
    # Extend on leaves and test all total-color constraints literally.
    for x in range(m+1):
        for z in rows[x]:
            vertex.append(min(allnames-now[z]-{vertex[x]}))
    check(n,E,edge,q,vertex)
    return len(E)


def triple():
    stats=Counter()
    # The fixed-neighbor and residual-slack inequalities, without the
    # asymptotic errors. Integer algebra in normalized units.
    for d in range(4,51):
        for m in range((d+1)//2,d+1):
            for f in range(d-m+1):
                for g in range(d-m-f+1):
                    lower=m*(d-f)
                    require(lower-g*d>=(2*m-d)*d+f*(d-m))
                    require(lower>=m*(m+g) and 4*lower>=d*d+2*g*d)
                    if lower==g*d:
                        require(2*m==d and not f and g==m)
                    stats['slack']+=1
    # Exhaust all list incidences and adjacency relations of a 3-site
    # neighborhood in the 3-name intersection problem. The Cauchy bound
    # is tested both ways, with the diagonal and nonedges charged exactly.
    for masks in product(range(8),repeat=3):
        lengths=[bin(m).count('1') for m in masks]
        freq=[sum(m>>i&1 for m in masks) for i in range(3)]
        overlap=sum(bin(a&b).count('1') for a,b in product(masks,repeat=2))
        require(overlap==sum(i*i for i in freq))
        require(3*overlap>=sum(lengths)**2)
        for graph in range(8):
            deg=[0]*3
            holes=0
            for k,(i,j) in enumerate(combinations(range(3),2)):
                if graph>>k&1:
                    deg[i]+=1
                    deg[j]+=1
                else:
                    holes+=2*bin(masks[i]&masks[j]).count('1')
            require(overlap<=sum(lengths)+3*sum(deg)+holes)
            stats['list_graphs']+=1
    for a in [F(i,211) for i in range(212)]:
        require(a*a/2-(a-F(1,4))/2==(a-F(1,2))**2/2)
    # Ordered pairs, repeated labels and exterior contributions. A label
    # with three uses cannot be charged one saving per unordered pair.
    for w in product(range(5),repeat=6):
        names=Counter(a for a in w if a!=4)
        used=set(names)&{0,1,2}
        S=sum(names.values())-len(used)
        require(S>=names[3]+sum(names[i]==2 for i in range(3)))
        stats['savings']+=1
    return stats


def trials():
    # A finite independent activation experiment with old conflicts,
    # incompatible equal names, shared quotas and one two-site proposal.
    # Entries are (voter,name). The only nontrivial quota is for name 0.
    P=[((0,0),),((0,1),),((1,0),),((1,2),),((2,0),),
       ((3,1),),((2,2),(3,0)),((4,0),),((4,1),)]
    J={(0,2),(1,2),(2,3)}
    def conflict(i,j):
        return any(x==y or (a==b and tuple(sorted((x,y))) in J)
                   for x,a in P[i] for y,b in P[j])
    p=[F(1,256*len(row)) for row in P]
    S=Counter()
    total=0
    for bits in range(1<<len(P)):
        prob=F(1)
        A=[]
        for i in range(len(P)):
            if bits>>i&1:
                prob*=p[i]
                A.append(i)
            else:prob*=1-p[i]
        total+=prob
        crowded=sum(any(a==0 for _,a in P[i]) for i in A)>2
        live=[i for i in A if not (crowded and any(a==0 for _,a in P[i])) and
              all(i==j or not conflict(i,j) for j in A)]
        for i in live:S[i]+=prob
        for i,j in combinations(live,2):
            S[i,j]+=prob
            if (i,j)==(0,2) and not any(t not in (0,2) and
                    any(a==0 for x,a in P[t]) for t in A):
                S['exclusive']+=prob
    require(total==1)
    for i in range(len(P)):
        require(S[i]>=p[i]/2)
        for j in range(i+1,len(P)):
            if not conflict(i,j):require(S[i,j]>=p[i]*p[j]/2)
            else:require(S[i,j]==0)
    require(S['exclusive']>=p[0]*p[2]/2)
    return 1<<len(P)


if __name__=="__main__":
    stats=moves()+triple()
    for m in [5,7,9,15,31,51,101]:
        stats['clique_edges']+=clique(m)
        stats['cliques']+=1
    stats['activation_patterns']=trials()
    print("Section 26",dict(stats))

