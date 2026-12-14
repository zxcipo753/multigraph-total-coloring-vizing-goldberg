"""Leaf recoloring and bounded arrival tests for Sections 12–13."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from random import Random
from graph_checks import check, require
from verify_kempe import chains


def dependence(cols, active):
    """Exact kernel vector on at most one more column than constrained rows."""
    pivots={}
    for j,col in enumerate(cols):
        v=[F(col[i]) for i in active]
        w=[F(z==j) for z in range(len(cols))]
        for i in sorted(pivots):
            if v[i]:
                r,s=pivots[i]
                w=[a-v[i]*b for a,b in zip(w,s)]
                v=[a-v[i]*b for a,b in zip(v,r)]
        if not any(v):
            return w
        i=next(k for k,x in enumerate(v) if x)
        pivots[i]=([x/v[i] for x in v],[x/v[i] for x in w])
    raise ValueError("too few columns")


def rounding(cols,n):
    # The sum of absolute coefficients can only decrease under cancellation.
    require(all(sum(map(abs,c))<=2 for c in cols))
    x=[F(1,2)]*len(cols)
    unused=list(range(len(cols)))
    mass=[sum(abs(c[i]) for c in cols) for i in range(n)]
    while unused:
        rows=[i for i in range(n) if mass[i]>4]
        idx=unused[:len(rows)+1]
        require(len(idx)==len(rows)+1)
        w=dependence([cols[j] for j in idx],rows)
        require(any(w))
        require(all(sum(cols[j][i]*d for j,d in zip(idx,w))==0 for i in rows))
        t=min((1-x[j])/d if d>0 else -x[j]/d for j,d in zip(idx,w) if d)
        for j,d in zip(idx,w):
            x[j]+=t*d
            require(0<=x[j]<=1)
            if x[j] in (0,1):
                unused.remove(j)
                for i in range(n):
                    mass[i]-=abs(cols[j][i])
    require(all(abs(sum((2*v-1)*c[i] for v,c in zip(x,cols)))<=8 for i in range(n)))
    return x


def instance(rng,q,g):
    # Six units, two followers per unit. Reserve physical slot edges.
    units=6
    n=2*units
    free=list(range(q))
    E=[]; lab=[]
    # Each unit has the same missing set initially. This is a stress test
    # for the mixing, with both paired leaves and long alternating paths.
    for i in range(2*g,q):
        order=list(range(units))
        rng.shuffle(order)
        for j in range(0,len(order),2):
            E.append((order[j],order[j+1]))
            lab.append(i)
    base=len(E)
    slot={}
    for v in range(n):
        for i in range(g):
            slot[len(E)]=v
            E.append((v//2,units+len(slot)-1))
            lab.append((v%2)*g+i)
    def verify():
        check(units+len(slot),E,lab,q)
    verify()
    p=1<<((q//2).bit_length()-1)
    require(q<4*p<=2*q)
    rng.shuffle(free)
    P=free[:p]
    def switches(pairs):
        moves=[]
        for a,b in pairs:
            for C in chains(E,lab,a,b,[None]*(units+len(slot)))[0]:
                touched=[t for t in C if t in slot]
                require(len(touched)<=2)
                if touched:
                    moves.append((C,a,b,touched))
        return moves
    def swap(moves,bits):
        for (C,a,b,_),z in zip(moves,bits):
            if z:
                for t in C:
                    require(lab[t] in (a,b))
                    lab[t]=a+b-lab[t]
        verify()
    blocks=coins=twins=rounds=0
    for start in range(p,q,p):
        chunk=free[start:start+p]
        chunk+=free[p:p+p-len(chunk)]
        require(len(set(chunk))==p and set(P).isdisjoint(chunk))
        S=set(P+chunk)
        cnt=Counter(slot[t] for t in slot if lab[t] in S)
        moves=switches(zip(P,chunk))
        cols=[]
        for C,a,b,hit in moves:
            col=[0]*n
            for t in hit:
                col[slot[t]]+=1 if lab[t]==b else -1
            cols.append(col)
        bits=rounding(cols,n)
        swap(moves,bits)
        have=Counter(slot[t] for t in slot if lab[t] in P)
        require(all(abs(2*have[v]-cnt[v])<=8 for v in range(n)))
        blocks+=len(moves)
    require(min(have[v] for v in range(n))>=F(g,8)-8)
    r=g//16
    keep=[]
    for v in range(n):
        keep+=rng.sample([t for t in slot if slot[t]==v and lab[t] in P],r)
    lab=lab[:base]+[lab[t] for t in keep]
    E=E[:base]+[(slot[t]//2,units+i) for i,t in enumerate(keep)]
    slot={base+i:slot[t] for i,t in enumerate(keep)}
    verify()
    prefixes=[P]
    while len(prefixes[0])>1:
        pp=[]
        for part in prefixes:
            d=len(part)//2
            pp.extend([part[:d],part[d:]])
            moves=switches(zip(part[:d],part[d:]))
            start={t for t in slot if lab[t] in part}
            require(sorted(t for _,a,b,X in moves for t in X)==sorted(start))
            coins+=len(moves)
            twins+=sum(len(X)==2 for _,a,b,X in moves)
            # Count tests through one coin for the full external relation
            # including every follower outside the same quotient unit.
            uses=Counter()
            own={t:j for j,(_,a,b,X) in enumerate(moves) for t in X}
            size=max((sum(E[t][0]!=E[s][0] for t in start) for s in start),default=0)
            for s in start:
                uses.update({own[s]}|{own[t] for t in start if E[t][0]!=E[s][0]})
            require(max(uses.values(),default=0)<=2*(size+1))
            swap(moves,[rng.randrange(2) for _ in moves])
            require(all(lab[t] in part for t in start))
            rounds+=1
        prefixes=pp
    holes=check(units,E[:base],lab[:base],q)
    menus=[set() for _ in range(n)]
    for t,v in slot.items():
        menus[v].add(lab[t])
    require(all(len(O)==r and not O&holes[v//2] for v,O in enumerate(menus)))
    require(all(not menus[v]&menus[v+1] for v in range(0,n,2)))
    # Scaled simultaneous selection: unit pairs, external cycle and two
    # group tests. This checks actual solutions, not an LLL approximation.
    adj=[set() for _ in menus]
    for a,b in [(z,z+1) for z in range(0,n,2)]+[(z,(z+3)%n) for z in range(n)]:
        adj[a].add(b);adj[b].add(a)
    choice=[]
    def fill(v):
        if v==n:
            return True
        for c in sorted(menus[v]):
            if any(j<v and choice[j]==c for j in adj[v]):
                continue
            if sum(c==t for j,t in enumerate(choice) if j%2==v%2)>=2:
                continue
            choice.append(c)
            if fill(v+1):
                return True
            choice.pop()
        return False
    require(fill(0))
    require(all(choice[v]!=choice[w] for v,L in enumerate(adj) for w in L))
    return blocks,coins,twins,rounds


def split_laws():
    # Exact conditional count law with one fixed partner, including
    # anticorrelated and correlated pairs of all sizes in this range.
    n=0
    for a,b,c,x in product(range(5),range(5),range(5),range(3)):
        widths=[1]*a+[2]*b+[0]*c
        size=a+2*b+2*c+int(x!=0)
        distribution=Counter(sum(z*w for w,z in zip(widths,bits))+c+int(x==2)
                             for bits in product(range(2),repeat=len(widths)))
        count=sum(distribution.values())
        mean=F(sum(y*f for y,f in distribution.items()),count)
        var=sum((y-mean)**2*f for y,f in distribution.items())/count
        require(abs(2*mean-size)<=1 and var*2<=size)
        require(sum(w*w for w in widths)<=2*size)
        n+=1
    return n


def repetition():
    # Each menu contains r distinct colors. Check the exact expectation
    # and the discrete Jensen upper bound for balanced multiplicities.
    cases=0
    for q,r,N in ((4,2,4),(4,3,4),(5,3,3)):
        fam=list(combinations(range(q),r))
        for menus in combinations(range(len(fam)+N-1),N):
            L=[fam[a-i] for i,a in enumerate(menus)]
            counts=Counter(c for O in L for c in O)
            mean=F(sum(len(set(w)) for w in product(*L)),r**N)
            h=F(r-1,r)
            require(mean==sum(1-h**counts[c] for c in range(q)))
            lo,extra=divmod(N*r,q)
            require(mean<=q-(q-extra)*h**lo-extra*h**(lo+1))
            cases+=1
    return cases


def force_several():
    trials=0
    for n in range(2,7):
        for k in range(1,n+1):
            for images in [tuple(range(k)),tuple(range(n-1,n-k-1,-1))]:
                pre=Counter()
                for perm in permutations(range(n)):
                    p=list(perm)
                    for x,c in enumerate(images):
                        j=p.index(c)
                        p[x],p[j]=p[j],p[x]
                    require(tuple(p[:k])==images)
                    require(all(p[i]==a for i,a in enumerate(perm) if i>=k and a not in images))
                    pre[tuple(p)]+=1
                    trials+=1
                require(set(pre.values())=={factorial(n)//factorial(n-k)})
    return trials


def head_capacity():
    # A simple constraint graph of sites with many labels to the same head.
    # Every partial assignment in the fixtures is counted.
    n=5
    lists=range(7)
    head=[[(a+x)%7//3 if a!=6 else None for a in lists] for x in range(n)]
    seen=fail=0
    counts={}
    for mask in range(1<<n):
        X=[x for x in range(n) if mask>>x&1]
        good=0
        for word in product(lists,repeat=len(X)):
            if any(y==x+1 and a==b for (x,a),(y,b) in combinations(zip(X,word),2)):
                continue
            arrivals=Counter(head[x][a] for x,a in zip(X,word) if head[x][a] is not None)
            seen+=1
            if max(arrivals.values(),default=0)>4:
                fail+=1
                continue
            good+=1
        counts[mask]=good
        for x in X:
            require(2*good>=len(lists)*counts[mask^(1<<x)])
    require(fail)
    return seen,fail


if __name__=="__main__":
    rng=Random(1512)
    runs=[instance(rng,q,g) for q,g in [(263,104),(504,112),(527,128),(727,144)]]
    print("path columns, coins, twins, parts",tuple(map(sum,zip(*runs))))
    print("split laws",split_laws(),"repetition",repetition(),"forcing",force_several(),
          "head counts",head_capacity())
