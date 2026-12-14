"""Exact finite tests of the simultaneous parity repairs in Sections 27–28."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from graph_checks import check,require,expect_bad

rng=Random(202612140327)


def basis(rows):
    p={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i in p:
                v^=p[i]
            else:
                p[i]=v
                break
    return p


def rank(rows):
    return len(basis(rows))


def solve(rows,rhs):
    # Row-reduce one independent system over F_2. Free variables are zero.
    p={}
    for v,b in zip(rows,rhs):
        while v:
            i=v.bit_length()-1
            if i in p:
                v^=p[i][0]
                b^=p[i][1]
            else:
                p[i]=(v,b)
                break
        require(v!=0)
    x=0
    for i,(v,b) in sorted(p.items()):
        if bin(x&v).count("1")%2!=b:x|=1<<i
    require([bin(x&v).count("1")%2 for v in rows]==rhs)
    return x


def matrix(q,k,switches):
    R=[[0]*q for _ in range(k)]
    for j,(D,a,b,E) in enumerate(switches):
        require(0<=a<q and 0<=b<q and a!=b and E!=D)
        for site in (D,E):
            if site is not None:
                R[site][a]|=1<<j
                R[site][b]|=1<<j
    return R


def hall(R,need,base):
    # Contract the base span and test every subcollection of the blocks.
    if rank(base)!=len(base):return False
    for mask in range(1,1<<len(R)):
        add=[i for i in range(len(R)) if mask>>i&1 and need[i]]
        if not add:continue
        if rank(base+[z for i in add for z in R[i]])<len(base)+sum(need[i] for i in add):
            return False
    return True


def select(R,need):
    wanted=need[:]
    chosen=[]
    V=[]
    for i,t in enumerate(wanted):
        for _ in range(t):
            need[i]-=1
            for j,z in enumerate(R[i]):
                if hall(R,need,V+[z]):
                    chosen.append((i,j))
                    V.append(z)
                    break
            else:raise ValueError("no permissible representative")
    require(len(chosen)==rank(V)==sum(wanted))
    require(Counter(i for i,j in chosen)==Counter(dict(enumerate(wanted))))
    return chosen


def rank_checks():
    counts=Counter()
    # All no-loop maps on 4 tails, both alone and in every pair with
    # the indicated pattern of shared columns.
    functions=[]
    for q in range(2,9):
        for b in product(*(tuple(t for t in range(q) if t!=a) for a in range(q))):
            vectors=[(1<<a)|(1<<t) for a,t in enumerate(b)]
            r=rank(vectors)
            require(2*r>=q)
            if q==4:functions.append(b)
            counts['maps']+=1
            if 2*r==q:counts['tight_maps']+=1
            if q==8 and counts['maps']>125000:break
    for a,b in product(functions,repeat=2):
        sw=[(D,j,z,1-D if (D+j)%3 else None)
            for D,arr in enumerate((a,b)) for j,z in enumerate(arr)]
        R=matrix(4,2,sw)
        require(2*rank(R[0]+R[1])>=rank(R[0])+rank(R[1])>=4)
        rep=select(R,[1,1])
        for rhs in product([0,1],repeat=2):
            solve([R[z][i] for z,i in rep],list(rhs))
            counts['two_block_rhs']+=1
        counts['two_block_maps']+=1
    for _ in range(230):
        k=rng.randrange(2,7)
        need=[rng.randint(1,3) for _ in range(k)]
        q=4*max(need)+rng.randrange(5)
        sw=[]
        for D,t in enumerate(need):
            for a in rng.sample(range(q),4*t):
                b=rng.randrange(q-1)
                if b>=a:b+=1
                E=rng.choice([None]+[z for z in range(k) if z!=D])
                sw.append((D,a,b,E))
        R=matrix(q,k,sw)
        for mask in range(1,1<<k):
            S=[D for D in range(k) if mask>>D&1]
            r=rank([z for D in S for z in R[D]])
            require(2*r>=sum(rank(R[D]) for D in S)>=2*sum(need[D] for D in S))
            counts['rank_subfamilies']+=1
        rows=select(R,need[:])
        for _ in range(5):
            initial=[rng.randrange(1<<q) for z in range(k)]
            sol=solve([R[z][i] for z,i in rows],[initial[z]>>i&1 for z,i in rows])
            final=initial[:]
            for j,(D,a,b,E) in enumerate(sw):
                if sol>>j&1:
                    for z in (D,E):
                        if z is not None:final[z]^=(1<<a)|(1<<b)
            require(all((v>>i&1)==0 for z,i in rows for v in [final[z]]))
            require(all(q-bin(v).count('1')>=need[z] for z,v in enumerate(final)))
            counts['multi_block_rhs']+=1
    # If a column may hit all three blocks, projected rank two need
    # not even supply a single independent row from each.
    bad=[[3,3,12,12]]*3
    require(not hall(bad,[1,1,1],[]))
    expect_bad(lambda:select(bad,[1,1,1]))
    # Repeated tails and identical heads collapse the single-block rank.
    expect_bad(lambda:require(2*rank([3]*4)>=4))
    return counts


def physical():
    # The same voter can carry transpositions and one private switch on
    # disjoint edges. A second voter has its vertex and spare charged.
    q=16
    d=q-2
    X=set(range(q))
    n=13
    N=n*3+2
    W=[3*n,3*n+1]
    groups=[list(range(i*n,(i+1)*n)) for i in range(3)]
    E=[]
    names=[]
    todo=[]
    maps=[]
    owned=[set() for _ in groups]
    used=[0,0,0]
    def take(t):
        v=groups[t][used[t]]
        used[t]+=1
        return v
    def add(x,y,a):
        E.append((x,y))
        names.append(a)
        return len(E)-1
    def record(D,i,j,E,op):
        require(i not in owned[D])
        owned[D].add(i)
        maps.append((D,i,j,E))
        todo.append(op)
    for z in range(3):
        y=(z+1)%3
        # One direct and two transposition choices per group.
        i=7+z
        e=add(take(z),take(y),i)
        record(z,i,10+z,y,{e:10+z})
        for t,w in enumerate(W):
            i=2*z+t
            j=i+6
            e=add(take(z),w,i)
            h=add(take(y),w,j)
            record(z,i,j,y,{e:j,h:i})
    e=add(take(0),W[0],13)
    record(0,13,14,None,{e:14})
    for z in [1,2]:
        e=add(take(z),take(0),14)
        record(z,14,0,0,{e:0})
    for w in W:
        current={a for e,a in zip(E,names) if w in e}
        for i in sorted(set(range(d))-current):
            add(w,N,i)
            N+=1
    before=check(N,E,names,q)
    require(all(X-before[w]=={14,15} for w in W))
    require(all(len(S)==4 for S in owned))
    R=matrix(q,3,maps)
    base=select(R,[1,1,1])
    def parities(at):
        values=[]
        for z,G in enumerate(groups):
            value=0
            # Fixed charges of W[1] at its anchor. No W[0] charge.
            for i in range(q):
                p=sum(i not in at[v] for v in G)-int(z==1 and i in (14,15))
                if p%2:value|=1<<i
            values.append(value)
        return values
    old=parities(before)
    sol=solve([R[D][i] for D,i in base],[old[D]>>i&1 for D,i in base])
    for bits in range(1<<len(todo)):
        colors=names[:]
        expected=old[:]
        for j,op in enumerate(todo):
            if bits>>j&1:
                D,a,b,Y=maps[j]
                for z in (D,Y):
                    if z is not None:expected[z]^=1<<a|1<<b
                for e,c in op.items():colors[e]=c
        F=check(N,E,colors,q)
        require(15 not in F[W[0]] and X-F[W[1]]=={14,15})
        result=parities(F)
        require(expected==result)
        if bits==sol:require(all(not (result[D]>>i&1) for D,i in base))
    return 1<<len(todo)


def arithmetic():
    cnt=Counter()
    for d in [10**7,10**9,10**12]:
        for u in [F(1,1000),F(1,100000)]:
            b=u**3
            a=u**8
            require((1-2*b)*d>0)
            n=(1-a)*d/2
            require((F(1,2)-2*b)*d<=(1-b/5)*n)
            require((1-b/2)*d<=2*(1-b/5)*n)
            for s in [1,2,4,10,101]:
                for l in range(s):
                    for B in [s*n,(s+1)*n,10*s*n]:
                        low=B-l*(1-b/5)*n
                        require(low>=(s-l)*n and low>=b*B/5)
                        require(8*(s-l)/low<=F(17,d))
                        cnt['residual_bounds']+=1
            # Normalized loads, switch caps and stopping before greedy failure.
            for m in [11*u*d,F(d,2),F(d)]:
                den=m-u*d-b*d-u*d/2
                require(den>m/2 and m*b*d/den<=2*b*d)
                cnt['donor_bounds']+=1
            require(34*a+100*b/u*2+170*u<1)
            require(F(49,100)-F(35,100)-7*a>F(1,10))
            require(F(35,100)*d-1>=F(51,200)*d)
            require(14*u**10+10*u**29*a<u**9/10)
    # Release parity after meeting the necessary even-row lower bound.
    # Demand thresholds here are replaced by their exact combinatorial tests.
    for q in range(4,53):
        for n in range(1,q):
            s=max(q-2*n,0)
            for L in range(q+1):
                for e in range(max(0,s-L),q+1):
                    # Whenever e is small protect every even name, hence
                    # make all L releases on odd names. Otherwise try the
                    # worst possible loss, namely up to L evens.
                    if e<s+L:
                        if q-e<L:continue
                        final=e+L
                    else:final=e-L
                    require(q-final<=2*n)
                    if s:cnt['small_order_parities']+=1
                    else:cnt['large_order_parities']+=1
    # Bad choice on an even name destroys a tight parity budget.
    expect_bad(lambda:require(9-(1-1)<=2*4))
    return cnt


if __name__=="__main__":
    counts=rank_checks()+arithmetic()
    counts['physical_toggle_subsets']=physical()
    print("Sections 27–28",dict(counts))

