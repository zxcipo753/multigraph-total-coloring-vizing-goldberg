"""Kempe components with parallel edges, linked endpoint decisions and mixing."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
from graph_checks import check, require


def chains(E, lab, i, j, owner):
    # Components are found by incidence in the multigraph, not by taking
    # connected components of an unlabelled simplification.
    at = defaultdict(list)
    for e, (x,y) in enumerate(E):
        if lab[e] in (i,j):
            at[x].append(e)
            at[y].append(e)
    require(all(len(v)<=2 for v in at.values()))
    unused = {e for v in at.values() for e in v}
    paths=[]
    circles=digons=0
    endpoints=defaultdict(list)
    while unused:
        start=min(unused)
        comp=set()
        todo=[start]
        while todo:
            e=todo.pop()
            if e in comp:
                continue
            comp.add(e)
            for x in E[e]:
                todo.extend(at[x])
        unused-=comp
        ends=[x for e in comp for x in E[e] if len(at[x])==1]
        require(len(ends) in (0,2))
        if not ends:
            circles+=1
            digons+=int(len(comp)==2)
            continue
        for x in ends:
            if owner[x] is not None:
                endpoints[owner[x],lab[at[x][0]]].append(len(paths))
        paths.append(comp)
    links=[[] for _ in paths]
    for g in set(owner)-{None}:
        for e,f in zip(endpoints[g,i],endpoints[g,j]):
            links[e].append(f)
            links[f].append(e)
    require(all(len(v)<=2 for v in links))
    pieces=[]
    unused=set(range(len(paths)))
    while unused:
        comp=set()
        todo=[unused.pop()]
        while todo:
            e=todo.pop()
            if e in comp:
                continue
            comp.add(e)
            todo.extend(links[e])
        unused-=comp
        pieces.append(frozenset().union(*(paths[e] for e in comp)))
    return pieces,circles,digons


def counts(E, word, owner, g, c):
    return sum(owner[x]==g for e,label in enumerate(word) if label==c for x in E[e])


def switch(E, word, owner, q, i, j, subset):
    n=len(owner)
    old=check(n,E,word,q)
    idx=frozenset().union(*subset)
    newlab=[i+j-c if e in idx else c for e,c in enumerate(word)]
    new=check(n,E,newlab,q)
    affected=[x for x in range(n) if old[x]!=new[x] and owner[x] is None]
    require(len(affected)<=2*len(subset))
    for x in range(n):
        if owner[x] is None and len(old[x])==q-1:
            miss=(set(range(q))-old[x]).pop()
            if miss in (i,j) and not set(e for e in idx if x in E[e]):
                require(old[x]==new[x])
            if miss in (i,j) and x in affected:
                require(set(range(q))-new[x]=={i+j-miss})
    change=0
    for g in set(owner)-{None}:
        a,b=(counts(E,word,owner,g,c) for c in (i,j))
        r,s=(counts(E,newlab,owner,g,c) for c in (i,j))
        require(a+b==r+s and min(a,b)<=r<=max(a,b))
        require((r-s)**2 <= (a-b)**2)
        change+=a*a+b*b-r*r-s*s
    return newlab,change


def structures():
    # Enumerate all ordered pairs of matchings on five vertices, retaining
    # coincident pairs as two labelled physical copies.
    vertices=range(5)
    pairs=list(combinations(vertices,2))
    fam=[list(FM) for k in range(3) for FM in combinations(pairs,k)
         if len({x for e in FM for x in e})==2*k]
    configs=decisions=circles=digons=links=0
    for f,g in product(fam,repeat=2):
        E=f+g
        lab=[0]*len(f)+[1]*len(g)
        for owner in ((0,0,0,1,1),(0,0,1,None,None),(0,0,0,0,None),
                      (None,)*5,(0,1,1,0,None)):
            chain,c,d=chains(E,lab,0,1,owner)
            circles+=c
            digons+=d
            configs+=1
            links+=sum(len(piece)>1 for piece in chain)
            im=False
            for bits in product((0,1),repeat=len(chain)):
                subset=[p for p,b in zip(chain,bits) if b]
                _,diff=switch(E,lab,owner,2,0,1,subset)
                decisions+=1
                if len(subset)==1 and diff>0:
                    im=True
            if any(abs(counts(E,lab,owner,h,0)-counts(E,lab,owner,h,1))>=3
                   for h in set(owner)-{None}):
                require(im)
    require(digons>0 and links>0)
    return configs,decisions,circles,digons,links


def embedded():
    # Each color has its own matching. Parallel copies, extra edges inside
    # a group, and leaves at prescribed missing incidences are all present.
    rng=Random(71)
    tours=improvements=changed=0
    for q in range(4,18):
        N=20
        E=[];word=[]
        owner=[None]*10+[0]*5+[1]*5
        missing=[rng.randrange(q) for _ in range(10)]
        for i in range(q):
            V=[x for x in range(10) if missing[x]!=i]
            V+=list(range(10,15)) if i<q//2 else list(range(15,20))
            rng.shuffle(V)
            for k in range(1,len(V),2):
                E.append((V[k-1],V[k]))
                word.append(i)
            if len(V)%2 and V[-1]<10:
                E.append((V[-1],len(owner)))
                word.append(i)
                owner.append(None)
        check(len(owner),E,word,q)
        while True:
            found=False
            for g in (0,1):
                col=[counts(E,word,owner,g,c) for c in range(q)]
                if max(col)-min(col)<3:
                    continue
                i=col.index(max(col));j=col.index(min(col))
                for step in chains(E,word,i,j,owner)[0]:
                    nw,ch=switch(E,word,owner,q,i,j,[step])
                    if ch>0:
                        improvements+=1
                        word=nw
                        found=True
                        break
                require(found)
                break
            if not found:
                break
        for r in range(1,3*q.bit_length()+1):
            for i in range(q):
                j=(2**r-1-i)%q
                if i>=j:
                    continue
                parts=chains(E,word,i,j,owner)[0]
                chosen=[C for C in parts if rng.randrange(2)]
                nw,_=switch(E,word,owner,q,i,j,chosen)
                changed+=sum(a!=b for a,b in zip(word,nw))
                word=nw
                tours+=1
            require(all(len(A)==q-1 for A in check(len(owner),E,word,q)[:10]))
            for g in (0,1):
                col=[counts(E,word,owner,g,c) for c in range(q)]
                require(max(col)-min(col)<=2)
    require(improvements)
    return tours,improvements,changed


def law():
    trials=0
    for q in range(2,91):
        for x in range(q):
            count=Counter({x:1})
            formula=[0]*q
            for j in range(1,3*q.bit_length()+1):
                count+=Counter({(2**j-1-z)%q:n for z,n in count.items()})
                # Count terms of both residue progressions by one full
                # period and a remainder, also for an even palette.
                formula=[0]*q
                period=q if q%2 else q//2
                whole,rem=divmod(1<<(j-1),period)
                for y in (x,1-x):
                    for h in range(period):
                        formula[(y+2*h)%q]+=whole+int(h<rem)
                require([count[t] for t in range(q)]==formula)
                require(max(abs(a*q-2**j) for a in formula)<=2*q)
                trials+=1
    return trials


def polynomial():
    # Conditional on the central coin, a second endpoint may agree
    # deterministically. Each of the other coins controls one or two.
    # Check generating functions coefficientwise.
    def mul(a,b):
        out=[F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        return out
    def pp(a,k):
        out=[1]
        for _ in range(k):
            out=mul(out,a)
        return out
    vals=total=0
    H=[1,F(1,2),F(1,8)]
    for partner in (0,1):
        for single in range(5):
            for twins in range(5):
                for opposite in range(5):
                    d=partner+single+2*(twins+opposite)
                    lhs=pp([1,1],partner+opposite)
                    lhs=mul(lhs,pp([1,F(1,2)],single))
                    lhs=mul(lhs,pp([1,1,F(1,2)],twins))
                    rhs=mul([1,1],pp(H,d))
                    require(all(x<=y for x,y in zip(lhs,rhs)))
                    vals+=1
    z=F(1)
    loss=F(1)
    for r in range(11):
        require(2**r*z<2 and loss<21)
        loss*=1+z
        z=z/2+z*z/8
        total+=1
    return vals,total


if __name__=="__main__":
    print("chain decisions",structures())
    print("seed rounds",embedded())
    print("reflections",law())
    print("prefix polynomials",polynomial())
