"""Finite checks of the half-multiplicity separation and the two lifting rules."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product, combinations
from math import comb
from random import Random
from graph_checks import (check, color, degrees, density, graph, matchings,
                          pairs, quotient, require, weighted_subsets)


def finite():
    tested = positive = padded = edge_witness = 0
    for n, cap in [(3,9),(4,4),(5,2),(6,1)]:
        for w in product(range(cap+1), repeat=comb(n,2)):
            mu = max(w)
            if mu == 0:
                continue
            E = graph(n,w)
            D = max(degrees(n,E))
            data = list(weighted_subsets(n,E))
            # Nestedness and separation are strongest at the first threshold.
            for r in range((mu+1)//2,mu+1):
                tested += 1
                q = D+r
                over = [(X,e,B) for X,e,B in data if 2*e > q*(len(X)-1)]
                if not over:
                    continue
                positive += 1
                m,F,_ = quotient(n,E,[X for X,_,_ in over])
                require(max(degrees(m,F))<=D and density(m,F)<=q)
                require(color(m,F,q) is not None)
                for X,e,B in over:
                    h = len(X)
                    k = (2*e+h-2)//(h-1)
                    require(mu*h>q and B+2<=q-r*h and 2*(q-r*h)<q)
                    require(q<k<=D+mu)
                    idx = {x:i for i,x in enumerate(sorted(X))}
                    H = [(idx[x],idx[y]) for x,y in E if x in X and y in X]
                    b = [degrees(n,E)[x] for x in sorted(X)]
                    b = [di-hi for di,hi in zip(b,degrees(h,H))]
                    for M in matchings(list(range(h)), k*(h-1)//2-e):
                        padded += int(bool(M))
                        H1 = H+M
                        require(density(h,H1)==k and max(degrees(h,H1))<k)
                        word = color(h,H1,k)
                        require(word is not None)
                        at = check(h,H1,word,k)
                        missing = [set(range(k))-A for A in at]
                        require(all(len(S)>=k-D-1+a for S,a in zip(missing,b)))
                        require(all(sum(c in S for S in missing)==1 for c in range(k)))
                        edge_witness += 1
    return tested,positive,padded,edge_witness


def arithmetic():
    # Check the open inequalities, both endpoints and the integer concavity range.
    count = 0
    for D in range(2,241):
        for mu in range(1,D+1):
            for r in sorted({(mu+1)//2,mu-1,mu} - {0}):
                q = D+r
                for n in range(max(3,q//mu+1), 1+(q-2)//r):
                    if n%2==0:
                        continue
                    w = q-r*n
                    require(w>=2 and 2*w<q)
                    if 2*r<=w:
                        require(q-mu>=w and r*(q+mu)-mu*w>=2*r*r)
                        for t in range(2, w//r+1, 2):
                            require(t*(q+mu-mu*t)>=2*w)
                    count += 1
    return count


def constructive():
    # Odd complete core of multiplicity a, arbitrary deleted matching restored
    # by padding. Saturate a selection of exposed rows by pendant contacts.
    rng = Random(154)
    good=badchoices=vertices_split=contacts=0
    for n in range(3,34,2):
        for a in (2,3,5,7,16):
            k,q = a*n,a*n-1
            for m in range((n-1)//2):
                M = {(i,i+1) for i in range(0,2*m,2)}
                E = [e for j in range(a) for e in pairs(n) if j or e not in M]
                ec = [j*n+(x+y)%n for j in range(a) for x,y in pairs(n)
                      if j or (x,y) not in M]
                require(2*len(E)>q*(n-1))
                # The padded missing colors are 2*x in each cyclic layer.
                for _ in range(3):
                    active = [x for x in range(2*m) if rng.randrange(4)]
                    B = len(active)
                    cut = {x:n+2*x%n for x in active}
                    out = {x:rng.randrange(q+2) for x in active}
                    U,V=set(),set()
                    for x in active:
                        if rng.randrange(3):
                            continue
                        (U if rng.randrange(2) else V).add(x)
                    if 2*(a*len(U)*len(V)+len(U)+len(V))+B>=2*(k-B):
                        badchoices += 1
                        continue
                    orig = list(range(q))
                    rng.shuffle(orig)
                    oldcut = dict(zip(active,orig[:B]))
                    newcut = {x:q if x in U else q+1 if x in V else c
                              for x,c in oldcut.items()}
                    for x in active:
                        if out[x]==newcut[x]:
                            out[x]=(out[x]+1)%(q+2)
                    forbidden = set(cut.values()) | {2*x%n for x in U|V}
                    forbidden.update(c for (x,y),c in zip(E,ec)
                                     if (x in U and y in V) or (y in U and x in V))
                    free = sorted(set(range(k))-forbidden)
                    require(bool(free))
                    split = free[0]
                    labels = sorted(set(range(k))-set(cut.values())-{split})
                    unused = orig[B:]
                    for j in range(len(unused)):
                        remap = {cut[x]:oldcut[x] for x in active}
                        remap.update(zip(labels,unused[j:]+unused[:j]))
                        if all(remap.get(2*x%n) != out[x] for x in active):
                            break
                    else:
                        raise ValueError("failed cyclic extension")
                    vc=[]
                    for x in range(n):
                        if 2*x%n == split:
                            vertices_split += 1
                            require(x not in U|V)
                            vc.append(q+1 if out.get(x)==q else q)
                        else:
                            vc.append(remap[2*x%n])
                    newec=[]
                    for (x,y),c in zip(E,ec):
                        if c == split:
                            newec.append(q+1 if {x,y}&U else q)
                        else:
                            newec.append(remap[c])
                    full = E + [(x,n+i) for i,x in enumerate(active)]
                    check(n+B,full,newec+[newcut[x] for x in active],q+2,
                          vc+[out[x] for x in active])
                    good+=1
                    contacts+=B
    return good,badchoices,vertices_split,contacts


if __name__=="__main__":
    print("arithmetic", arithmetic(),flush=True)
    print("lifts, outside budget, split vertex, contacts",constructive(),flush=True)
    print("graphs by threshold, overfull, nonempty matchings, padded checks",finite())
