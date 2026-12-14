"""Finite exact checks of the elementary matching and coloring reductions.
No external packages. This checks small witnesses, not general integrality.
"""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import combinations, product
from random import Random

def need(ok, message):
    if not ok:
        raise ArithmeticError(message)

def matching_vectors(n,den):
    edges=list(combinations(range(n),2))
    cuts=[]
    for mask in range(1<<n):
        cuts.append([i for i,(a,b) in enumerate(edges) if (mask>>a^mask>>b)&1])
    odd=[u for u in range(1<<n) if bin(u).count('1')%2]
    many=0
    for a,b in product(range(1<<n),repeat=2):
        if (a^b) not in odd:continue
        need(set(cuts[a^b])<=set(cuts[a])|set(cuts[b]),'projected cut')
        many+=1
    def vecs(t):
        deg=[0]*n
        def extend(i,prefix):
            if i==len(edges):
                yield tuple(prefix)
                return
            x,y=edges[i]
            for w in range(t-max(deg[x],deg[y])+1):
                deg[x]+=w;deg[y]+=w;prefix.append(w)
                yield from extend(i+1,prefix)
                prefix.pop();deg[x]-=w;deg[y]-=w
        yield from extend(0,[])
    one=list(vecs(1))
    achievable={(0,)*len(edges)}
    for _ in range(den):
        achievable={tuple(a+b for a,b in zip(p,q)) for p in achievable for q in one}
    # For these orders and denominators we even test decomposition at this denominator.
    total=passed=0
    for weights in vecs(den):
        total+=1
        deficits=[den]*n
        for (a,b),w in zip(edges,weights):deficits[a]-=w;deficits[b]-=w
        good=True
        for U in odd:
            charge=sum(weights[i] for i in cuts[U])+sum(w for x,w in enumerate(deficits) if U>>x&1)
            internal=sum(w for (a,b),w in zip(edges,weights) if (U>>a)&(U>>b)&1)
            need(charge==den*bin(U).count('1')-2*internal,'slack identity')
            good &= charge>=den
        need(good==(weights in achievable),'small matching polytope')
        passed+=good
    return total,passed,many

def fan(vertices,edges):
    near=[set() for _ in vertices]
    for a,b in edges:near[a].add(b);near[b].add(a)
    palette=set(range(max(map(len,near),default=0)+1))
    data=[{} for _ in vertices]
    counts=[0,0,0]
    def write(a,b,i):
        need(a!=b and b not in data[a] and i not in data[a].values()
             and i not in data[b].values(),('bad assignment',a,b,i))
        data[a][b]=i;data[b][a]=i
    def drop(a,b):
        i=data[a].pop(b);need(data[b].pop(a)==i,'two endpoints');return i
    def missing(a):return palette-set(data[a].values())
    for x,v in edges:
        seq=[v]
        while True:
            add=sorted(y for y,i in data[x].items() if i in missing(seq[-1]) and y not in seq)
            if not add:break
            seq.append(add[0])
        w=seq[-1]
        last=len(seq)-1
        if missing(x)&missing(w):
            alpha=min(missing(x)&missing(w))
            counts[0]+=1
        else:
            alpha=min(missing(x));beta=min(missing(w))
            i=next(j for j,y in enumerate(seq) if j and data[x][y]==beta)
            need(beta in missing(seq[i-1]),'fan link')
            def component(v):
                todo=[v];seen={v}
                while todo:
                    u=todo.pop()
                    for y,c in data[u].items():
                        if c in {alpha,beta} and y not in seen:
                            seen.add(y);todo.append(y)
                return seen
            if seq[i-1] not in component(x):
                last=i-1;counts[1]+=1
            else:counts[2]+=1
            switched=component(seq[last])
            need(x not in switched,'component through root')
            move=[(u,y) for u in switched for y,c in data[u].items() if u<y and c in {alpha,beta}]
            new=[(u,y,alpha+beta-drop(u,y)) for u,y in move]
            for e in new:write(*e)
        for j in range(last):
            write(x,seq[j],drop(x,seq[j+1]))
        write(x,seq[last],alpha)
    for x in vertices:
        need(set(data[x])==near[x] and len(set(data[x].values()))==len(near[x]),'missing edge')
    return counts

def main():
    for n,den in ((4,4),(5,3),(6,2)):
        print("polytope",n,den,matching_vectors(n,den))
    rng=Random(319)
    counts=[0]*3;num=0
    for n in (5,6,12,30):
        possible=list(combinations(range(n),2))
        for mask in range((1<<len(possible)) if n<=6 else 200):
            w=mask if n<=6 else rng.getrandbits(len(possible))
            edges=[e for i,e in enumerate(possible) if w>>i&1]
            rng.shuffle(edges)
            counts=[a+b for a,b in zip(counts,fan(range(n),edges))]
            num+=1
    need(min(counts)>0,'exercise fan branches')
    print('fan graphs',num,'insertions by branch',counts)
if __name__=='__main__':main()
