"""Explicit optimal witnesses, plus small independent searches."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from graph_checks import check, color, density, expect_bad, graph, pairs, require


def verify():
    triangles = cycles = complete = 0
    copies = 0
    for a,b,c in product(range(1,13), repeat=3):
        E = graph(3, (a,b,c))
        k = a + b + c
        check(3, E, list(range(k)), k, [a+b, a, 0])
        require(density(3,E) == k)
        copies += k
        triangles += 1
    for n in range(3,26,2):
        for m in (1,2,3,5,8,11,32,97):
            E = pairs(n) * m
            k = n*m
            ec = [a*n+(x+y)%n for a in range(m) for x,y in pairs(n)]
            vc = [2*x%n for x in range(n)]
            check(n,E,ec,k,vc)
            require(2*len(E) == k*(n-1))
            bad = list(vc)
            bad[1] = bad[0]
            expect_bad(lambda:check(n,E,ec,k,bad))
            if m >= 2:
                badedge = list(ec)
                badedge[len(pairs(n))] = badedge[0]
                expect_bad(lambda:check(n,E,badedge,k,vc))
            complete += 1
            copies += len(E)
    base = [(i, (i+1)%5) for i in range(5)]
    for m in range(1,102):
        E,ec = [],[]
        for j in range(m//2):
            for i in range(5):
                E.extend([base[i],base[(i+2)%5]])
                ec.extend([5*j+i]*2)
        if m % 2:
            E.extend(base)
            ec.extend(5*(m//2)+i for i in (0,1,0,1,2))
        k = (5*m+1)//2
        require(density(5,E)==k and all(E.count(e)==m for e in base))
        if m > 1:
            check(5,E,ec,k,[(x+1)%5 for x in range(5)])
        else:
            require(color(5,E,3,True) is None)
            require(color(5,E,4,True) is not None)
        cycles += 1
        copies += len(E)
    mixed=0
    for w in product(range(1,5),repeat=5):
        E = [e for e,a in zip(base,w) for _ in range(a)]
        D = max(w[i]+w[i-1] for i in range(5))
        k = max(D,density(5,E))
        require(color(5,E,k) is not None)
        require(color(5,E,max(D+2,k+1),True) is not None)
        mixed+=1
    return {"triangles":triangles,"odd_cliques":complete,"uniform_C5":cycles,
            "nonuniform_C5":mixed,"explicit_edge_copies":copies}


if __name__=="__main__":
    print(verify())
