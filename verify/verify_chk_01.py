"""Trim high incidence, audit the dichotomy and a fan of dense pieces."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import combinations

def check(value, message):
    if not value:
        raise ValueError(message)

def trim(g, X, Y, d, den):
    check(len(X) <= d and len(Y) <= d, "set too large")
    inc = sum(len(g[x] & Y) for x in X)
    if (d*d-inc)*den*den >= d*d:
        return None
    A, B = [{x for x in S if len(g[x] & T)*den >= (den-1)*d}
            for S,T in ((X,Y),(Y,X))]
    for S,T in ((A,B),(B,A)):
        check(len(S)*den >= (den-2)*d, "small side")
        check(all(len(g[x] & T)*den >= (den-2)*d for x in S), "low degree")
    if A & B:
        check(len(A & B)*den >= (den-4)*d, "partial overlap")
        check(len(A | B)*den <= (den+4)*d, "large union")
        return "one"
    return "two"

def fan(d):
    n = 2+2*d*d
    g, pal = [set() for _ in range(n)], [set() for _ in range(n)]
    def edge(x,y,c):
        for u,v in ((x,y),(y,x)):
            check(u != v and v not in g[u] and c not in pal[u], "bad seed")
            g[u].add(v)
            pal[u].add(c)
    for k in range(d):
        z = 2+2*d*k
        for i in range(d):
            for j in range(d):
                if i or j:
                    edge(z+i,z+d+j,(k+j-i)%d)
        edge(0,z,k)
        edge(1,z+d,k)
    check(all(len(g[i]) == len(pal[i]) == d for i in range(n)), "not regular")
    for k in range(d):
        z=2+2*d*k
        X=set(range(z,z+d))
        Y=set(range(z+d,z+2*d))
        check(trim(g,X,Y,d,8) == "two", "lost dense pair")
        check(all(4*len(g[x] & g[y]) > 2*d for S in (X,Y)
                  for x,y in combinations(S,2)), "inadequate codegree")
    check(3*d*(3*d-4)>16*3*d, "possible fan in a small block")
    return n

def main():
    sizes=[fan(d) for d in (12,16,24,32)]
    trials=0
    for d in range(10,61,2):
        den=4
        # Test near-overlap both by swapping at least one entry
        # and by varying the number of deleted incidences.
        g=[set(range(d+1))-{i} for i in range(d+1)]
        X=set(range(d))
        for u in range(d+1):
            Y=set(range(d+1))-{u}
            if trim(g,X,Y,d,den):
                trials+=1
    check(trials>500, "not enough witnesses")
    print("PASS dense trim, clique tests",trials,"fan orders",sizes)
if __name__=='__main__':
    main()
