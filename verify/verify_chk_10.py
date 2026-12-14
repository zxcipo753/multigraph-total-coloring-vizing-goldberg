"""Cycle insertion, fresh bipartite helpers and the mixed-cycle exception."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import defaultdict,Counter
from itertools import combinations,product
from math import gcd

def need(ok,m):
    if not ok: raise ValueError(m)

def edge(x,y):
    need(x!=y,"loop")
    return (min(x,y),max(x,y))
def trail(path):
    return [edge(x,y) for x,y in zip(path,path[1:])]
def cycles(word):
    g=defaultdict(list)
    for x,y in word:
        g[x].append(y)
        g[y].append(x)
    need(max([len(t) for t in g.values()]+[0])<=2,'degree too large')
    left=set(g)
    lengths=[]
    while left:
        root=min(left)
        seen={root}
        todo=[root]
        while todo:
            v=todo.pop()
            for w in g[v]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        left-=seen
        if all(len(g[v])==2 for v in seen):
            lengths.append(len(seen))
    return sorted(lengths)
def detour(paths,circles,extra):
    at={c[0]:c for c in circles}
    packed=[[],[]]
    def alt(word):
        for j,e in enumerate(trail(word)):
            packed[j%2].append(e)
    for p in paths:
        q=[]
        for x in p:
            q.append(x)
            if x in at:q.extend(at[x][1:]+[x])
        alt(q)
    for path in extra:alt(path)
    check=sum((trail(p) for p in paths+extra),[])+sum((trail(c+[c[0]]) for c in circles),[])
    need(Counter(check)==Counter(packed[0]+packed[1]) and len(set(check))==len(check),"partition")
    for c in circles:
        orig=set(trail(c+[c[0]]))
        need(all(orig.intersection(f) for f in packed),'unbroken cycle')
    return [cycles(f) for f in packed]

def main():
    tests=0
    mixed=[]
    for n in range(5,18):
        for step in range(2,n-1):
            if gcd(step,n)!=1:continue
            for bit in range(n):
                p=[j*step%n for j in range(n)]
                c=[(bit+j)%n for j in range(n)]
                got=detour([p],[c],[])
                tests+=1
                if any(k%2 for f in got for k in f):
                    mixed.append((n,step,bit,got))
    need(mixed,'missing negative control')
    t=0
    for width in (3,5,7,9):
        for length in (3,5,7,9):
            paths=[[x*width+y for x in range(length)] for y in range(width)]
            circles=[[x*width+y for y in range(width)] for x in range(length)]
            detour(paths,circles,[])
            t+=1
    print('PASS detours, grids, mixed failures, first', tests,t,len(mixed),mixed[0])
if __name__=='__main__': main()
