"""Exact small tests for the split, empirical halving, discounts and loss recurrences."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter

def need(ok,msg):
    if not ok:raise ArithmeticError(msg)
def edge(a,b):return (min(a,b),max(a,b))

def split_trails(edges,n):
    # Join odd vertices to one temporary vertex. Cut simple cycles from a trail.
    graph=[set() for _ in range(n+1)]
    for u,v in edges:graph[u].add(v);graph[v].add(u)
    odd={i for i in range(n) if len(graph[i])%2}
    for u in odd:graph[u].add(n);graph[n].add(u)
    pieces=[]
    while any(graph):
        i=next(i for i,x in enumerate(graph) if x)
        seen=[i]
        while True:
            h=min(graph[i] if len(seen)==1 else graph[i]-{seen[-2]})
            if h in seen:
                cycle=seen[seen.index(h):]
                for j,v in enumerate(cycle):
                    u=cycle[j-1];graph[u].remove(v);graph[v].remove(u)
                if n in cycle:
                    idx=cycle.index(n)
                    pieces.append((False,cycle[idx+1:]+cycle[:idx]))
                else:pieces.append((True,cycle))
                break
            seen.append(h);i=h
    ends=Counter(v for c,L in pieces if not c for v in (L[0],L[-1]))
    need(ends==Counter(odd),'path ends')
    return pieces

def lines(pieces,cut):
    out=[]
    for cycle,vertices in pieces:
        E=[edge(u,v) for u,v in zip(vertices,vertices[1:])]
        if cycle:
            E.append(edge(vertices[-1],vertices[0]))
            need(len(E)%2==0,'odd alternating cycle')
            if set(E)&cut:
                i=next(j for j,e in enumerate(E) if e in cut)
                E=E[i+1:]+E[:i+1]
        run=[]
        for e in E+[None]:
            if e is None or e in cut:
                if run:out.append((set(run[::2]),set(run[1::2])))
                run=[]
            else:run.append(e)
    return out

def subsets(E):
    return (set(q) for i in range(len(E)+1) for q in combinations(sorted(E),i))

def count_deg(E):
    return Counter(v for e in E for v in e)

def halve():
    full=list(product(range(3),range(3,6)))
    totals=[0]*3
    for old in subsets(full):
        deg=count_deg(old)
        parts=split_trails(old,6)
        totals[0]+=1
        for cut in subsets(old):
            options=lines(parts,cut)
            all_edges=set().union(*(a|b for a,b in options))
            need(all_edges==old-cut,'working edges')
            averages=Counter()
            count=0
            for picks in product(*options):
                child=set().union(*picks)
                c=count_deg(child)
                need(all(2*c[x]<=deg[x]+1 for x in c),'site capacity')
                for i,j in combinations(sorted(child),2):
                    if set(i)&set(j):averages[i,j]+=1
                count+=1
            need(max(averages.values(),default=0)*4<=count,'shared terminal')
            totals[1]+=1;totals[2]+=count
    return totals

def matchings(V):
    if not V:
        yield set()
        return
    v=min(V)
    yield from matchings(V-{v})
    for u in V-{v}:
        for smaller in matchings(V-{u,v}):yield smaller|{edge(v,u)}

def halves():
    V=set(range(5))
    total=cases=coin=0
    for A,B in product(matchings(V),repeat=2):
        total+=1
        parts=split_trails(A^B,5)
        for cut in subsets(A^B):
            options=lines(parts,cut)
            freq=Counter();miss=Counter();num=0
            for picks in product(*options):
                M=(A&B).union(*picks)
                deg=count_deg(M)
                need(max(deg.values(),default=0)<=1,'output matching')
                freq.update(M);miss.update(V-set(deg));num+=1
            for e in A|B:
                need(2*freq[e]==num*((e in A)+(e in B)-(e in cut)),'edge frequency')
            for u in V:
                q=(u not in count_deg(A))+(u not in count_deg(B))+count_deg(cut)[u]
                need(2*miss[u]==num*q,'new misses')
            cases+=1;coin+=num
    return total,cases,coin

def recurrences():
    # 72 k^(23/24) is a supersolution to unit errors s^(2/3) and both multipliers.
    # Clear fractional powers by raising nonnegative quantities to 24.
    tested=slack=0
    for i in range(1,38):
        for k in ((1<<(8*i)),(1<<(8*i+1))+2,(1<<(8*i+8))-2):
            s=1<<i
            need(s**8<=k<(2*s)**8,'batch power')
            # (1-s/k)^(23/24) >= (1-s/k)*(1+s/(24k)).
            need(k*(24*k)**24 >= (k-s)*(24*k+s)**24,'exponent lower bound')
            need((3*s*(k-s))**24>=k**25*s**16,'one-step supersolution')
            tested+=1
            if i<4:continue
            # designated vertices and internal discounted edges at the worst n=k
            l=2*(k//(2*s))
            need(F(k-10,2*s)-1>=F(k,3*s),'designation count')
            need((F(k,3*s)-10)*F(l,2*s)-l>=F(k*l,10*s*s),'double incidences')
            need(k>100*s*s,'discount nonnegative')
            slack+=1
    return tested,slack

if __name__=='__main__':
    print('split graphs, cuts, outcomes',halve())
    print('matching pairs, cuts, outcomes',halves())
    print('recurrences, designated density',recurrences())
