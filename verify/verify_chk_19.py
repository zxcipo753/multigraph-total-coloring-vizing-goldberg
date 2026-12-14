"""Exact local brace checks including coincident interior vertices."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from itertools import product,combinations,permutations
from random import Random

def need(x,m):
    if not x:raise ValueError(m)

def run(P,Q,rectangles,marks):
    # Tagged edge changes on abstract vertices:
    # x,y=0,1; u,v=2,3; p,mate from arm 0,1; w,t,r from private labels.
    B=-1
    old={};new={};incoming={};outgoing={}
    def put(x,y,c,b):
        edge=tuple(sorted((x,y)))
        need(x!=y and edge not in old,('reuse',x,y,c,b,P,Q))
        old[edge]=c;new[edge]=b
        for v in edge:
            into=incoming.setdefault(v,[])
            away=outgoing.setdefault(v,[])
            if c!=B:need(c not in into,'old conflict')
            if b!=B:need(b not in away,('new conflict',v,b,away))
            into.append(c)
            away.append(b)
    put(0,1,B,0)
    for side,p in enumerate((P,Q)):
        u=side+2;t=11+4*side;w=t+1
        r=w if rectangles[side] else t+2
        a=side+1;j=3+side
        put(side,u,0,a)
        put(u,p,a,j)
        put(u,w,j,B)
        put(p,t,j,a)
        put(t,r,a,j if w==r else B)
    for v,ls in incoming.items():
        before=set(ls)-{B}
        after=set(outgoing[v])-{B}
        need(outgoing[v].count(B)<=1,'not a matching')
        expected={v+1} if v in (0,1) else set()
        need(after-before==expected,'extra labels')
        diff=before-after
        if B in outgoing[v]:
            need(len(diff)==1,'blank missing incidence')
        else:need(not diff,'unforced loss')
    for side in range(2):
        t=11+4*side;u=2+side;w=t+1
        need(set(incoming[u])-set(outgoing[u])=={0},'mate')
        if rectangles[side]:
            need(set(incoming[w])-set(outgoing[w])=={1+side},'square exit')
        else:
            need(set(incoming[t+2])-set(outgoing[t+2])=={1+side},'terminal')
    F={u for e,b in new.items() if b==B for u in e}
    need(len(F)==8-2*sum(rectangles),'output size')
    # Remaining old supports, and a primary edge only at a terminal.
    colored={i:set() for i in incoming}
    for i in incoming:
        for c in range(5):
            if c in incoming[i] or (i in (0,1) and c==i+1):continue
            colored[i].add(c)
    A=10;B1=11
    for h in marks:
        need(not rectangles[h],'mark w')
        r=13+4*h
        colored[r].add(A)
    for e,b in new.items():
        for v in e:
            c=b if b!=-1 else B1
            need(c not in colored[v],'extension conflict')
            colored[v].add(c)
    return len(F)

def abstract():
    counts=Counter()
    for P,Q in ((4,5),(4,4),(3,5),(4,2)):
        for rect in product(range(2),repeat=2):
            for use in product(range(2),repeat=2):
                if any(a and b for a,b in zip(rect,use)):continue
                k=run(P,Q,rect,[i for i,a in enumerate(use) if a])
                counts[(k,sum(use))]+=1
    failed=0
    try:run(3,2,(0,0),())
    except ValueError:failed+=1
    need(failed==1,'illegal simultaneous crossing')
    return sorted(counts.items())

def seed(m,trans):
    if trans:return [[x^c for c in range(1,m)] for x in range(m)]
    return [[(c*(m//2))%(m-1) if x==m-1 else m-1 if (c-x)%(m-1)==x else (c-x)%(m-1)
             for c in range(m-1)] for x in range(m)]

def actual(m,trans):
    T=seed(m,trans)
    rng=Random(m+int(trans))
    count=0; rectangles=0
    for _ in range(4200):
        x,y=rng.sample(range(m),2)
        a,b,k,j,l=rng.sample(range(m-1),5)
        extra={x,y,T[x][a],T[y][b]}
        if len(extra)!=4 or T[x][k]==y:continue
        u=T[x][k];v=T[y][k];p=T[u][a];q=T[v][b]
        if len({x,y,u,v,p,q}|extra)<8:continue
        used={u,v,p,q}|extra
        plan=[(x,y,-1,k),(x,u,k,a),(y,v,k,b)]
        hits=0
        def branch(u,p,a,j):
            w=T[u][j];t=T[p][j];r=T[t][a]
            if len({w,t,r})!=3 and w!=r:return None
            if {w,t,r}&used:return None
            used.update((w,t,r))
            plan.extend(((u,p,a,j),(u,w,j,-1),(p,t,j,a),(t,r,a,j if r==w else -1)))
            return int(w==r)
        left=branch(u,p,a,j)
        if left is None:continue
        h=branch(v,q,b,l)
        if h is None:continue
        changed={tuple(sorted((i,j))):c for i,j,o,c in plan}
        need(len(changed)==len(plan),'physical')
        # The new input xy is the original edge with its former color removed.
        for i,j,o,c in plan:
            if o>=0:need(T[i][o]==j,'not present')
        for z in used:
            at=[]
            for old,t in enumerate(T[z]):
                if {z,t} in ({x,T[x][a]},{y,T[y][b]}):continue
                e=tuple(sorted((z,t)))
                at.append(changed.get(e,old))
            need(len(set(at))==len(at),('complete check',z))
        count+=1;rectangles+=left+h
    need(count>=40,'insufficient')
    return count,rectangles

if __name__=='__main__':
    print('PASS abstract output sizes and marked terminals',abstract())
    cases=[actual(32,True),actual(64,True),actual(34,False),actual(64,False)]
    need(2*cases[0][0]==cases[0][1] and 0<cases[2][1]<cases[2][0],'square coverage')
    print('PASS actual switches and rectangular exits',cases)
