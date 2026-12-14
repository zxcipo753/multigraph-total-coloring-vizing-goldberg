"""Exact directed short weights at interrupted five-edge walks and entry margins."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random

def need(a,b):
    if not a:raise ArithmeticError(b)
def example(m,d,group,nmark):
    rng=Random(37*m+d+nmark)
    if group=='xor':
        G=rng.sample(range(1,m),d)
        T=[[x^a for a in G] for x in range(m)]
    else:
        G=rng.sample(range(m-1),d)
        T=[]
        for x in range(m):
            row=[]
            for a in G:
                diff=(a-x)%(m-1)
                row.append((a*(m//2))%(m-1) if x==m-1 else m-1 if diff==x else diff)
            T.append(row)
    need(all(len(set(row))==d and all(T[y][i]==x for i,y in enumerate(row)) for x,row in enumerate(T)),'factor')
    # J deliberately independent of K.
    J=[set() for _ in T]
    for x,y in combinations(range(m),2):
        if len(J[x])<d and len(J[y])<d and rng.randrange(m)<d:
            J[x].add(y);J[y].add(x)
    N=[set(row) for row in T]
    X=set()
    edges=[(x,y,i) for x in range(m) for i,y in enumerate(T[x]) if x<y]
    rng.shuffle(edges)
    for x,y,i in edges:
        if {x,y}&X:continue
        X|={x,y};T[x][i]=T[y][i]=None
        if len(X)>=2*nmark:break
    free=set(range(m))-X
    deg=max(len(s&X) for s in N)
    # In units s/(2 d^3), start with r/s = 100 for this test.
    base=200*d*d
    short={(x,y):base for x in free for y in N[x]&free}
    B=Counter();Z=Counter();bonus=Counter();stops=Counter();terminal=Counter()
    pattern=Counter();trunc=0;chords=0;repeats=0
    def follow(x,i,j,k):
        p=[x]
        for h in (i,j,i,k,i):
            p.append(T[p[-1]][h])
            if p[-1] in X:break
        return p
    for x in sorted(free):
        for i,j,k in product(range(d),repeat=3):
            p=follow(x,i,j,k)
            if p[-1] in X:
                stops[x]+=1;terminal[p[-2]]+=1;pattern[len(p)-1]+=1
                for a,b in zip(p[:-2],p[1:-1]):
                    short[a,b]+=1;short[b,a]-=1
                if len(set(p))!=len(p):trunc+=1
                continue
            if len({i,j,k})!=3 or len(set(p))!=6:repeats+=1;continue
            if p[-1] in J[x]:chords+=1;continue
            bonus[x]+=1
            for a,b in zip(p[1::2],p[::2]):
                B[a]+=2;Z[b]+=2;short[a,b]-=2
            B[x]+=2
    for (x,y),w in short.items():
        need(abs(w-base)<=20*d*d and w>0,'short change bounds')
        B[x]+=w;Z[y]+=w
    for x in free:
        raw=base*len(N[x]&free)
        need(B[x]==raw+2*bonus[x]+stops[x]-terminal[x],'pins at exact site')
        need(Z[x]==raw-stops[x]+terminal[x],'heads at exact site')
        need(terminal[x]<=5*deg*d*d,'terminal bound')
    count=compatible=0
    for x in range(m):
        for i,w in enumerate(T[x]):
            if w is None or w in X:continue
            # Simulate additional ineligibility via short pins rejected at sets of labels.
            A=[(y,T[y][i]) for y in J[x]&free if T[y][i] not in X and (y+i)%7]
            D=[(y,w) for y in N[w]&free if (y+T[y].index(w))%7]
            need(set(A).isdisjoint(D),'distinct families')
            def hit(a,b):
                return (set(a).isdisjoint(b) and
                        (b[0] not in J[a[0]] or T[a[0]].index(a[1])!=T[b[0]].index(b[1])))
            h=sum(hit(a,b) for a in A for b in D)
            k=sum(hit(a,b) for a,b in combinations(A,2))
            S={a for a,b in A}
            loss=sum(len(J[z]&S) for z in S)
            need(h>=len(A)*len(D)-4*d,'cross')
            need(2*k>=len(A)**2-loss-2*d,'within')
            count+=1;compatible+=h+k
    need(min(pattern.values()) and set(pattern)==set(range(1,6)) and trunc>0,'stopped prefix')
    need(min(bonus.values())>0 and chords>0,'test variety')
    return sum(bonus.values()),sum(stops.values()),trunc,repeats,chords,count,compatible

def rational():
    n=0
    for delta in [Q(1,2**k) for k in range(0,18)]+[Q(1,16*10**k) for k in (24,48,96)]:
        r=delta**2/10**8;s=delta*r*r/1000;A=1+100*r;g=delta*s/100
        H=1-2*r+(1+delta/4)*r*r
        C=1-2*r+(1+delta/8)*r*r
        K=H-g/2;rho=g/10;lam=1-g/4
        need((1-rho)*K>C and lam*K>H-g,'main parts')
        need((6*(2*r+26*s)+4*(r+14*s))<50*r and A*(1-50*A*r)>1,'thinning')
        need(210*r**3<delta*s/100 and 30*s+50*r*s+(3*A*r)**3/6<delta*r*r/20,'scalars')
        cond=1-2*r+20*s+A*A*(r+10*s)**2
        need(cond<C-2*g,'columns')
        for z in range(65):
            y=Q(z,64)
            R=1-(1+y)*r-30*s+(y+(y*y-1+delta)/2)*r*r-50*r*s-(3*A*r)**3/6
            BF=A*A*(r+14*s)*(y*r+14*s)
            DF=y*(r-10*s)**2-A**3*(r+10*s)**3/2
            diff=delta*s/2-BF+DF
            need(R>H+2*g and diff>4*g,'conditional bounds')
            need(BF-y*r*r<202*r**3,'pair coefficient')
            n+=1
    return n

if __name__=='__main__':
    for args in ((16,6,'xor',1),(18,9,'cyclic',2),(32,13,'xor',3),(44,17,'cyclic',4)):
        print(args,'full, stopped, repeat-stop, other repeats, chords, tests, good pairs',example(*args))
    print('rational margins',rational())
