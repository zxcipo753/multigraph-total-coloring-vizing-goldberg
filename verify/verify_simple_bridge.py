"""Independent finite bridge checks for the simple case of the large-degree proof."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from graph_checks import check, require


def parameters():
    count=0
    for power in (1,3,7,22,90):
        u=F(1,10**power)
        delta=u**48/16
        r=delta**2/10**8
        s=delta*r*r/1000
        g=delta*s/100
        A=1+100*r
        H=1-2*r+(1+delta/4)*r*r
        C=1-2*r+(1+delta/8)*r*r
        require(A*(1-50*A*r)>1 and A**2-1<201*r)
        require(A*A*(r+14*s)**2-r*r<202*r**3)
        require(210*r**3<g and 30*s+50*r*s+(3*A*r)**3/6<delta*r*r/20)
        require(1-2*r+20*s+A*A*(r+10*s)**2<C-2*g)
        K=H-g/2
        lam=1-g/4
        require((1-g/10)*K>C and lam*K>H-g)
        for y in (F(0),F(1,5),F(1,2),F(4,5),F(1)):
            R=1-(1+y)*r-30*s+(y+(y*y-1+delta)/2)*r*r-50*r*s-(3*A*r)**3/6
            require(R>H+2*g)
            saving=delta*s/2-A*A*(r+14*s)*(y*r+14*s)+y*(r-10*s)**2-A**3*(r+10*s)**3/2
            require(saving>4*g)
            count+=1
    return count


def words(p,d,U):
    n=2*p
    shifts=[(a*a+a)%p for a in range(d)]
    require(len(set(shifts))==d)
    J=[set() for _ in range(n)]
    E=[];ec=[]
    T=[[None]*n for _ in range(d)]
    for i,b in enumerate(shifts):
        for x in range(p):
            y=(x+b)%p+p
            E.append((x,y));ec.append(i)
            T[i][x]=y;T[i][y]=x
            J[x].add(y);J[y].add(x)
    check(n,E,ec,d)
    free=set(range(n))-U
    # Use the common denominator 2d^3/s for weight differences.
    short={(x,y):0 for x in free for y in J[x]&free}
    prefix=Counter();out=Counter();integers=Counter()
    pins=Counter();heads=Counter()
    raw=Counter();bad=Counter()
    for x in sorted(free):
        for i,j,k in product(range(d),repeat=3):
            path=[x]
            for a in (i,j,i,k,i):
                path.append(T[a][path[-1]])
                if path[-1] in U:
                    break
            if path[-1] in U:
                out[path[-2]]+=1
                prefix[x]+=1
                for z,w in zip(path[:-2],path[1:-1]):
                    short[z,w]+=1
                    short[w,z]-=1
                    raw[z,w]+=1;raw[w,z]+=1
                integers["stopped"]+=1
                continue
            if len(set(path))!=6 or len({i,j,k})!=3:
                bad[x]+=1
                continue
            if path[-1] in J[x]:
                integers["chords"]+=1
                continue
            integers["long"]+=1
            for h in (1,3,5):
                z,w=path[h],path[h-1]
                short[z,w]-=2
                raw[z,w]+=2
                pins[z]+=2
                heads[w]+=2
            pins[x]+=2
            prefix[x]+=2
            # Full edge and conflict check of one candidate with temporary
            # disjoint stars at positions 01,23,45.
            new=[d,i,d,i,d]
            named={path[0]:i,path[1]:j,path[3]:k,path[5]:i}
            for h,v in enumerate(path):
                L={ec0 for ec0 in range(d)}
                if h:
                    L.remove((i,j,i,k,i)[h-1])
                if h<5:
                    L.remove((i,j,i,k,i)[h])
                for color in new[max(0,h-1):min(h+1,5)]:
                    require(color not in L)
                    L.add(color)
                require(named.get(v,-1) not in L)
                if v in named:
                    require(all(named.get(y)!=named[v] for y in J[v]))
    require(max(raw.values(),default=0)<=20*d*d)
    for (x,y),dv in short.items():
        pins[x]+=dv
        heads[y]+=dv
    for x in free:
        require(pins[x]==prefix[x]-out[x])
        require(heads[x]<=out[x])
        require(out[x]<=5*d*d*len(J[x]&U))
        require(bad[x]<=20*d*d)
    return integers


def compositions(m,q):
    if q==1:
        yield (m,)
        return
    for x in range(m+1):
        for rest in compositions(m-x,q-1):
            yield (x,)+rest


def shore_counts():
    # h is availability on A minus availability on B, f the corresponding
    # difference after assigning names to vertices but before deletion.
    # Disjointness makes each signed vertex difference unambiguous.
    checked=feasible=tight=skew=0
    for q in (3,4):
        disps=defaultdict(list)
        for row in product(range(-2,3),repeat=q):
            disps[sum(row)].append(row)
        for n in range(1,6):
            for m in range(1,6):
                left=list(compositions(n,q));right=list(compositions(m,q))
                require(len(left)==comb(n+q-1,q-1))
                for a,b in product(left,right):
                    if any(x*y for x,y in zip(a,b)):
                        continue
                    for h in disps[2*(n-m)]:
                        A=sum(max(0,z) for z in h)
                        B=sum(max(0,-z) for z in h)
                        saved=sum(min(x,max(0,z))+min(y,max(0,-z))
                                  for x,y,z in zip(a,b,h))
                        t=[z-x+y for x,y,z in zip(a,b,h)]
                        plus=sum(max(0,z) for z in t)
                        minus=sum(max(0,-z) for z in t)
                        require(sum(map(abs,t))==A+B+n+m-2*saved)
                        require(sum(t)==n-m and (A+B)%2==0)
                        require(n-plus==m-minus==saved-(A+B)//2)
                        require((n>=plus and m>=minus)==(2*saved>=A+B))
                        if 2*saved>=A+B:
                            feasible+=1
                            z=n-plus
                            require(0<=z<=(A+B)//2)
                            if z<=q:
                                extra=[int(i<z) for i in range(q)]
                                da=[max(0,t0)+x for t0,x in zip(t,extra)]
                                db=[max(0,-t0)+x for t0,x in zip(t,extra)]
                                require(sum(da)==n and sum(db)==m)
                                require(all(x-y==a0 for x,y,a0 in zip(da,db,t)))
                            tight+=int(2*saved==A+B and saved>0)
                            skew+=int(m!=n)
                        checked+=1
    require(tight and skew)
    return checked,feasible,tight,skew


def squared():
    count=0
    for a,b,c,d in product(range(8),repeat=4):
        if a and b and ((a-1)**2+(b-1)**2+(c+1)**2+(d+1)**2>=a*a+b*b+c*c+d*d):
            require(a+b<=c+d+2)
            require(max(a,b)<=2*max(c,d)+4)
            count+=1
        if a>=2 and (a-2)**2+(c+2)**2>=a*a+c*c:
            require(a<=c+2)
            count+=1
    return count


if __name__=="__main__":
    obs=Counter()
    for p,d in [(13,5),(19,7),(23,8)]:
        for U in (set(),{0},{0,1,p,p+2},set(range(3,p,4))):
            obs+=words(p,d,U)
    require(min(obs[k] for k in ("long","chords","stopped"))>0)
    print("weights",parameters(),"five-edge walks",dict(obs),flush=True)
    print("shore cases",shore_counts(),"quadratic comparisons",squared())
