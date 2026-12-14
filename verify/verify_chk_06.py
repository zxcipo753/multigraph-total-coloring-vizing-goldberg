"""Exact two-color balancing on active and inactive pieces."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from fractions import Fraction as Q
from collections import Counter

def need(cond,s):
    if not cond: raise ValueError(s)

def inactive(data):
    # entries are (A_i only,A_j only,B_i only,B_j only)
    a,b,c,d=data
    del1,del2=a-b,c-d
    h=a-c
    j=b-d
    mn=min(abs(del1),abs(del2)) if del1*del2>0 else 0
    choices=0
    for s in range(mn+1):
        for x in range(abs(del1)-mn+1):
            for y in range(abs(del2)-mn+1):
                u=a-(s+x)*(1 if del1>0 else -1)
                v=c-(s+y)*(1 if del2>0 else -1)
                need(min(a,b)<=u<=max(a,b) and min(c,d)<=v<=max(c,d),'escaped counts')
                need(min(h,j)<=u-v<=max(h,j),'difference outside interval')
                need(abs(u-v)+abs(a+b-u-c-d+v)<=abs(h)+abs(j),'increased norm')
                choices+=1
    return choices

def rounding(cols):
    # Perturb a triple of free columns along an explicit kernel vector.
    x=[Q(1,2) for _ in cols]
    def det(a,b): return a[0]*b[1]-a[1]*b[0]
    while True:
        free=[k for k,v in enumerate(x) if 0<v<1]
        if len(free)<=2: break
        i,j,k=free[:3]
        a,b,c=cols[i],cols[j],cols[k]
        vec=[det(b,c),det(c,a),det(a,b)]
        if vec==[0]*3:
            h=next((h for h in range(2) if a[h] or b[h]),None)
            vec=[1,0,0] if h is None else [b[h],-a[h],0]
        pos=(i,j,k)
        step=min(Q((1 if v>0 else 0)-x[l],v) for l,v in zip(pos,vec) if v)
        for l,v in zip(pos,vec):
            x[l]+=v*step
        need(all(0<=t<=1 for t in x),'box')
    for h in range(2):
        need(sum((2*t-1)*c[h] for t,c in zip(x,cols))==0,'kernel')
        dev=sum((2*int(2*t>=1)-1)*c[h] for t,c in zip(x,cols))
        need(abs(dev)<=4,'rounding')
    return [int(2*t>=1) for t in x]

def main():
    n=sum(inactive(v) for v in product(range(10), repeat=4))
    atoms=[(x,y) for x in range(-2,3) for y in range(-2,3) if abs(x)+abs(y)<=2]
    count=0
    for cols in product(atoms,repeat=3):
        rounding(cols)
        count+=1
    for i in range(43):
        rounding([atoms[(i*i+r*r+i*r+2)%len(atoms)] for r in range(21)])
        count+=1
    gain=0
    for h in (80,88,100):
        for a in range(h+1,2*h+5):
            for b in range(h//4+1):
                for z in range(-4,5):
                    u,v=(a+b)//2+z,a+b-(a+b)//2-z
                    p=lambda n:max(0,2*n-h)
                    need(4*(p(a)+p(b)-p(u)-p(v))>=h,'excess accounting')
                    gain+=1
    print("PASS inactive choices, active roundings, excess tests",n,count,gain)
if __name__=='__main__': main()
