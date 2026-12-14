"""Check the two intercalates making an isolated triangle removable."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from itertools import product
from collections import Counter

def need(ok,msg):
    if not ok:
        raise ValueError(msg)

def elem(a,b,n):
    i,r=a
    j,c=b
    return (i^j,(-1)**i*(c-r)%n)
def swaps(n,R,C,S,x):
    # coordinates outside the normalized locus
    i,r=R
    j,c=C
    k,t=S
    C0=(i^k,(r+(-1)**i*t)%n)
    R0=(j^k,(c-(-1)**(j^k)*t)%n)
    S0=elem(R,C,n)
    C1=(1^i^k,x)
    R1=(1^j^k,(x-(-1)**(1^j^k)*S0[1])%n)
    R2=(1^i,(C0[1]+C1[1]-r)%n)
    C3=(1^j,(R0[1]+R1[1]-c)%n)
    def l(a,b):
        return (a,b,elem(a,b,n))
    s2=elem(R,C1,n)
    s3=elem(R1,C,n)
    before=[l(R,C),l(R1,C1)]
    after=[(R,C,S),(R1,C,S0),(R,C1,S0),(R1,C1,S)]
    for (a,b,d,e,w) in [(R,R2,C0,C1,s2),(R0,R1,C,C3,s3)]:
        before.extend(l(u,v) for u,v in product([a,b],[d,e]))
        after.extend([(a,d,w),(b,e,w),((b,d,S) if a==R else (a,e,S))])
    return before,after

def verify(b,a):
    for i in range(3):
        p,q=(i+1)%3,(i+2)%3
        first=Counter((t[p],t[q]) for t in b)
        second=Counter((t[p],t[q]) for t in a)
        if first!=second or len(first)!=len(b):
            return False
    return True

if __name__=='__main__':
    counts=[0,0,0]
    for n in (5,6,7,8,9,10,11,12):
        pts=list(product(range(2), range(n)))
        for r,c,s in product(pts,repeat=3):
            if elem(r,c,n)==s:
                continue
            bad=sum(1 for x in range(n) if not verify(*swaps(n,r,c,s,x)))
            counts[0]+=1
            counts[1]+=n
            counts[2]=max(counts[2],bad)
            need(bad<=4,'too many unusable parameters')
    print("PASS two-intercalate triangles, parameters, max bad",counts)
