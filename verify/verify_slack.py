"""Exact scalar margins and finite activation laws in Sections 4–8."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from fractions import Fraction as Q
from itertools import combinations, product
from graph_checks import check,require


def constants():
    # log(d) stages have not been simulated. This checks the limiting
    # deterministic margins, using upper bounds on e, M and bin rounding.
    count=0
    for k in (4,6,10,16,26,40):
        # Powers of 2 make all quota scales here exact integers.
        u=Q(1,2**(4*k))
        t,b,c=u**24,u**3,u**6
        delta=t*t/4
        a=delta**2/10**18
        p=delta*a*a/10**5
        A=1+100*a
        H=1-2*a+(1+delta/4)*a*a
        C=1-2*a+(1+delta/8)*a*a
        R=H-Q(144,100)*p
        lam=1-p/100
        rho=p/300
        m0=(1-lam)*rho/8
        eta=m0*u**20
        alpha=eta/100
        # ceil(log_2(1/alpha)) is less than the denominator bit length.
        M=4+4*alpha.denominator.bit_length()
        L=2**k
        erasure=Q(4,c)*Q(1,2**min(L,100000))
        if L>20*M and erasure<p/10**7:
            count+=1
            require(2**min(L,100000)>c.denominator*10**8)
            require(L>10*3*M)
            require(3*(2**4)>10)
        require(2*t/(1-b)<3*t and 2*t<b and u**9<c/2)
        require(2*delta*u**9/c+delta<t*t)
        require(4*L*(2*u**21+4*c)+8*c < u**5)
        require(A*(1-5*A*a)>1 and A*A-1<201*a)
        require(203*a**3<p/10**5 and H-C==12500*p)
        require(1-2*a+A*A*a*a<C-2*p)
        require(H > Q(9999,10000))
        require(H-Q(148,100)*p<lam*R)
        require(R*(1-rho-p/10**8)>C)
        require(p*(1000*p+3*a)<p/10000)
        require((H+p/10000)*(1-p/2)*(1-Q(999,1000)*p)+p/10000 < H-Q(149,100)*p)
        require((1-lam)*(H-Q(142,100)*p)*rho/2>m0*2)
        require(9*eta/m0< Q(1,8))
        require(12*3*eta*10/(m0*u**10)<Q(1,4))
        require(4*u**21<u**10/4)
        # Step-7 estimates with B >= 10^5 M^2 / ((1-lambda)^2 eta).
        require(9*eta/10**5<eta/4)
        require(alpha+alpha*alpha/16+3*alpha/16<eta/4)
        require(48*4*u**21/b < Q(1,10**6))
        require(Q(8,1)*(2*10**4*u**21+c)/b<Q(1,2)-c)
        require(2*Q(11,10**5)/Q(9,10)+4*b*4/Q(9,10)**2<Q(1,10))
        require(2*6*b/Q(9,10)+4*b*4/Q(9,10)**2<Q(1,10))
        for y in (Q(0),Q(1,2),1-delta,1-delta/4,Q(1)):
            bound=1-(1+y)*a+(y+(y*y-1+delta)/2)*a*a-(2*A*a)**3/6
            require(bound>H+2*p)
    require(count>0)
    return count


def losses():
    trials=0
    # t_i = number of eligible neighbors missing i. Verify the split
    # inequality and the extra cost paid at t_i=0 exactly.
    for size in range(1,7):
        for v in product(range(5),repeat=size):
            if sum(v)>size or sum(t*t for t in v)>4*size:
                continue
            if 10*sum(v)>=9*size:
                require(400*sum(x!=0 for x in v)>=81*size)
            require(5*(2*sum(v)+v.count(0))<=14*size)
            trials+=1
    return trials


def model(E,lab,n,q,sites,extra):
    # An option is (tail, head, name). None marks a private source.
    check(n,E,lab,q)
    adj=[set() for _ in sites]
    opts=[]
    for i,(x,y) in enumerate(E):
        for a,b in ((x,y),(y,x)):
            if a in sites:
                opts.append((a,b,lab[i]))
                if b in sites: adj[a].add(b)
    for a,b in extra:
        adj[a].add(b);adj[b].add(a)
    real=len(opts)
    require(all(sum(x==v for x,_,_ in opts)==q-1 for v in sites))
    for v in range(n):
        if any(y==v for _,y,_ in opts):
            opts.extend([(None,v,None)]*(q-sum(y==v for _,y,_ in opts)))
    conflict=[set() for _ in opts]
    for a,b in combinations(range(len(opts)),2):
        x,y,i=opts[a];u,v,j=opts[b]
        if (y==v or (x is not None and x in (u,v)) or y==u or
                (x is not None and u is not None and i==j and u in adj[x])):
            conflict[a].add(b)
            conflict[b].add(a)
    require(max(map(len,conflict))<=5*q)
    a=Q(1,3000);A=1+100*a
    activate=A*a/q
    for s in conflict:
        require(activate*(1-activate)**len(s)>=a/q)
    cache={}
    def joint(I):
        if I in cache: return cache[I]
        if any(conflict[i].intersection(I) for i in I):
            ans=Q(0)
        else:
            union=set().union(*(conflict[i] for i in I))
            # All members activate and their combined conflict set is
            # inactive. Private thinning fixes the one-option marginals.
            ans=activate**len(I)*(1-activate)**len(union)
            for i in I:
                ans*=a/q/(activate*(1-activate)**len(conflict[i]))
            require((a/q)**len(I)<=ans<=activate**len(I))
        cache[I]=ans
        return ans
    def avoid(I):
        val=Q(1)
        for k in range(1,len(I)+1):
            val+=(-1)**k*sum(joint(frozenset(X)) for X in combinations(sorted(I),k))
        return val
    mu=max(sum(set(e)=={x,y} for e in E) for x,y in E)
    results=0
    for x,w,i in opts[:real]:
        B={j for j,(s,_,_) in enumerate(opts) if s==x}
        Z={j for j,(_,t,_) in enumerate(opts) if t==w}
        F={j for j,(s,_,c) in enumerate(opts) if s in adj[x] and c==i}
        require(len(B)==q-1 and len(Z)==q and not F&Z and not F&B and len(B&Z)<=mu)
        num=sum(j not in conflict[k] for k in F for j in Z)
        require(num>=len(F)*q-(2*mu+2)*q)
        sf={opts[z][0] for z in F}
        nf=sum(v in adj[u] for u,v in combinations(sf,2))
        good=sum(j not in conflict[k] for j,k in combinations(F,2))
        require(2*good>=len(F)**2-2*nf-2*q)
        R=avoid(F|Z); S=avoid(F|B); C=avoid(B|Z)
        require(R>=1-(len(F)+q)*a/q+(good+num)*(a/q)**2-(2*A*a)**3/6)
        require(C<=1-2*a+(1+mu)*a/q+A*A*a*a)
        require(S-R<=a/q+len(F)*q*(A*a/q)**2-num*(a/q)**2+(A*a)**3/2)
        results+=1
    return results,len(cache)


def examples():
    tests=[]
    # A double edge with an extra contact at each end.
    tests.append(model([(0,1),(0,1),(0,2),(1,3)],[0,1,2,2],4,4,range(2),[]))
    # A doubled 5-cycle with two additional vertex constraints.
    E=[];lab=[]
    for i in range(5):
        E.extend([(i,(i+1)%5),((i+2)%5,(i+3)%5)])
        lab.extend([i,i])
    tests.append(model(E,lab,5,5,range(5),[(0,2),(1,3)]))
    # A bipartite multigraph and a nearly saturated clique with private heads.
    E=[(i,j+2) for i in range(2) for j in range(2)]*2
    tests.append(model(E,[0,1,1,0,2,3,3,2],4,5,range(4),[]))
    E=list(combinations(range(5),2))
    tests.append(model(E,[(i+j)%5 for i,j in E],5,5,range(5),[]))
    return tests


if __name__=="__main__":
    print("scalar scales with tail constants",constants())
    print("loss vectors",losses())
    print("entries and exact joint events",examples())
