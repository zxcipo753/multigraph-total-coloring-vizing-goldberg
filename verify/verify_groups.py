"""Dense-group extraction, missing pairs, assignment, and parity slots."""

import pathlib
import sys

# Isolated Python omits the script directory from the module search path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from fractions import Fraction as F
from itertools import combinations,permutations,product
from random import Random
from collections import Counter
from functools import lru_cache
from graph_checks import check,require,expect_bad


def match(adj,n):
    target={}
    def dfs(x,seen):
        for y in sorted(adj[x]):
            if y in seen:
                continue
            seen.add(y)
            if y not in target or dfs(target[y],seen):
                target[y]=x
                return True
        return False
    for x in sorted(range(n),key=lambda i:len(adj[i])):
        if not dfs(x,set()):
            return None
    return {x:y for y,x in target.items()}


def extract():
    # Downscaled thresholds exercise nonempty trimming and enlargement,
    # using regular complete-minus-matching and isolated exterior voters.
    runs=0
    for q in range(100,501,40):
        base=set(range(q))
        adj=[set() for _ in range(q+12)]
        for x,y in combinations(range(q-1),2):
            adj[x].add(y); adj[y].add(x)
        for x in range(q-1):
            y=q if x<9*q//10 else q+1
            adj[x].add(y); adj[y].add(x)
        for x in range(q//20):
            adj[x].add(q+2);adj[q+2].add(x)
        d=max(map(len,adj))
        require(d<=q)
        t=F(1,4);b=F(1,3)
        require(sum(len(adj[x]&base) for x in base)>(1-t*t)*q*q)
        A={x for x in base if len(adj[x]&base)>=(1-t)*q}
        require(len(A)>=(1-2*t)*q)
        require(all(len(adj[x]&A)>=(1-2*t)*q for x in A))
        earlier=set(A)
        A.update({x for x in range(len(adj)) if len(adj[x]&earlier)>=(1-b)*q})
        require(A-earlier=={q})
        require(len(A-earlier)<=2*t*q/(1-b))
        require(all(q-len(adj[x]&A)<=b*q for x in A))
        require(all(len(adj[x]&A)<=(1-b/2)*q for x in set(range(len(adj)))-A))
        runs+=1
    return runs


def complements():
    cases=0
    for n in range(1,7):
        edges=list(combinations(range(n),2))
        for flags in product(range(2),repeat=len(edges)):
            adj=[set() for _ in range(n)]
            for f,(x,y) in zip(flags,edges):
                if f:
                    adj[x].add(y)
                    adj[y].add(x)
            @lru_cache(None)
            def nu(S):
                if not S:
                    return 0
                x=min(S)
                return max([nu(S-{x})]+[1+nu(S-{x,y}) for y in adj[x]&S])
            require(nu(frozenset(range(n)))>=min(min(map(len,adj)),n//2))
            cases+=1
    return cases


def parity():
    cases=0
    for n in range(2,102):
        for q in range(max(2,(n+1)//2),2*n+1):
            for old in range(q+1):
                if old%2: # Every row has degree plus two, total even.
                    continue
                if n<q:
                    h=abs(n-old)
                else:
                    # A pair of equal assigned names toggles no parities.
                    singles=2*q-n
                    hit=min(old,singles)
                    h=old+singles-2*hit
                require(h<=n and (n-h)%2==0 and (n-h)//2<=q)
                cases+=1
    return cases


def assignments():
    rng=Random(445)
    trials=0
    multiplicities=Counter()
    for q in (36,54,72,96,110):
        for n in range(q-3,q+4):
            for _ in range(4):
                nonedges={(2*i,2*i+1) for i in range(max(0,n-q))}
                # Make a near-complete simple graph with one or four
                # consecutive edge factors missing, to permit q near n.
                for x in range(n):
                    for j in range(1,4):
                        nonedges.add(tuple(sorted((x,(x+j)%n))))
                H=[e for e in combinations(range(n),2) if e not in nonedges]
                deg=[sum(x in e for e in H) for x in range(n)]
                pal=[]
                for x in range(n):
                    forbid={(x+j)%q for j in range(q-deg[x]-2)}
                    pal.append(set(range(q))-forbid)
                pairs=[[2*i,2*i+1] for i in range(max(0,n-q))]
                units=pairs+[[x] for x in range(2*len(pairs),n)]
                support=[sum(i in row for row in pal) for i in range(q)]
                labs=sorted(range(q),key=lambda i:(support[i]%2==0,i))[:len(units)]
                avail=[{j for j,c in enumerate(labs) if all(c in pal[x] for x in A)}
                       for A in units]
                assign=match(avail,len(units))
                require(assign is not None)
                name=[None]*n
                for u,j in assign.items():
                    for x in units[u]:
                        name[x]=labs[j]
                        pal[x].remove(name[x])
                require(all(name[x]!=name[y] for x,y in H))
                odd=[i for i in range(q) if sum(i in row for row in pal)%2]
                require(len(odd)<=n and len(odd)%2==n%2)
                slots=odd[:]
                for c in rng.sample(range(q),(n-len(odd))//2):
                    slots.extend([c,c])
                multiplicities.update(Counter(slots).values())
                row=match([{x for x,L in enumerate(pal) if c in L} for c in slots],n)
                require(row is not None)
                for j,x in row.items():
                    pal[x].remove(slots[j])
                require([len(P) for P in pal]==deg)
                require(all(sum(c in L for L in pal)%2==0 for c in range(q)))
                trials+=1
    require(3 in multiplicities)
    return trials,sorted(multiplicities.items())


def permutation_force():
    n=6
    count=0
    # The switching used to condition on one pair preserves every realized
    # input/output-disjoint prescribed pair and has constant preimage count.
    for x,c in product(range(n),repeat=2):
        pre=Counter()
        for perm in permutations(range(n)):
            word=list(perm)
            j=word.index(c)
            word[x],word[j]=word[j],word[x]
            require(word[x]==c)
            require(all(word[i]==a for i,a in enumerate(perm) if i!=x and a!=c))
            pre[tuple(word)]+=1
            count+=1
        require(set(pre.values())=={n})
    return count


if __name__=="__main__":
    print("groups",extract(),"matching bound",complements(),"parity",parity(),
          "realized boards",assignments(),"permutation forcings",permutation_force())
