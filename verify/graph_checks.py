"""Shared exact routines for tests of physical edge and total colorings."""
from itertools import combinations


def require(p, why="failed check"):
    if not p:
        raise ValueError(why)


def pairs(n):
    return list(combinations(range(n), 2))


def graph(n, weights):
    require(len(weights) == n * (n - 1) // 2)
    return [e for e, m in zip(pairs(n), weights) for _ in range(m)]


def degrees(n, edges):
    d = [0] * n
    for x, y in edges:
        require(0 <= x < n and 0 <= y < n and x != y, "loop or absent vertex")
        d[x] += 1
        d[y] += 1
    return d


def check(n, edges, ec, q, vc=None):
    require(len(edges) == len(ec), "one label per physical edge required")
    if vc is not None:
        require(len(vc) == n and all(0 <= a < q for a in vc), "bad vertex name")
    at = [set() for _ in range(n)]
    for (x, y), c in zip(edges, ec):
        require(0 <= c < q, "bad edge name")
        require(x != y and c not in at[x] and c not in at[y], "bad matching")
        at[x].add(c)
        at[y].add(c)
        if vc is not None:
            require(vc[x] != vc[y] and c != vc[x] and c != vc[y], "vertex conflict")
    return at


def expect_bad(fn):
    try:
        fn()
    except ValueError:
        return
    raise ValueError("negative control unexpectedly accepted")


def color(n, edges, k, total=False):
    """Exact backtracking on the line graph or the total graph. No timeout."""
    require(n >= 0 and k >= 0)
    d = degrees(n, edges)
    if max(d, default=0) + int(total and n > 0) > k:
        return None
    m = len(edges)
    N = m + n if total else m
    incidence = [[] for _ in range(n)]
    adj = [set() for _ in range(N)]
    for j, (x, y) in enumerate(edges):
        incidence[x].append(j)
        incidence[y].append(j)
        if total:
            adj[m + x].add(m + y)
            adj[m + y].add(m + x)
    for x in range(n):
        if total:
            incidence[x].append(m + x)
        for i, j in combinations(incidence[x], 2):
            adj[i].add(j)
            adj[j].add(i)
    word = [-1] * N
    av = [(1 << k) - 1] * N
    rest = set(range(N))
    sizes = [len(a) for a in adj]

    def visit(used):
        if not rest:
            return True
        j = min(rest, key=lambda u: (bin(av[u]).count("1"), -sizes[u], u))
        opts = av[j] & ((1 << (used + 1)) - 1)
        if not opts:
            return False
        rest.remove(j)
        while opts:
            bit = opts & -opts
            opts -= bit
            word[j] = bit.bit_length() - 1
            hit = [z for z in adj[j] if word[z] < 0 and av[z] & bit]
            for z in hit:
                av[z] -= bit
            if all(av[z] for z in hit) and visit(max(used, word[j] + 1)):
                return True
            for z in hit:
                av[z] += bit
        rest.add(j)
        word[j] = -1
        return False
    if not visit(0):
        return None
    check(n, edges, word[:m], k, word[m:] if total else None)
    return word


def weighted_subsets(n, edges):
    deg = degrees(n, edges)
    w = [[0] * n for _ in range(n)]
    for x, y in edges:
        w[x][y] += 1
        w[y][x] += 1
    for s in range(3, n + 1, 2):
        for X in combinations(range(n), s):
            count = sum(w[i][j] for i, j in combinations(X, 2))
            yield frozenset(X), count, sum(deg[i] for i in X) - 2 * count


def density(n, edges):
    return max(((2 * e + len(X) - 2) // (len(X) - 1)
                for X, e, _ in weighted_subsets(n, edges)), default=0)


def quotient(n, edges, parts):
    contained = set()
    phi = [None] * n
    for i, X in enumerate(parts):
        require(contained.isdisjoint(X), "overlap")
        contained.update(X)
        for x in X:
            phi[x] = i
    m = len(parts)
    for x in range(n):
        if phi[x] is None:
            phi[x] = m
            m += 1
    F = [(phi[x], phi[y]) for x, y in edges if phi[x] != phi[y]]
    return m, F, phi


def matchings(vertices, m):
    if m == 0:
        yield []
    elif 2 * m <= len(vertices):
        x, rest = vertices[0], vertices[1:]
        yield from matchings(rest, m)
        for i, y in enumerate(rest):
            for M in matchings(rest[:i] + rest[i+1:], m-1):
                yield [(x, y)] + M
