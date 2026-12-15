"""Independent arithmetic checks for the perpendicular-root procedure on p. 27.

Run under Python 3.11+. This checks each finite type listed below, not all ranks.
"""
from collections import deque
from fractions import Fraction
from math import lcm


def cartan(kind, n):
    edges = [(i, i+1) for i in range(n-1)]
    if kind == 'D':
        edges[-1] = (n-3, n-1)
    if kind == 'E':
        edges[-1] = (2, n-1)
    a = [[2 * (i == j) for i in range(n)] for j in range(n)]
    for i, j in edges:
        a[i][j] = a[j][i] = -1
    if kind == 'B': a[n-1][n-2] = -2
    if kind == 'C': a[n-2][n-1] = -2
    if kind == 'F': a[2][1] = -2
    if kind == 'G': a[0][1] = -3
    return a


def gram(a):
    n = len(a)
    d = [None] * n
    d[0] = Fraction(1)
    for i in range(n):
        for j in range(n):
            if a[i][j] and d[j] is None:
                d[j] = d[i]*a[i][j]/a[j][i]
    m = lcm(*(x.denominator for x in d))
    g = [[int(m*d[i])*x for x in row] for i, row in enumerate(a)]
    assert all(g[i][j] == g[j][i] for i in range(n) for j in range(n))
    return g


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def roots(a):
    n = len(a)
    todo = deque(tuple(int(i == j) for i in range(n)) for j in range(n))
    seen = set(todo)
    while todo:
        x = todo.popleft()
        for i, row in enumerate(a):
            y = list(x)
            y[i] -= dot(x, row)
            y = tuple(y)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def components(a, labels):
    todo = set(labels)
    while todo:
        done = {todo.pop()}
        changed = True
        while changed:
            new = {j for j in todo if any(a[i][j] for i in done)}
            changed = bool(new)
            todo -= new
            done.update(new)
        yield sorted(done)


def check(kind, n):
    a = cartan(kind, n)
    g = gram(a)
    r = roots(a)
    count = dict(A=n*(n+1), B=2*n*n, C=2*n*n, D=2*n*(n-1), F=48, G=12)
    if kind == 'E': count['E'] = {6:72, 7:126, 8:240}[n]
    assert len(r) == count[kind]
    def gv(x):
        return tuple(dot(row,x) for row in g)
    def check_component(labels):
        subsys = {x for x in r if all(x[i] == 0 or i in labels for i in range(n))}
        height = max(map(sum,subsys))
        highest = [x for x in subsys if sum(x) == height]
        assert len(highest) == 1
        t = highest[0]
        gt = gv(t)
        d = dot(t,gt)
        assert all(t[i] > 0 and gt[i] >= 0 for i in labels)
        assert all(dot(x,gv(x)) <= d for x in subsys)
        remain = {x for x in subsys if dot(x,gt) == 0}
        for x in subsys:
            v = 2*dot(x,gt)
            assert v % d == 0 and abs(v) <= 2*d
            if x in remain:
                assert tuple(b+c for b,c in zip(t,x)) not in r
                assert tuple(b-c for b,c in zip(t,x)) not in r
        sublabels = [i for i in labels if gt[i] == 0]
        assert remain == {x for x in r if all(x[i] == 0 or i in sublabels for i in range(n))}
        if not remain:
            assert len(labels)==1 or (len(labels)==2 and len(subsys)==6)
            return [len(labels)]
        return sum([check_component(c) for c in components(a,sublabels)], [])
    out = check_component(list(range(n)))
    print(f"{kind}{n}: {len(r)} roots, terminal components {' '.join('A'+str(i) for i in out)}")


for name, first, last in [('A',1,12),('B',2,12),('C',2,12),('D',4,12),
                          ('E',6,8),('F',4,4),('G',2,2)]:
    for rank in range(first,last+1):
        check(name, rank)
print("All checks passed")
