"""Exact root-system checks for the diagrams and surviving roots on pp. 41–48.

Only the Python standard library is required. Run without Python's -O switch.
Numbering follows Figure 3 on p. 41. The matrix entry in row i and column j
is the pairing of simple root i with simple coroot j.
"""

from itertools import product

def cartan(n, edges):
    m = [[2*int(i==j) for j in range(n)] for i in range(n)]
    for i,j in edges:
        m[i-1][j-1] = m[j-1][i-1] = -1
    return m

def vec(n,i):
    return tuple(int(i==j) for j in range(n))

def neg(a):
    return tuple(-x for x in a)

def reflect(a,i,c):
    b=list(a)
    b[i]-=sum(x*r[i] for x,r in zip(a,c))
    return tuple(b)

def closure(initial, act, rank):
    found=set(initial)
    todo=list(initial)
    while todo:
        a=todo.pop()
        for i in range(rank):
            b=act(a,i)
            if b not in found:
                found.add(b)
                todo.append(b)
    return found

def roots(c,nroots,theta):
    n=len(c)
    p=closure([vec(n,i) for i in range(n)], lambda a,i:reflect(a,i,c),n)
    assert len(p)==nroots
    assert max(p,key=sum)==theta
    assert all(neg(a) in p and (min(a)>=0 or max(a)<=0) for a in p)
    return p

def pair(a,b,c):
    # Use only for simply laced systems.
    return sum(y*sum(x*m for x,m in zip(a,col)) for y,col in zip(b,zip(*c)))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def pullback(v,i,c):
    return tuple((x-r[i]*v[i])%2 for x,r in zip(v,c))

def sign_orbits(p,c):
    n=len(c)
    signs=set(product(range(2),repeat=n))-{(0,)*n}
    stats=[]
    while signs:
        v=min(signs)
        o=closure([v], lambda a,i:pullback(a,i,c),n)
        sizes={sum(dot(a,w)%2==0 for a in p) for w in o}
        assert len(sizes)==1
        stats.append((sizes.pop(),len(o)))
        signs-=o
    return sorted(stats)

g2=cartan(2,[(1,2)])
g2[1][0]=-3
p=roots(g2,12,(3,2))
assert sign_orbits(p,g2)==[(4,3)]
print("G2    each nontrivial sign retains four roots")

f4=cartan(4,[(1,2),(2,3),(3,4)])
f4[1][2]=-2
p=roots(f4,48,(2,3,4,2))
mid={a for a in p if a[0]==a[3]==0}
assert len(mid)==8
assert max(max(abs(a[0]),abs(a[3])) for a in p)==2
for i,k in [(0,3),(3,0)]:
    assert {a for a in p if (a[i]+2*a[k])%7==0}==mid
print("F4    middle B2 has eight roots, including either end choice at q=8")

d4=cartan(4,[(1,2),(2,3),(2,4)])
th=(1,2,1,1)
p=roots(d4,24,th)
assert {a for a in p if pair(a,th,d4)==0}=={a for i in (0,2,3) for a in [vec(4,i),neg(vec(4,i))]}
print("D4    highest-root perpendicular system consists of three outer A1 factors")

edges=[(1,3),(3,4),(4,5),(5,6),(2,4)]
e6=cartan(6,edges)
th=(1,2,2,3,2,1)
p=roots(e6,72,th)
gamma=lambda a:(a[5],a[1],a[4],a[3],a[2],a[0])
assert {gamma(a) for a in p}==p
assert gamma(th)==th
assert {a for a in p if pair(a,th,e6)==0}=={a for a in p if a[1]==0}
assert sum(pair(a,th,e6)==0 for a in p)==30
assert sum(pair(a,th,e6)%2==0 for a in p)==32
fixed={a for a in p if gamma(a)==a}
assert len(fixed)==24
assert sum(pair(a,th,e6)%2==0 for a in fixed)==8
grade1={a for a in p if pair(a,th,e6)==1}
assert len(grade1)==20
for a in grade1:
    partners={b for b in grade1 if tuple(x+y for x,y in zip(a,b)) in p}
    assert partners=={tuple(x-y for x,y in zip(th,a))}
    assert gamma(a) not in partners
print("E6    A5 retains 30 roots, coroot sign retains 32, graph fixes 24 of 72")
print("E6    20 grade-one roots have unique complementary partners, none graph mates")

e7=cartan(7,edges+[(6,7)])
th=(2,2,3,4,3,2,1)
p=roots(e7,126,th)
orbits=sign_orbits(p,e7)
assert orbits==[(56,36),(62,63),(72,28)]
weyl_e7=2903040
for (n,m),central_weyl_order,index in zip(orbits,[40320,46080,51840],[2,1,2]):
    assert weyl_e7==m*central_weyl_order*index
print("E7    (centralizer root count, Weyl orbit size)",orbits)
rows={a:{b:pair(a,b,e7) for b in p} for a in p}
for a in p:
    perp={b for b in p if rows[a][b]==0}
    assert len(perp)==60
    assert {b for b in p if all(rows[b][c]%2==0 for c in perp)}=={a,neg(a)}
print("E7    for each of the 126 choices, all perpendicular signs retain exactly ±alpha")
