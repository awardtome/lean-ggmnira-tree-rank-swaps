"""Rational check for the sharp seven-node k=2 construction. This is not the formal general proof."""
from fractions import Fraction as Q
from math import prod

r = [Q(1,3), Q(2,3)]
a = [Q(1,64), Q(1,100)]
c = [prod(1/aj - x*x for x in r) /
     prod(1 - al/aj for al in a if al != aj) for aj in a]
c0 = 1/prod(a)
eps = 1/(4096*max(abs(v) for v in [c0, *c]))
n = 3 + 2*len(a)
# Rational matrix diagonally similar to the symmetric graph adjacency:
# for each tree edge set forward weight to its square, reverse to 1.
# Diagonal similarity preserves the diagonal of the resolvent.
W = [[Q(0) for j in range(n)] for i in range(n)]
def edge(i,j,weight_squared):
    W[i][j], W[j][i] = weight_squared, Q(1)
edge(0,1,Q(1,4))
edge(0,2,eps*c0)
for j in range(len(a)):
    i = 3 + j*2
    edge(0 if c[j]>0 else 1,i,eps*abs(c[j]))
    edge(i,i+1,a[j])

def diagonal(t):
    A = [[Q(i==j)-t*W[i][j] for j in range(n)]+
         [Q(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        j = next(j for j in range(i,n) if A[j][i])
        A[i], A[j] = A[j], A[i]
        v = A[i][i]
        A[i] = [a/v for a in A[i]]
        for j in range(n):
            if j != i:
                v = A[j][i]
                A[j] = [a-v*b for a,b in zip(A[j],A[i])]
    return [A[i][n+i] for i in range(n)]

for t,s in zip([Q(1,6),*r[:1],Q(1,2),*r[1:],Q(5,6),Q(1)], [1,0,-1,0,1,1]):
    v = diagonal(t)
    assert min(v[:2]) > max(v[2:])
    assert (v[0]>v[1])-(v[0]<v[1]) == s
    print(f"t={t}: sign={s:+d}; both centers outrank every outside node")
