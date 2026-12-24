"""Moment recurrence and cubic variance in Part G."""
import sys
from fractions import Fraction as F
assert sys.prefix!=sys.base_prefix

# Leading alternating moments and the cubic's variance.
m=[[1]]
for k in range(1,7):
    c=m[-1]+[0]
    for j in range(2,k+1,2):
        for u,x in enumerate(m[j-2]):
            for w,y in enumerate(m[k-j]):
                c[1+u+w]+=x*y
    m.append(c)
assert [m[k][k//2] for k in [2,4,6]]==[1,2,5]
assert [sum(m[k]) for k in [2,4,6]]==[2,7,30]
print('alternating moments [2,4,6]', m[2][0:2],m[4][0:3],m[6][0:4])
for i in range(1,9):
    v=F(i,3)
    def moment(j):return sum(a*v**l for l,a in enumerate(m[j]))
    t=2*(1+v)
    assert t*moment(1)-moment(3)==1
    assert t*t*moment(2)-2*t*moment(4)+moment(6)-1==v+3*v*v+v**3
print("cubic variance at eight rational arguments OK")

for denominator in range(2, 20):
    p = F(1, denominator)
    v0 = (1 - p) / p
    s1 = v0 + 3 * v0**2 + v0**3
    loss = (1 - p) * s1 / (1 + s1)
    assert loss == 1 - p - (1 - p) * p**3 / (1 - 2 * p**2 + 2 * p**3)
print("cubic loss identity at eighteen rational densities OK")
