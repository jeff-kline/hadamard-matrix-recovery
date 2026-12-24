"""Part R cross-check by Lagrange inversion and integer determinants."""
from fractions import Fraction as F
from math import comb, factorial

def moment_numerators(x, d, matrix):
    a, b = x.as_integer_ratio()
    numbers = []
    for k in range(4*d+3):
        r = k//2
        if matrix:
            coeff = [comb(r+1, j+1)*comb(k+k%2, j) for j in range(r+1)]
            numbers.append(sum(c*a**j*b**(r-j) for j,c in enumerate(coeff))//(r+1))
            assert all(c%(r+1)==0 for c in coeff)
        else:
            coeff = [factorial(k)//(factorial(k-2*j)*2**j*factorial(j)) for j in range(r+1)]
            numbers.append(sum(c*a**j*b**(r-j) for j,c in enumerate(coeff)))
    return numbers

def determinant(mat):
    a=[row[:] for row in mat]
    prior=1
    for k in range(len(a)-1):
        p=a[k][k]
        assert p>0
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                val, rem = divmod(p*a[i][j]-a[i][k]*a[k][j],prior)
                assert not rem
                a[i][j]=val
        prior=p
    assert a[-1][-1]>0
    return a[-1][-1]

def loss(x,d,matrix):
    # Odd vector index i runs from 0. Rescale it by denominator(x)**(i+1).
    h=moment_numerators(x,d,matrix)
    b=x.denominator
    base=[[b*h[2*(i+j+1)] for j in range(d+1)] for i in range(d+1)]
    col=[b*h[2*i+1] for i in range(d+1)]
    whole=[row+[h0] for row,h0 in zip(base,col)]+[col+[1]]
    return F(determinant(whole),determinant(base))

p=F(107,250)
v=(1-p)/p
for k in range(72):
    e=loss(v,12,True)
    assert 0<e<v/(1+v)
    s=v*e/(v-e-v*e)
    if k==71:
        assert v==F(17,10**6) and 0<s<=F(1,1000)
        print('verified',k,v, 'final matrix variance * 10^9, integer part', s*10**9//1)
        break
    assert s>F(1,1000)
    ep=loss(s,3,False)*(1-p)
    assert 0<ep<s/(1+s)
    w=s*ep/(s-ep-s*ep)
    new=F(1+((w.numerator*10**6-1)//w.denominator),10**6)
    assert 0<w<=new<v
    v=new
