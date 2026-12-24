"""Exact finite descent in the two scalar variances. Python 3.9+, stdlib."""
from fractions import Fraction as F
from math import ceil

def residual(moments, powers):
    # Schur complement of the Gram on the selected positive powers and 1
    idx = tuple(powers)+(0,)
    mat = [[moments[i+j] for j in idx] for i in idx]
    while len(mat)>1:
        h=mat[0]
        assert h[0]>0
        mat=[[x-y*row[0]/h[0] for x,y in zip(row[1:],h[1:])] for row in mat[1:]]
    assert 0<mat[0][0]<1
    return mat[0][0]

def spectral(v,d):
    h=[F(1)]
    for k in range(1,4*d+3):
        h.append(h[-1]+v*sum((h[i]*h[k-2-i] for i in range(0,k-1,2)),F(0)))
    e=residual(h,range(1,2*d+2,2))
    assert 0<e<v
    t=v*e/(v-e)
    assert 0<t<1
    return t/(1-t)

def scalar(s,d,p):
    h=[F(1),F(1)]
    for k in range(2,4*d+3):
        h.append(h[-1]+(k-1)*s*h[-2])
    e=(1-p)*residual(h,range(1,2*d+2,2))
    assert 0<e<s/(1+s)
    return 1/(1/e-1-1/s)

def check(p,dm,ds):
    v=(1-p)/p
    for i in range(2000):
        s=spectral(v,dm)
        if s<=F(1,1000):
            print('PASS',p,dm,ds,i,v, 's <= 1/1000')
            return
        w=scalar(s,ds,p)
        vv=F(ceil(10**6*w),10**6)
        if vv>=v:
            raise AssertionError((p,dm,ds,i,v,vv))
        v=vv
    raise RuntimeError

if __name__=='__main__':
    check(F(428,1000),12,3)
