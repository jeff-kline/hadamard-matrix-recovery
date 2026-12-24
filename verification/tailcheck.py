"""Rational continuation from 1/4 for the fine bound."""
from certify import F, ceil, spectral, scalar
p=F(42499,100000)
v=F(1,4)
for V in [152530,58511,8786,200]:
    s=spectral(v,3)
    w=scalar(s,1,p)
    vv=F(ceil(10**6*w),10**6)
    assert w<=vv<v and vv==F(V,10**6)
    v=vv
print("PASS",v)
