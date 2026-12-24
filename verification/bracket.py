"""Outward integer enclosures for the limiting variance transfers (stdlib)."""
from fractions import Fraction as F
from math import isqrt, ceil

Q=10**6
D=10**22
def up(x,y): return (x+y-1)//y
def mul(x,y): return x*y//D
def hi(x,y): return up(x*y,D)

def orth(V,N):
    # v=V/Q; u on [max(v,u_minus),u_plus], enclosing outer endpoints.
    v=V*(D//Q)
    r=isqrt(v*v+8*v*D)
    low=max(v,(4*D+v-r-1)//2)
    high=up(4*D+v+r+1,2)
    L=R=0
    crit=8*D*D
    for i in range(N+1):
        u=low+(high-low)*i//N
        z=max(0,u*(4*D+v-u)-4*D*D)
        h=isqrt(z*D*D)//u
        t=isqrt((u-D)**2*(u-v)//u)
        if i:
            lo=min(h,prevh)
            top=max(h,prevh)+1
            if prevu*(4*D+v)<=crit<=u*(4*D+v):
                top=D # 2 y/u <= 1
            L+=lo*max(0,t-prevt-1)
            R+=top*(t-prevt+1)
        prevh,prevt,prevu=h,t,u
    return F(L*10**10,D*D*31415926536), F(R*10**10,D*D*31415926535)

def decay(x):
    assert 0<=x<=4*D
    l=h=L=R=D
    for j in range(1,61):
        l=l*x//(j*D)
        h=up(h*x,j*D)
        L+=l
        R+=h
    return D*D//(R+h), up(D*D,L)

def exp_bounds(x):
    return decay(ceil(x*D))[0],decay(int(x*D))[1]

def scalar(A):
    assert 0<A<=8
    N=2048
    # f(x) = exp(-a/2) exp(-x^2/2) * 2 z/(1+z^2), z=exp(-x sqrt(a)).
    t=F(9,N)
    c,C=exp_bounds(A/2)
    r,R=exp_bounds(t*t/2)
    b,B=exp_bounds(t*t)
    root=isqrt(int(A*t*t*D*D))
    k,K=decay(root+1)[0],decay(root)[1]
    z=Z=g=G=D
    L=U=0
    for j in range(N+1):
        mult=1 if j==0 or j==N else 2+2*(j%2)
        L+=mult*(2*c*g*z//(D*D+z*z))
        U+=mult*up(2*C*G*Z,D*D+Z*Z)
        z,Z=mul(z,k),min(D,hi(Z,K))
        g,G=mul(g,r),hi(G,R)
        r,R=mul(r,b),hi(R,B)
    err=t**4*9*20000/180+F(1,10**16)
    return ((L*t/(3*D)-err)*F(7978845607,10**10),
            (U*t/(3*D)+err)*F(7978845609,10**10))

def check():
    v=F(21,25)
    l,h=orth(int(v*Q),200000)
    a=1/l-1-1/v
    m=scalar(a)[0]
    assert (1-F(4248,10000))*m>h
    print('lower at 21/25',int(l*10**8),ceil(h*10**8),int(m*10**8),flush=True)
    p=F(42499,100000)
    V=ceil((1-p)*Q/p)
    i=0
    while V>250000:
        assert i<500
        v=F(V,Q)
        N=2048
        while True:
            l,h=orth(V,N)
            a=1/h-1-1/v
            m=scalar(a)[1]
            rho=1/((1-p)*m)-1-a
            if rho>0:
                W=ceil(Q/rho)
                if W+50<V: break
            N*=4
            assert N<=131072
        print(i,V,W,N,flush=True)
        i+=1
        V=W
    print('PASS', i, V)
if __name__=='__main__': check()
