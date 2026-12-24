"""Cross-check the proposed grid transitions with different enclosures.

See README.md and Part F of the manuscript. This script reads bracket.log
and does not import the original checkers.
"""
import sys,time
if not __debug__ or sys.prefix == sys.base_prefix:
    raise SystemExit("An isolated environment with assertions enabled is required.")
from fractions import Fraction as Rat
from math import isqrt,ceil,factorial
from pathlib import Path
from collections import defaultdict
from itertools import permutations
Q=10**6

# Alternating arctangent bounds in the Machin identity.
def atan_bounds(n):
    lower=sum(Rat((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(12))
    return lower,lower+Rat(1,25*n**25)
a,b=atan_bounds(5)
c,d=atan_bounds(239)
PL=16*a-4*d
PU=16*b-4*c
assert Rat(31415926535,10**10)<PL<PU<Rat(31415926536,10**10)
assert Rat(7978845607,10**10)**2<2/PU<2/PL<Rat(7978845609,10**10)**2
assert sum(Rat(81,2)**i/factorial(i) for i in range(61))*9>10**16
CL=Rat(7978845607,10**10)
CU=Rat(7978845609,10**10)

# Stieltjes sums. At a critical point use the exact peak formula
# H_max = sqrt(v^2 + 8v)/4 in lieu of a coarse bound of one.
def spectral(V,N,mode):
    D=Q*(1<<30)
    v=V*(1<<30)
    c=4*D+v
    radius=isqrt(c*c-16*D*D)+1
    left=max(v,(c-radius)//2)
    right=(c+radius+1)//2
    assert left>=max(v,D)
    peak_ceil=(radius+3)//4
    fixed8=8*D*D
    total=0
    prev=left
    ph=0
    pt=0
    # t(left) is not always 0, compute it on the first visit
    for i in range(N+1):
        u=left+((right-left)*i+N//2)//N
        hh=max(0,(u*(c-u)-4*D*D)*D*D//(u*u))
        h=isqrt(hh)
        t=isqrt((u-D)**2*(u-v)//u)
        if i:
            assert prev<u and pt<=t
            if mode=='upper':
                H=peak_ceil if prev*c<=fixed8<=u*c else max(h,ph)+1
                total+=H*(t-pt+1)
            else:
                total+=min(h,ph)*max(0,t-pt-1)
        prev,ph,pt=u,h,t
    return Rat(total,D*D)/(PL if mode=='upper' else PU)

S=1<<120

def negexp(x):
    assert 0<x<=4
    # (1-x/m)^m <= exp(-x) <= (1+x/m)^(-m)
    m=1<<48
    lo=int((1-x/m)*S)
    hi=ceil(S/(1+x/m))
    for i in range(48):
        lo=(lo*lo)>>120
        hi=(hi*hi+S-1)>>120
    assert 0<lo<=hi<=S
    return lo,hi

# Simpson. Derivatives 3 and 4 of sech, divided by sech, are
# 5T-6T^3 and 5-28T^2+24T^4 (T=tanh). Absolute bounds 2 and 5
# follow by checking |T|=0,1 and the interior critical points.
def scalar(a,mode,p=Rat(0)):
    # Multiply 2*y by (1+z)/((1+z)^2+4*p*z/(1-p)), decreasing in z.
    L,M=p.numerator,p.denominator
    assert 0 <= L < M
    assert 0<a<=8
    n=1536
    t=Rat(9,n)
    l=isqrt(int(a*t*t*S*S))
    r0,r1=Rat(l,S),Rat(l+1,S)
    # integrand 2*y/(1+z); y=exp(-[a+x²]/2-x*sqrt(a)), z=exp(-2x*sqrt(a))
    if mode=='upper':
        y=negexp(a/2)[1]
        mult=negexp(t*t/2+r0)[1]
        factor=negexp(t*t)[1]
        z=S
        fz=negexp(2*r1)[0]
        acc=0
        for i in range(n+1):
            w=1 if i==0 or i==n else 2+2*(i%2)
            den=(M-L)*(S+z)**2+4*L*z*S
            acc+=w*((2*y*S*(M-L)*(S+z)+den-1)//den)
            y=(y*mult+S-1)>>120
            mult=(mult*factor+S-1)>>120
            z=(z*fz)>>120
    else:
        y=negexp(a/2)[0]
        mult=negexp(t*t/2+r1)[0]
        factor=negexp(t*t)[0]
        z=S
        fz=negexp(2*r0)[1]
        acc=0
        for i in range(n+1):
            w=1 if i==0 or i==n else 2+2*(i%2)
            den=(M-L)*(S+z)**2+4*L*z*S
            acc+=w*((2*y*S*(M-L)*(S+z))//den)
            y=y*mult>>120
            mult=mult*factor>>120
            z=(z*fz+S-1)>>120
    assert 3*(1+4*3+6*9+4*27*2+81*5)==2064
    err=Rat(9*2064,180)*t**4+Rat(1,10**16)
    est=t*acc/(3*S)
    assert est>err
    return CU*(est+err) if mode=='upper' else CL*(est-err)

V=840000
l=spectral(V,200000,'lower')
h=spectral(V,200000,'upper')
m=scalar(1/l-1-Rat(Q,V),'lower')
gap=(1-Rat(42480,100000))*m-h
assert gap>0
print('lower floor and ceil x10^10',int(l*10**10),ceil(h*10**10),int(m*10**10),int(gap*10**10),flush=True)
p=Rat(42499,100000)
V=ceil(Q*(1-p)/p)
table=Path(__file__).with_name('bracket.log').read_text().splitlines()[1:-1]
assert len(table)==480
slacks=[]
for idx,line in enumerate(table):
    j,X,W,N=map(int,line.split())
    assert j==idx and X==V and 250000<V<=1352997 and 0<W<V
    assert N in (2048,8192,32768)
    e=spectral(V,N,'upper')
    a=1/e-1-Rat(Q,V)
    M=scalar(a,'upper')
    margin=1/((1-p)*M)-1-a-Rat(Q,W)
    assert margin>0,(idx,float(margin))
    slacks.append(margin)
    V=W
assert V==201570
print('replica transitions',len(slacks),'argmin margin',slacks.index(min(slacks)),'floor(10^10 * min reciprocal margin)',int(min(slacks)*10**10),'CPU',time.process_time())

# Independent tail. A stack can skip, push, or pop an opposite orientation.
# Aggregated states replace at most 3**14 paths. Each pop contributes v.
def word_moments():
    states={((),0):1}
    moments=[[1]]
    for i in range(14):
        sign=(-1)**i
        nxt=defaultdict(int)
        for (stack,k),mult in states.items():
            nxt[stack,k]+=mult
            nxt[stack+(sign,),k]+=mult
            if stack and stack[-1]==-sign:
                nxt[stack[:-1],k+1]+=mult
        states=nxt
        moments.append([states.get(((),k),0) for k in range((i+1)//2+1)])
    return moments

def determinant(moments,powers):
    def term(perm):
        prod=Rat(1)
        for i,j in enumerate(perm):
            prod*=moments[powers[i]+powers[j]]
            prod*=(-1)**sum(x>j for x in perm[:i])
        return prod
    return sum(term(perm) for perm in permutations(range(len(powers))))

def residual(moments,powers):
    gram=determinant(moments,powers)
    ext=determinant(moments,powers+(0,))
    assert 0<ext<gram
    return ext/gram

def gaussian(s,i):
    return sum(s**j*factorial(i)/(2**j*factorial(j)*factorial(i-2*j))
               for j in range(i//2+1))

coeff=word_moments()
v=Rat(1,4)
for target in [152530,58511,8786,200]:
    h=[sum(n*v**j for j,n in enumerate(row)) for row in coeff]
    e=residual(h,(1,3,5,7))
    assert 0<e<v/(1+v)
    s=1/(1/e-1-1/v)
    m=residual([gaussian(s,i) for i in range(7)],(1,3))
    w=1/(1/((1-p)*m)-1-1/s)
    assert target-1<Q*w<=target<Q*v
    v=Rat(target,Q)
    print('tail',target,'floor(w * 10^10)',int(w*10**10))
assert v<Rat(1,1000)
assert p<Rat(84999,200000)<Rat(17,40)-Rat(6,64*2**22)-Rat(1,2**22)
print('all checks passed; CPU',time.process_time())

# Part N. Check every BSC step by the second method.
V=675000
l=spectral(V,200000,'lower')
h=spectral(V,200000,'upper')
m=scalar(1/l-1-Rat(Q,V),'lower',Rat(51,100))
assert m>h
print("BSC lower gap floor x10^10", int((m-h)*10**10),flush=True)
p=Rat(511,1000)
V=ceil(Q*(1-p)/p)
table=Path(__file__).with_name('channels.log').read_text().splitlines()[1:-2]
assert len(table)==311
slacks=[]
for idx,line in enumerate(table):
    j,X,W,N=map(int,line.split())
    assert j==idx and X==V and 250000<V<=956948 and 0<W<V
    assert N in (2048,8192,32768)
    e=spectral(V,N,'upper')
    a=1/e-1-Rat(Q,V)
    margin=1/scalar(a,'upper',p)-1-a-Rat(Q,W)
    assert margin>0,(idx,float(margin))
    slacks.append(margin)
    V=W
assert V==205890
print('BSC transitions',len(slacks),'minimum margin floor x10^10',int(min(slacks)*10**10))

# Part N. The extra Gaussian precision enters the scalar residual only.
V=720000
l=spectral(V,200000,'lower')
h=spectral(V,200000,'upper')
m=scalar(1/l-1-Rat(Q,V)+Rat(781,1000),'lower')
assert m>h
print("Gaussian lower gap floor x10^10",int((m-h)*10**10),flush=True)
gamma=Rat(783,1000)
V=ceil(Q/gamma)
table=Path(__file__).with_name('gaussian.log').read_text().splitlines()[1:-1]
assert len(table)==193
slacks=[]
for idx,line in enumerate(table):
    j,X,W,N=map(int,line.split())
    assert j==idx and X==V and 210000<V<=1277140 and 0<W<V
    assert N in (2048,8192,32768)
    e=spectral(V,N,'upper')
    a=1/e-1-Rat(Q,V)
    assert a>0
    margin=1/scalar(a+gamma,'upper')-1-a-Rat(Q,W)
    assert margin>0,(idx,float(margin))
    slacks.append(margin)
    V=W
assert V==74183
print('Gaussian transitions',len(slacks),'minimum margin floor x10^10',int(min(slacks)*10**10))
