"""Part N. Directed checks for binary symmetric and Gaussian channels."""
import sys
from fractions import Fraction as F
from math import ceil, isqrt

if sys.prefix == sys.base_prefix or not __debug__:
    raise SystemExit("Use the project environment and enable assertions.")

from bracket import D, Q, orth, decay, exp_bounds, mul, hi, up


def binary_mmse(a, p):
    """Squared residual for reported signs of squared reliability p."""
    assert 0 < a <= 8 and 0 < p < 1
    L, M = p.numerator, p.denominator
    n = 2048
    t = F(9, n)
    c, C = exp_bounds(a / 2)
    r, R = exp_bounds(t*t / 2)
    b, B = exp_bounds(t*t)
    root = isqrt(int(a*t*t*D*D))
    k, K = decay(root + 1)[0], decay(root)[1]
    z = Z = g = G = D
    lower = upper = 0
    for j in range(n + 1):
        weight = 1 if j in (0, n) else 2 + 2*(j % 2)
        # 2 (M-L) z (1+z^2) / ((M-L)(1+z^2)^2 + 4 L z^2).
        # The numerator and denominator separately increase on [0,1].
        lo, high = D*D + z*z, D*D + Z*Z
        den_lo = (M-L)*lo*lo + 4*L*z*z*D*D
        den_hi = (M-L)*high*high + 4*L*Z*Z*D*D
        lower += weight * (2*(M-L)*c*g*z*lo // den_hi)
        upper += weight * up(2*(M-L)*C*G*Z*high, den_lo)
        z, Z = mul(z,k), min(D,hi(Z,K))
        g, G = mul(g,r), hi(G,R)
        r, R = mul(r,b), hi(R,B)
    err = t**4*9*20000/180 + F(1, 10**16)
    return ((lower*t/(3*D)-err)*F(7978845607, 10**10),
            (upper*t/(3*D)+err)*F(7978845609, 10**10))


def check():
    p, v = F(51,100), F(27,40)
    lo, high = orth(int(v*Q), 200000)
    m = binary_mmse(1/lo - 1 - 1/v, p)[0]
    print("barrier", int(lo*10**8), ceil(high*10**8), int(m*10**8), flush=True)
    assert m > high
    assert lo >= F(30606008,10**8) and high <= F(30606539,10**8)
    assert m >= F(30618978,10**8)
    p = F(511,1000)
    V = ceil(Q*(1-p)/p)
    i = 0
    while V > Q//4:
        assert i < 500
        n = 2048
        while True:
            high = orth(V,n)[1]
            a = 1/high - 1 - F(Q,V)
            m = binary_mmse(a,p)[1]
            rho = 1/m - 1 - a
            if rho > 0:
                W = ceil(Q/rho)
                if W + 50 < V:
                    break
            n *= 4
            assert n <= 131072
        print(i,V,W,n,flush=True)
        V = W
        i += 1
    assert (i,V) == (311,205890)
    print("PASS",i,V)
    # The rest of the descent ignores the reported channel.
    from certify import spectral, scalar
    v = F(21,100)
    assert F(V,Q) < v
    for target in (153091,56542,2268,1):
        w = scalar(spectral(v,3),3,0)
        next_v = F(ceil(w*Q),Q)
        assert w <= next_v < v and next_v == F(target,Q)
        v = next_v
    assert v <= F(1,1000)
    print("Tail PASS",v)


def gaussian_check():
    # Additive Gaussian channel, precision gamma. Combining two
    # independent observations adds their precisions.
    from bracket import scalar
    v = F(18,25)
    lo, high = orth(int(v*Q),200000)
    m = scalar(1/lo - 1 - 1/v + F(781,1000))[0]
    print("Gaussian barrier",int(lo*10**8),ceil(high*10**8),int(m*10**8),flush=True)
    assert m >= F(32413546,10**8) > F(32394291,10**8) >= high
    assert lo >= F(32393745,10**8)
    gamma = F(783,1000)
    V = ceil(Q/gamma)
    i = 0
    while V > 210000:
        assert i < 600
        n = 2048
        while True:
            high = orth(V,n)[1]
            a = 1/high - 1 - F(Q,V)
            assert a > 0
            rho = 1/scalar(a + gamma)[1] - 1 - a
            if rho > 0:
                W = ceil(Q/rho)
                if W + 50 < V:
                    break
            n *= 4
            assert n <= 131072
        print(i,V,W,n,flush=True)
        V = W
        i += 1
    print("Gaussian PASS",i,V)
    assert (i,V) == (193,74183)


if __name__ == "__main__":
    if sys.argv[1:] == ["gaussian"]:
        gaussian_check()
    else:
        assert not sys.argv[1:]
        check()
