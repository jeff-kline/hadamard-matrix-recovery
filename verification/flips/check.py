"""Exact arithmetic check using creation and deletion on signed words."""
import sys
assert sys.prefix != sys.base_prefix
from fractions import Fraction as F
from collections import defaultdict


def mul(x, sign):
    y = defaultdict(F)
    for w, a in x.items():
        y[w] += a
        y[(sign,)+w] += a
        if w and w[0] == -sign:
            y[w[1:]] += a
    return y

c = [F(v,1351) for v in [11259, -11382, 4503, -785, 49]]
z = defaultdict(F)
for j, a in enumerate(c):
    x = {(): F(1)}
    for i in range(2*j+1):
        x = mul(x, (-1)**i)
    for w, v in x.items():
        z[w] += a*v
assert z.pop(()) == 1
assert z[(1,)] == 0 and z[(-1,)] == -1
def variance(x):
    return sum(v*v for v in x.values())
def mixed(x):
    return sum(v*x.get(tuple(-i for i in w[::-1]),0) for w,v in x.items())
assert variance(z) == F(4327,1351)
a = F(28,100)
y = {w:a*v for w,v in z.items()}
y[(1,)] += 1-a
V, k = variance(y), mixed(y)
assert V == F(92821,120625) and k == -F(8807798,23280625)
assert mixed(z) == F(578950,1825201)
assert k < 0 and (V-k)**2 < -4*k*F(934,1000)**2
print("s, tau =",variance(z),mixed(z))
print("V, kappa =", V, k)
print("upper bound on net center < .934, decimal diagnostic",float((V-k)**2/(-4*k))**.5)
assert (1-2*F(14257,10**5))**2 > F(511,1000)
assert (1-2*F(14258,10**5))**2 < F(511,1000)
print("threshold from .511 strictly between 14.257% and 14.258%")
assert (1-2*F(14293,10**5))**2 < F(510,1000)
assert F(936,995) + F(8,1000) < F(955,1000)
assert 1-F(8,1000)-F(955,1000) > F(25,1000)
assert F(2,10000)/F(1,100) == F(2,100)


def check_split(mu, rho, h):
    """Enumerate the split conditional on one true sign h."""
    signs = (-1, 1)
    law = {(x, z): F(0) for x in signs for z in signs}
    for report in signs:
        for fair in signs:
            probability = (1 + mu * h * report) / 4
            law[report, fair] += (1 - rho) * probability
            law[fair, report] += rho * probability
    assert sum(law.values()) == 1
    theta = (1 - rho) * mu
    for x in signs:
        p = law[x, 1] + law[x, -1]
        assert p == (1 + theta * h * x) / 2
        conditional = (law[x, 1] - law[x, -1]) / p
        assert h * conditional >= rho * mu / 2
        assert conditional == rho * mu * h / (1 + theta * h * x)
        # Conditional expectation of the observable sign proxy in Part V.
        estimate = theta * x + (1 - theta**2) * conditional / (rho * theta / (1 - rho))
        assert estimate == h


for mu in map(F, (".715", ".72", ".9", "1")):
    for rho in (F(1, 2), F(1, 16), F(1, 256)):
        for truth in (-1, 1):
            check_split(mu, rho, truth)
print("24 exact split laws and both conditional means verified")
