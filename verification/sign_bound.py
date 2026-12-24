"""Check the final rational comparisons in Part D."""
from fractions import Fraction as F
import sys

if sys.prefix == sys.base_prefix or not __debug__:
    raise SystemExit("Use the project environment and enable assertions.")

from bracket import Q, orth

x = F(717, 1000)
e = F(36976366, 10**8)
v = F(21, 25)
assert (v * Q).denominator == 1
lower, _ = orth(int(v * Q), 200000)
assert 0 < e <= lower, "Part F does not certify the Part D input"
assert 1/e - 1 - 1/v < x*x
assert 2 * F(31415926535, 10**10) * F(399, 1000)**2 > 1
bound = F(5752, 10000) * (F(1, 2) - F(399, 1000) *
                           (x - x**3/6 + x**5/40))
assert bound > F(136, 1000)
print("Part D lower bound", bound, "> 0.136")
