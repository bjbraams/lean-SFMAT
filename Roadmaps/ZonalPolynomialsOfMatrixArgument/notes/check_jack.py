"""Checks of 5.5, 5.6, 5.8-values and 6.1 from the Jack characterization."""
import sympy as sp
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jacklib import *

for alpha in [sp.Integer(2), sp.Integer(1), sp.Rational(3, 2)]:
    theta = 1 / alpha
    for m in [1, 2, 3]:
        xs = sp.symbols(f'x0:{m}')
        for k in range(0, 5):
            tot = 0
            for kap in partitions(k, m):
                P = jackP(kap, alpha)
                P1 = P.subs({x: 1 for x in xs})
                C = zonalAtOne(alpha, kap) * P / P1
                # leading coefficient of C in x^kappa equals alpha^k k!/c'
                lc = coeff_in_m(sp.expand(C), kap, xs)
                assert sp.simplify(lc - alpha**k * sp.factorial(k) / hookLower(alpha, kap)) == 0, (kap, lc)
                tot += C
            assert sp.expand(tot - sum(xs) ** k) == 0, (alpha, m, k)
        print(f"alpha={alpha} m={m}: sum_zonal and leading coefficients OK for k<=4")

# 6.1 degree two in power sums
for alpha in [sp.Integer(2), sp.Integer(1), sp.Rational(3, 2)]:
    for m in [1, 2, 3]:
        xs = sp.symbols(f'x0:{m}')
        p1 = sum(xs); p2 = sum(x**2 for x in xs)
        k2 = tuple([2] + [0] * (m - 1))
        C2 = zonalAtOne(alpha, k2) * jackP(k2, alpha) / jackP(k2, alpha).subs({x: 1 for x in xs})
        assert sp.expand((1 + alpha) * C2 - (p1**2 + alpha * p2)) == 0
        if m >= 2:
            k11 = tuple([1, 1] + [0] * (m - 2))
            P = jackP(k11, alpha)
            C11 = zonalAtOne(alpha, k11) * P / P.subs({x: 1 for x in xs})
            assert sp.expand((1 + alpha) * C11 - alpha * (p1**2 - p2)) == 0
        print(f"alpha={alpha} m={m}: degree-two formulas OK")

# explicit values
a = sp.Integer(2)
print("real m=2: C_(2)(I) =", zonalAtOne(a, (2, 0)), " C_(1,1)(I) =", zonalAtOne(a, (1, 1)))
print("complex m=2: C_(2)(I) =", zonalAtOne(sp.Integer(1), (2, 0)), " C_(1,1)(I) =", zonalAtOne(sp.Integer(1), (1, 1)))
print("eigenvalues D at m=2 theta=1/2:", eigval((2, 0), sp.Rational(1, 2)), eigval((1, 1), sp.Rational(1, 2)))
print("P_(2)^(2) in 2 vars:", jackP((2, 0), sp.Integer(2)))
print("P_(2,1)^(2) in 3 vars:", jackP((2, 1, 0), sp.Integer(2)))
# negative control: eigenvalue with 2*theta*(m - i) one-based replaced by theta*(m-i)
xs = sp.symbols('x0:2')
P = jackP((2, 0), sp.Integer(2))
bad = sp.expand(D_op(P, xs, sp.Rational(1, 2)) - (2 * (2 - 1 + 1 * (2 - 1)) / 2) * P)
print("negative control eigenvalue (half the theta term): residual nonzero:", bad != 0)
