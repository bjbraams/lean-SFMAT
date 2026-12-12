"""Checks of 15.2 (Koev-Edelman branching (3.8)-(3.9)), 6.3 (generalized binomial coefficients,
Muirhead Table 2) and 6.4 (binomial series and its finite form)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp, itertools, math
from jacklib import *

def conj(kap):
    return [sum(1 for p in kap if p > j) for j in range(max(kap) if any(kap) else 0)]

def hstar_up(alpha, nu, i, j):   # h^* = l + alpha (a + 1)
    a, l = arm_leg(nu, i, j); return l + alpha * (a + 1)

def hstar_lo(alpha, nu, i, j):   # h_* = l + 1 + alpha a
    a, l = arm_leg(nu, i, j); return l + 1 + alpha * a

def beta(alpha, kap, mu):
    kc, mc = conj(kap), conj(mu)
    mc = mc + [0] * (len(kc) - len(mc))
    def B(nu, i, j):
        return hstar_up(alpha, nu, i, j) if kc[j] == mc[j] else hstar_lo(alpha, nu, i, j)
    num = sp.Mul(*[B(kap, i, j) for (i, j) in boxes(kap)])
    den = sp.Mul(*[B(mu, i, j) for (i, j) in boxes(mu)])
    return num / den

def horizontal_strips(kap):
    n = len(kap)
    # mu with kap_{i+1} <= mu_i <= kap_i, mu has n-1 parts
    rng = [range(kap[i + 1], kap[i] + 1) for i in range(n - 1)]
    return [tuple(c) for c in itertools.product(*rng)]

def J(kap, alpha):
    return hookUpper(alpha, kap) * jackP(kap, alpha)

ok = 0
for alpha in [sp.Integer(2), sp.Integer(1), sp.Rational(3, 2)]:
    for n in [2, 3]:
        xs = sp.symbols(f'x0:{n}')
        for k in range(1, 5):
            for kap in partitions(k, n):
                rhs = 0
                for mu in horizontal_strips(kap):
                    Jm = J(mu, alpha) if len(mu) > 0 else 1
                    Jm = Jm.subs({sp.Symbol(f'x{i}'): xs[i] for i in range(n - 1)}) if n > 1 else 1
                    mu0 = tuple(mu) + (0,)
                    rhs += Jm * xs[n - 1] ** (k - sum(mu)) * beta(alpha, kap, mu0)
                assert sp.expand(J(kap, alpha) - rhs) == 0, (alpha, kap)
                ok += 1
print("KE (3.8)-(3.9) branching verified for", ok, "cases (alpha in {2,1,3/2}, n in {2,3}, k<=4)")
# m = 1 -> 2 case, closed form
a = sp.Symbol('alpha')
print("beta_{(2,0),(1)} =", sp.simplify(beta(a, (2, 0), (1, 0))), "; beta_{(1,1),(1)} =", sp.simplify(beta(a, (1, 1), (1, 0))),
      "; beta_{(2,0),(2)} = ", sp.simplify(beta(a, (2, 0), (2, 0))), "; beta_{(2,0),(0)} =", sp.simplify(beta(a, (2, 0), (0, 0))))
# negative control: swap the two hook choices
def beta_swapped(alpha, kap, mu):
    kc, mc = conj(kap), conj(mu); mc = mc + [0] * (len(kc) - len(mc))
    def B(nu, i, j):
        return hstar_lo(alpha, nu, i, j) if kc[j] == mc[j] else hstar_up(alpha, nu, i, j)
    return sp.Mul(*[B(kap, i, j) for (i, j) in boxes(kap)]) / sp.Mul(*[B(mu, i, j) for (i, j) in boxes(mu)])
print("negative control (hooks swapped) beta_{(2,0),(1)} at alpha=2:", beta_swapped(2, (2, 0), (1, 0)), "vs", beta(2, (2, 0), (1, 0)))

print("== 6.3 generalized binomial coefficients (alpha = 2), against Muirhead Table 2")
def binom_coeffs(kap, alpha):
    m = len(kap); k = sum(kap)
    ys = sp.symbols(f'x0:{m}')
    def Chat(s):
        P = jackP(s, alpha); return P / P.subs({y: 1 for y in ys})
    lhs = sp.expand(Chat(kap).subs({y: 1 + y for y in ys}, simultaneous=True))
    sig = [s for j in range(k + 1) for s in partitions(j, m)]
    cs = sp.symbols(f'b0:{len(sig)}')
    eq = sp.expand(lhs - sum(c * Chat(s) for c, s in zip(cs, sig)))
    sol = sp.solve(sp.Poly(eq, *ys).coeffs(), cs, dict=True)
    assert len(sol) == 1
    return {s: sol[0][c] for s, c in zip(sig, cs)}
for kap in [(3, 1, 0, 0), (2, 2, 0, 0), (2, 1, 1, 0)]:
    b = binom_coeffs(kap, sp.Integer(2))
    print(kap, {tuple(x for x in s if x): v for s, v in b.items() if v != 0})
for alpha in [sp.Integer(2), sp.Integer(1)]:
    for m in [1, 2, 3]:
        for k in range(0, 4):
            for kap in partitions(k, m):
                b = binom_coeffs(kap, alpha)
                for j in range(k + 1):
                    assert sum(v for s, v in b.items() if sum(s) == j) == math.comb(k, j)
                assert b[tuple([0] * m)] == 1 and b[kap] == 1
print("sum over |sigma| = j of binom(kappa, sigma) = C(k, j), binom(kappa,0)=binom(kappa,kappa)=1: OK (alpha 2,1; m<=3; k<=3)")
b = binom_coeffs((2, 0), sp.Integer(2)); print("m=2 alpha=2 kappa=(2):", b)
b = binom_coeffs((1, 1), sp.Integer(1)); print("m=2 alpha=1 kappa=(1,1):", b)

print("== 6.4 binomial series sum_k sum_kappa (a)_kappa C_kappa(x)/k! = prod (1-x_i)^(-a)")
for alpha in [sp.Integer(2), sp.Integer(1)]:
    theta = 1 / alpha
    m = 2; xs = sp.symbols('x0:2')
    a = sp.Rational(7, 3); x = {xs[0]: sp.Rational(1, 5), xs[1]: sp.Rational(-1, 3)}
    tot = 0
    for k in range(0, 31):
        for kap in partitions(k, m):
            P = jackP(kap, alpha) if k <= 12 else None
            if P is None:
                break
            C = zonalAtOne(alpha, kap) * P / P.subs({s: 1 for s in xs})
            tot += poch(theta, a, kap) * C.subs(x) / sp.factorial(k)
    exact = (1 - x[xs[0]]) ** (-a) * (1 - x[xs[1]]) ** (-a)
    print(f"alpha={alpha}: partial sum k<=12 = {float(tot):.8f}, det(I-X)^-a = {float(exact):.8f}")
    # finite form a = -N
    N = 2; tot = 0
    for k in range(0, 2 * N + 3):
        for kap in partitions(k, m):
            P = jackP(kap, alpha)
            C = zonalAtOne(alpha, kap) * P / P.subs({s: 1 for s in xs})
            tot += poch(theta, -N, kap) * C / sp.factorial(k)
    print(f"alpha={alpha}: finite form a=-2 matches (1-x0)^2(1-x1)^2 for all x:",
          sp.expand(tot - (1 - xs[0]) ** 2 * (1 - xs[1]) ** 2) == 0)
    # negative control: Pochhammer with +i theta
    tot = 0
    for k in range(0, 13):
        for kap in partitions(k, m):
            P = jackP(kap, alpha)
            C = zonalAtOne(alpha, kap) * P / P.subs({s: 1 for s in xs})
            tot += poch(-theta, a, kap) * C.subs(x) / sp.factorial(k)
    print(f"   negative control (a + i theta): {float(tot):.8f}")
