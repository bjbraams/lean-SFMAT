"""Small exact library for the numerical checks of the zonal-polynomial roadmap.

Jack polynomials are computed from their characterization (symmetric, homogeneous, monic in
m_kappa, dominance-lower terms, eigenfunction of the operator D below), never from a table.
"""
import itertools
from functools import lru_cache
import sympy as sp


def partitions(k, m):
    """Partitions of k with at most m parts, as tuples of length m (zero padded)."""
    out = []

    def rec(rem, maxp, acc):
        if len(acc) == m:
            if rem == 0:
                out.append(tuple(acc))
            return
        for p in range(min(rem, maxp), -1, -1):
            rec(rem - p, p, acc + [p])
    rec(k, k, [])
    return out


def dominated(nu, kappa):
    """Dominance of sorted nu by kappa, via sums of the j largest entries."""
    a = sorted(nu, reverse=True)
    b = sorted(kappa, reverse=True)
    sa = sb = 0
    for i in range(max(len(a), len(b))):
        sa += a[i] if i < len(a) else 0
        sb += b[i] if i < len(b) else 0
        if sa > sb:
            return False
    return True


def msym(mu, xs):
    """Monomial symmetric polynomial m_mu in the variables xs (len(mu) == len(xs))."""
    perms = set(itertools.permutations(mu))
    return sp.Add(*[sp.Mul(*[x ** e for x, e in zip(xs, p)]) for p in perms])


def D_op(p, xs, theta):
    """D = sum x_i^2 d_i^2 + 2 theta sum_{i != j} x_i^2/(x_i - x_j) d_i."""
    m = len(xs)
    res = sum(xs[i] ** 2 * sp.diff(p, xs[i], 2) for i in range(m))
    extra = 0
    for i in range(m):
        for j in range(m):
            if i != j:
                extra += xs[i] ** 2 * sp.diff(p, xs[i]) / (xs[i] - xs[j])
    res = res + 2 * theta * sp.cancel(sp.together(extra))
    return sp.expand(sp.cancel(res))


def eigval(kappa, theta):
    m = len(kappa)
    return sum(kappa[i] * (kappa[i] - 1 + 2 * theta * (m - 1 - i)) for i in range(m))


def coeff_in_m(p, mu, xs):
    """Coefficient of x^mu in p (mu as exponent tuple)."""
    poly = sp.Poly(p, *xs)
    return poly.coeff_monomial(sp.Mul(*[x ** e for x, e in zip(xs, mu)]))


@lru_cache(maxsize=None)
def jackP(kappa, alpha):
    """Monic Jack polynomial P_kappa^(alpha) in len(kappa) variables (sympy expression)."""
    m = len(kappa)
    xs = sp.symbols(f'x0:{m}')
    theta = 1 / sp.nsimplify(alpha)
    k = sum(kappa)
    lower = [mu for mu in partitions(k, m) if dominated(mu, kappa)]
    cs = sp.symbols(f'c0:{len(lower)}')
    p = sum((1 if mu == kappa else c) * msym(mu, xs) for mu, c in zip(lower, cs))
    eq = sp.expand(D_op(p, xs, theta) - eigval(kappa, theta) * p)
    eqs = sp.Poly(eq, *xs).coeffs()
    unknowns = [c for mu, c in zip(lower, cs) if mu != kappa]
    sol = sp.solve(eqs + [cs[lower.index(kappa)] - 1], list(cs), dict=True)
    assert len(sol) == 1, sol
    return sp.expand(p.subs(sol[0]))


def arm_leg(kappa, i, j):
    a = kappa[i] - j - 1
    l = sum(1 for t in range(i + 1, len(kappa)) if kappa[t] > j)
    return a, l


def boxes(kappa):
    return [(i, j) for i in range(len(kappa)) for j in range(kappa[i])]


def hookUpper(alpha, kappa):  # c_kappa = prod (alpha a + l + 1)
    r = sp.Integer(1)
    for (i, j) in boxes(kappa):
        a, l = arm_leg(kappa, i, j)
        r *= alpha * a + l + 1
    return r


def hookLower(alpha, kappa):  # c'_kappa = prod (alpha (a + 1) + l)
    r = sp.Integer(1)
    for (i, j) in boxes(kappa):
        a, l = arm_leg(kappa, i, j)
        r *= alpha * (a + 1) + l
    return r


def zonalAtOne(alpha, kappa):
    """C_kappa(1^m) = alpha^k k! prod_(i,j) (m + alpha j - i) / (c c')."""
    m = len(kappa)
    k = sum(kappa)
    num = alpha ** k * sp.factorial(k)
    for (i, j) in boxes(kappa):
        num *= m + alpha * j - i
    return num / (hookUpper(alpha, kappa) * hookLower(alpha, kappa))


def poch(theta, a, kappa):
    """(a)_kappa = prod_i prod_{j < kappa_i} (a - i theta + j), zero-based i."""
    r = 1
    for i, ki in enumerate(kappa):
        for j in range(ki):
            r *= a - i * theta + j
    return r
