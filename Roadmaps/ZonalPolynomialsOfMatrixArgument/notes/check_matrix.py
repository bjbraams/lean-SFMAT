"""Matrix-level checks: spherical polynomials as compact averages of minor powers (5.4, 5.6),
positivity and rank (5.5), the product formula for phi_s (5.1), the bound (FK XII.1.1),
the averaging formula (6.2)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp
from scipy.stats import ortho_group, unitary_group
from jacklib import *
rng = np.random.default_rng(12345)

def haar(field, m, n):
    if m == 1:
        return np.ones((n, 1, 1), dtype=complex if field == 'C' else float)
    g = ortho_group if field == 'R' else unitary_group
    return g.rvs(dim=m, size=n, random_state=rng)

def lead_minors(Z):
    m = Z.shape[-1]
    return [np.real(np.linalg.det(Z[..., :j, :j])) for j in range(1, m + 1)]

def minor_power(kap, Z):
    m = len(kap); r = 1.0
    mins = lead_minors(Z)
    for j in range(m):
        nxt = kap[j + 1] if j + 1 < m else 0
        r = r * mins[j] ** (kap[j] - nxt)
    return r

def Phi_mc(kap, X, field, n=200000):
    U = haar(field, X.shape[0], n)
    Z = U @ X @ np.conj(np.transpose(U, (0, 2, 1)))
    v = minor_power(kap, Z)
    return v.mean(), v.std() / np.sqrt(n)

def jack_eval(kap, alpha, x):
    xs = sp.symbols(f'x0:{len(kap)}')
    P = jackP(kap, alpha)
    return float(P.subs(dict(zip(xs, x)))) / float(P.subs({s: 1 for s in xs}))

def herm(field, m):
    A = rng.normal(size=(m, m)) + (1j * rng.normal(size=(m, m)) if field == 'C' else 0)
    return (A + np.conj(A.T)) / 2

print("== 5.6: Phi_kappa(X) (Haar Monte Carlo) vs P_kappa(eig X)/P_kappa(1), alpha = 1/theta")
for field, alpha in [('R', 2), ('C', 1)]:
    for m in [2, 3]:
        X = herm(field, m)
        ev = np.linalg.eigvalsh(X)
        for kap in partitions(2, m) + partitions(3, m):
            mc, se = Phi_mc(kap, X, field)
            ex = jack_eval(kap, alpha, ev)
            print(f"{field} m={m} kappa={kap}: MC {mc:.5f} +- {se:.5f}, Jack {ex:.5f}, z={(mc-ex)/se:.2f}")
# negative control: wrong alpha
X = herm('R', 2); ev = np.linalg.eigvalsh(X)
mc, se = Phi_mc((2, 0), X, 'R')
print("negative control real m=2 kappa=(2): Jack at alpha=1 gives", jack_eval((2, 0), 1, ev), "vs MC", mc)

print("== 5.5: PSD sign and rank criterion, zonal at rank-one arguments")
for field, alpha in [('R', 2), ('C', 1)]:
    m = 3
    v = rng.normal(size=(m, 1)) + (1j * rng.normal(size=(m, 1)) if field == 'C' else 0)
    X = v @ np.conj(v.T)
    ev = np.clip(np.linalg.eigvalsh(X), 0, None)
    for kap in partitions(2, m):
        P = jack_eval(kap, alpha, ev) * float(zonalAtOne(sp.Integer(alpha), kap))
        print(f"{field} rank-one m=3 kappa={kap}: C = {P:.6f}; |v|^4 = {np.linalg.norm(v)**4:.6f}")
    w = rng.normal(size=(m, 2)) + (1j * rng.normal(size=(m, 2)) if field == 'C' else 0)
    X2 = w @ np.conj(w.T); ev2 = np.clip(np.linalg.eigvalsh(X2), 0, None)
    for kap in [(1, 1, 0), (1, 1, 1), (2, 1, 0)]:
        val = jack_eval(kap, alpha, ev2) * float(zonalAtOne(sp.Integer(alpha), kap))
        print(f"{field} rank-two PSD kappa={kap}: C = {val:.6g}")
    # indefinite rank two: C_(1,1,1) vanishes, C_(1,1) may be negative
    Y = np.diag([1.0, -2.0, 0.0])
    for kap in [(1, 1, 0), (1, 1, 1)]:
        val = jack_eval(kap, alpha, np.diag(Y)) * float(zonalAtOne(sp.Integer(alpha), kap))
        print(f"{field} diag(1,-2,0) kappa={kap}: C = {val:.6g}")

print("== FK XII.1.1 bound |Phi_kappa(X)| <= rho(X)^k on random Hermitian X")
worst = 0
for trial in range(300):
    m = 3; alpha = [2, 1][trial % 2]
    x = rng.normal(size=m)
    rho = np.max(np.abs(x))
    for kap in partitions(3, m) + partitions(4, m):
        r = abs(jack_eval(kap, alpha, x)) / rho ** sum(kap)
        worst = max(worst, r)
print("max |Phi|/rho^k over 300 random spectra, k=3,4:", worst)

print("== 6.2: int_K C(X^1/2 k Y k* X^1/2) dk = C(X) C(Y)/C(I), X PSD, Y Hermitian (indefinite)")
from scipy.linalg import sqrtm
for field, alpha in [('R', 2), ('C', 1)]:
    m = 2
    A = rng.normal(size=(m, m)) + (1j * rng.normal(size=(m, m)) if field == 'C' else 0)
    X = A @ np.conj(A.T); Y = herm(field, m)
    Xh = sqrtm(X)
    U = haar(field, m, 200000)
    Z = Xh @ U @ Y @ np.conj(np.transpose(U, (0, 2, 1))) @ Xh
    for kap in [(2, 0), (1, 1)]:
        c1 = float(zonalAtOne(sp.Integer(alpha), kap))
        # C on each Z via eigenvalues (exact Jack), averaged
        evs = np.linalg.eigvalsh(Z)
        xs = sp.symbols('x0:2'); P = jackP(kap, alpha); Pf = sp.lambdify(xs, P / P.subs({s: 1 for s in xs}))
        vals = c1 * Pf(evs[:, 0], evs[:, 1])
        lhs, se = vals.mean(), vals.std() / np.sqrt(len(vals))
        rhs = c1 * Pf(*np.linalg.eigvalsh(X)) * c1 * Pf(*np.linalg.eigvalsh(Y)) / c1
        print(f"{field} kappa={kap}: lhs {lhs:.5f} +- {se:.5f}, rhs {rhs:.5f}")
        if kap == (1, 1):
            # negative control: without the division by C(I)
            print(f"   negative control rhs*C(I) = {rhs * c1:.5f}")
