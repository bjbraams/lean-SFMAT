# Fast versions of the m = 2 integral checks (4.3, 3.2, 3.3, 3.4, 2.4, 2.6), real (d = 1) and
# complex (d = 2), against coordinate Lebesgue measure dX.  Vectorized tensor Gauss rules in the
# coordinates X = [[x, b], [conj b, c]]:
#   d = 1: b = sqrt(x c) u, u in (-1, 1), db = sqrt(x c) du, det X = x c (1 - u^2);
#   d = 2: b = sqrt(x c t) e^{i phi}, t in (0, 1), dRe b dIm b = (x c / 2) dt dphi,
#          det X = x c (1 - t).
# Run: python3 -I checks_integrals2.py
import numpy as np
from math import gamma, pi, sqrt
from scipy.special import roots_genlaguerre, roots_jacobi, roots_legendre
rng = np.random.default_rng(11)

def gm(s, m, d):
    s = np.broadcast_to(np.asarray(s, float), (m,))
    return pi**(d*m*(m-1)/4) * np.prod([gamma(s[j] - j*d/2) for j in range(m)])

def leg(n, a, b):
    x, w = roots_legendre(n)
    return (a + b)/2 + (b - a)/2*x, (b - a)/2*w

# ---- 4.3: ∫ e^{-tr(S X)} Δ_s(X) Δ(X)^{-h} dX = Γ_m(s) Δ_s(S^{-1}), m = 2
def laplace_vec(S, s, d, n=60):
    h = 1 + d/2
    ax = s[0] - h + 1 + d/2 - 1 + 0.0  # exponent of x besides Laguerre weight: see below
    # integrand in (x, c, angular): x^{s1-s2} (x c)^{s2-h} * Jacobian
    # d = 1: Jacobian sqrt(xc), angular weight (1-u^2)^{s2-h}
    # d = 2: Jacobian xc/2,   angular weight (1-t)^{s2-h}
    J = 0.5 if d == 1 else 1.0
    px = s[0] - s[1] + s[1] - h + J
    pc = s[1] - h + J
    xg, xw = roots_genlaguerre(n, px)
    cg, cw = roots_genlaguerre(n, pc)
    if d == 1:
        ug, uw = roots_jacobi(n, s[1] - h, s[1] - h)
        X, C, U = np.meshgrid(xg, cg, ug, indexing='ij')
        W = xw[:, None, None]*cw[None, :, None]*uw[None, None, :]
        B = np.sqrt(X*C)*U
        F = np.exp(-(S[0, 0] - 1)*X - (S[1, 1] - 1)*C - 2*S[0, 1].real*B)
        return np.sum(W*F)
    tg, tw = roots_jacobi(n, s[1] - h, 0)  # weight (1-t)^{s2-h} on (-1,1)
    tg = (tg + 1)/2; tw = tw/2**(s[1] - h + 1)
    phg = np.linspace(0, 2*pi, 64, endpoint=False); phw = np.full(64, 2*pi/64)
    X, C, T, P = np.meshgrid(xg, cg, tg, phg, indexing='ij')
    W = (xw[:, None, None, None]*cw[None, :, None, None]*tw[None, None, :, None]
         * phw[None, None, None, :]) / 2
    B = np.sqrt(X*C*T)*np.exp(1j*P)
    F = np.exp(-(S[0, 0] - 1)*X - (S[1, 1] - 1)*C - 2*(S[1, 0]*B).real)
    return np.sum(W*F).real

def Ds(s, M):
    return np.linalg.det(M[:1, :1]).real**(s[0] - s[1]) * np.linalg.det(M).real**s[1]

for d, S in [(1, np.array([[1.3, 0.4], [0.4, 0.9]])),
             (2, np.array([[1.3, 0.4 + 0.3j], [0.4 - 0.3j, 0.9]]))]:
    s = (2.4, 1.8)
    val = laplace_vec(S, s, d)
    pred = gm(s, 2, d)*Ds(s, np.linalg.inv(S))
    wrong = gm(s, 2, d)*Ds((-s[0], -s[1]), S)
    print(f"4.3 d={d}: integral {val:.10g}  Γ(s)Δ_s(S^-1) {pred:.10g}  "
          f"negative control Γ(s)Δ_(-s)(S) {wrong:.10g}")

# ---- 3.2, 3.3: region integrals by tensor Gauss-Legendre after smoothing substitutions
def region_beta(fun, d, n=120, Xmax=None):
    # integrate fun(x, c, b) over 0 < U < X0 (X0 = I by default) in coordinates, where
    # U = [[x, b], [conj b, c]];  b ranges over |b|^2 < min(xc, (1-x)(1-c)) style region:
    # we integrate over the full box with |b| <= sqrt(x c) and mask by I - U > 0.
    xg, xw = leg(n, 0, 1)
    if d == 1:
        ug, uw = leg(n, -1, 1)
        X, C, U = np.meshgrid(xg, xg, ug, indexing='ij')
        W = xw[:, None, None]*xw[None, :, None]*uw[None, None, :]
        B = np.sqrt(X*C)*U
        J = np.sqrt(X*C)
    else:
        ug, uw = leg(n, 0, 1)
        X, C, U = np.meshgrid(xg, xg, ug, indexing='ij')
        W = xw[:, None, None]*xw[None, :, None]*uw[None, None, :]*2*pi
        B = np.sqrt(X*C*U)  # phase irrelevant for these integrands
        J = X*C/2
    return np.sum(W*J*fun(X, C, B))

def beta_first(p, q, d, X0=np.eye(2)):
    h = 1 + d/2
    def f(x, c, b):
        D = x*c - np.abs(b)**2
        V11, V22 = X0[0, 0] - x, X0[1, 1] - c
        E = V11*V22 - np.abs(X0[0, 1] - b)**2
        ok = (D > 0) & (E > 0) & (V11 > 0)
        D = np.where(ok, D, 1.0); E = np.where(ok, E, 1.0); V11 = np.where(ok, V11, 1.0)
        val = x**(p[0] - p[1]) * D**(p[1] - h) * V11**(q[0] - q[1]) * E**(q[1] - h)
        return np.where(ok, val, 0.0)
    return f

# Box parametrization above assumes X0 = I (x, c in (0, 1)); for X0 != I rescale by Gauss over
# (0, X0_11) x (0, X0_22) with b real (d = 1) on the full disc |b| < sqrt(x c).
def scaled_beta_real(p, q, X0, n=160):
    h = 1.5
    xg, xw = leg(n, 0, X0[0, 0]); cg, cw = leg(n, 0, X0[1, 1]); ug, uw = leg(n, -1, 1)
    X, C, U = np.meshgrid(xg, cg, ug, indexing='ij')
    W = xw[:, None, None]*cw[None, :, None]*uw[None, None, :]
    B = np.sqrt(X*C)*U
    return np.sum(W*np.sqrt(X*C)*beta_first(p, q, 1, X0)(X, C, B))

for d in (1, 2):
    a, b = 2.6, 3.1
    for n in (100, 160):
        val = region_beta(beta_first((a, a), (b, b), d), d, n)
        print(f"3.2 d={d} scalar a={a} b={b} n={n}: {val:.8g} vs {gm(a,2,d)*gm(b,2,d)/gm(a+b,2,d):.8g}")
p, q = (2.7, 1.9), (2.9, 2.2)
pq = (p[0] + q[0], p[1] + q[1])
for n in (100, 160):
    val = region_beta(beta_first(p, q, 1), 1, n)
    print(f"3.2 d=1 vector p={p} q={q} n={n}: {val:.8g} vs {gm(p,2,1)*gm(q,2,1)/gm(pq,2,1):.8g}")
X0 = np.array([[2.0, 0.5], [0.5, 1.0]])
val = scaled_beta_real(p, q, X0)
pred = gm(p, 2, 1)*gm(q, 2, 1)/gm(pq, 2, 1)*Ds(pq, X0)*np.linalg.det(X0)**(-1.5)
print(f"3.2 d=1 vector scaled at X0: {val:.8g} vs {pred:.8g}")
val = scaled_beta_real((2.6, 2.6), (3.1, 3.1), X0)
pred = gm(2.6, 2, 1)*gm(3.1, 2, 1)/gm(5.7, 2, 1)*np.linalg.det(X0)**(5.7 - 1.5)
print(f"3.2 d=1 scalar scaled at X0: {val:.8g} vs {pred:.8g}")

# ---- 3.3 beta prime: ∫_Ω Δ(T)^{a-h} Δ(I+T)^{-(a+b)} dT, with x = y/(1-y), c = z/(1-z)
def beta_prime(a, b, d, n=160):
    h = 1 + d/2
    yg, yw = leg(n, 0, 1)
    ug, uw = (leg(n, -1, 1) if d == 1 else leg(n, 0, 1))
    Y, Z, U = np.meshgrid(yg, yg, ug, indexing='ij')
    W = yw[:, None, None]*yw[None, :, None]*uw[None, None, :]
    X = Y/(1 - Y); C = Z/(1 - Z); jac = 1/(1 - Y)**2/(1 - Z)**2
    if d == 1:
        B2 = X*C*U**2; J = np.sqrt(X*C); D = X*C*(1 - U**2)
    else:
        B2 = X*C*U; J = X*C/2*2*pi; D = X*C*(1 - U)
    E = (1 + X)*(1 + C) - B2
    return np.sum(W*jac*J*D**(a - h)*E**(-(a + b)))
for d in (1, 2):
    a, b = 2.6, 3.1
    for n in (120, 200):
        print(f"3.3 d={d} n={n}: {beta_prime(a, b, d, n):.8g} vs {gm(a,2,d)*gm(b,2,d)/gm(a+b,2,d):.8g}")

# ---- 3.4 Dirichlet m = 2 real, k = 2, Monte Carlo on the box (0,1)^2 x (-1,1) per variable
a = (2.0, 2.5, 3.0); h = 1.5; N = 4_000_000
def unif(N):
    x = rng.random(N); c = rng.random(N); b = rng.uniform(-1, 1, N)
    return x, c, b
x1, c1, b1 = unif(N); x2, c2, b2 = unif(N)
D1 = x1*c1 - b1**2; D2 = x2*c2 - b2**2
E = (1 - x1 - x2)*(1 - c1 - c2) - (b1 + b2)**2
ok = (D1 > 0) & (D2 > 0) & (E > 0) & (x1 + x2 < 1)
vals = np.where(ok, np.abs(D1)**(a[0] - h)*np.abs(D2)**(a[1] - h)*np.abs(E)**(a[2] - h), 0)
mc = 4*np.mean(vals); se = 4*np.std(vals)/sqrt(N)
print(f"3.4 m=2 d=1 MC: {mc:.6g} ± {se:.2g} vs {np.prod([gm(t,2,1) for t in a])/gm(sum(a),2,1):.6g}")

# ---- 2.4 spectral constant with f = exp(-tr X^4): ∫ f dX = c_2 ∫_{x1>x2} e^{-x1^4-x2^4} |x1-x2|^d
def c2(d):
    th = d/2
    return 2*pi**(th)*gamma(1 + th)/gamma(1 + th)*gamma(1 + th)/gamma(1 + 2*th)
for d in (1, 2):
    n = 200
    xg, xw = leg(n, -3.5, 3.5); rg, rw = leg(n, 0, 3.5)
    X, C, R = np.meshgrid(xg, xg, rg, indexing='ij')
    W = xw[:, None, None]*xw[None, :, None]*rw[None, None, :]
    # eigenvalues of [[x, r], [r, c]] (|b| = r): tr X^4 = l1^4 + l2^4
    m_ = (X + C)/2; disc = np.sqrt(((X - C)/2)**2 + R**2)
    t4 = (m_ + disc)**4 + (m_ - disc)**4
    meas = 2.0 if d == 1 else 2*pi*R  # d = 1: b in (-r, r) symmetric -> factor 2
    lhs = np.sum(W*meas*np.exp(-t4))
    g, w = leg(400, -3.5, 3.5)
    A, Bv = np.meshgrid(g, g, indexing='ij'); WW = w[:, None]*w[None, :]
    rhs = c2(d)*np.sum(WW*np.where(A > Bv, np.exp(-A**4 - Bv**4)*np.abs(A - Bv)**d, 0))
    print(f"2.4 d={d} m=2 tr X^4 test: {lhs:.8g} vs c_2 * chamber {rhs:.8g} (c_2 = {c2(d):.8g})")

# ---- 2.6 polar: E det(A*A)^t under density pi^{-dlm/2} e^{-tr A*A} = Γ_m(lθ+t)/Γ_m(lθ)
for d in (1, 2):
    for (l, m) in [(1, 1), (2, 2), (3, 2)]:
        t = 0.7; N = 2_000_000; th = d/2
        A = rng.normal(scale=sqrt(0.5), size=(N, l, m))
        if d == 2: A = A + 1j*rng.normal(scale=sqrt(0.5), size=(N, l, m))
        G = np.einsum('nki,nkj->nij', A.conj(), A)
        v = np.linalg.det(G).real**t
        print(f"2.6 d={d} l={l} m={m}: MC {np.mean(v):.5g} ± {np.std(v)/sqrt(N):.1g} vs "
              f"Γ_m(lθ+t)/Γ_m(lθ) {gm(l*th+t,m,d)/gm(l*th,m,d):.5g}")
