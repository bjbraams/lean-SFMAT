# Numerical checks of the integral headlines (3.1-3.4, 4.3, 2.3, 2.5) at m = 1, 2, real and
# complex, against coordinate Lebesgue measure dX.  Run: python3 -I checks_integrals.py
import numpy as np
from math import gamma, pi, sqrt
from scipy import integrate
rng = np.random.default_rng(7)

def gm(s, m, d):  # coordinate gamma: pi^{(n-m)/2} prod Gamma(s_j - (j-1) d/2)
    s = np.broadcast_to(np.asarray(s, float), (m,))
    return pi**(d*m*(m-1)/4) * np.prod([gamma(s[j] - j*d/2) for j in range(m)])
def gm_fk(s, m, d):  # Faraut-Koranyi (trace-form volume): (2 pi)^{(n-r)/2} prod Gamma
    s = np.broadcast_to(np.asarray(s, float), (m,))
    return (2*pi)**(d*m*(m-1)/4) * np.prod([gamma(s[j] - j*d/2) for j in range(m)])

opts = dict(limit=100, epsabs=1e-9, epsrel=1e-7)
def nq(f, ranges): return integrate.nquad(f, ranges, opts=[opts]*len(ranges))[0]
R = 40.0

# ---- 3.1 vector gamma, m = 2: Δ_s(X) = x11^{s1-s2} det^{s2}, d_*X = det^{-h} dX
for d in (1, 2):
    m, h = 2, 1 + d/2
    for s in [(2.3, 1.9), (1.7, 2.6), (3.0, 3.0)]:
        if d == 1:
            f = lambda b, c, a: np.exp(-a-c) * a**(s[0]-s[1]) * (a*c-b*b)**(s[1]-h)
            val = nq(f, [lambda c, a: (-sqrt(a*c), sqrt(a*c)), (0, R), (0, R)])
        else:  # off-diagonal z in polar coordinates, area element 2 pi rho drho
            f = lambda r, c, a: 2*pi*r*np.exp(-a-c) * a**(s[0]-s[1]) * (a*c-r*r)**(s[1]-h)
            val = nq(f, [lambda c, a: (0, sqrt(a*c)), (0, R), (0, R)])
        print(f"3.1 d={d} s={s}: integral {val:.10g}  coord formula {gm(s,2,d):.10g}  "
              f"FK formula {gm_fk(s,2,d):.10g} (ratio {gm_fk(s,2,d)/gm(s,2,d):.6f})")

# identification with TauCeti.multivariateGamma p a = pi^{p(p-1)/4} prod_{i<p} Gamma(a - i/2)
for p, a in [(1, 1.3), (2, 2.2), (3, 4.1)]:
    tc = pi**(p*(p-1)/4) * np.prod([gamma(a - i/2) for i in range(p)])
    print(f"multivariateGamma p={p} a={a}: {tc:.10g} vs coord real {gm(a,p,1):.10g}")
# recurrence Γ_m(a+1)/Γ_m(a) = prod (a - θ(j-1))
for d in (1, 2):
    for m in (1, 2, 3):
        a = 3.7; th = d/2
        print(f"recurrence d={d} m={m}: {gm(a+1,m,d)/gm(a,m,d):.10g} vs {np.prod([a-th*j for j in range(m)]):.10g}")

# ---- 4.3 Laplace of Δ_s at non-diagonal S, m = 2
def genpow2(X, s):
    return X[0,0]**(s[0]-s[1]) * np.linalg.det(X).real**s[1]
for d in (1, 2):
    h = 1 + d/2; s = (2.4, 1.8)
    if d == 1:
        S = np.array([[1.3, 0.4], [0.4, 0.9]])
        f = lambda b, c, a: np.exp(-(S[0,0]*a + S[1,1]*c + 2*S[0,1]*b)) * a**(s[0]-s[1]) * (a*c-b*b)**(s[1]-h)
        val = nq(f, [lambda c, a: (-sqrt(a*c), sqrt(a*c)), (0, R), (0, R)])
    else:
        S = np.array([[1.3, 0.4+0.3j], [0.4-0.3j, 0.9]])
        # tr(S X) with X = [[a, conj z],[z, c]], z = x + i y: s11 a + s22 c + 2 Re(S01 z)
        def f(y, x, c, a):
            return np.exp(-(1.3*a + 0.9*c + 2*(0.4*x - 0.3*y))) * a**(s[0]-s[1]) * (a*c-x*x-y*y)**(s[1]-h)
        val = nq(f, [lambda x, c, a: (-sqrt(max(a*c-x*x, 0)), sqrt(max(a*c-x*x, 0))),
                     lambda c, a: (-sqrt(a*c), sqrt(a*c)), (0, 30), (0, 30)])
    Si = np.linalg.inv(S)
    pred = gm(s, 2, d) * genpow2(Si, s).real
    wrong = gm(s, 2, d) * genpow2(S, (-s[0], -s[1])).real  # Δ_{-s}(S): wrong for vector s
    print(f"4.3 d={d}: integral {val:.10g}  Γ(s)Δ_s(S^-1) {pred:.10g}  negative control Γ(s)Δ_(-s)(S) {wrong:.10g}")

# ---- 3.2 beta first kind, scalar m = 2 real and complex; vector m = 2 real
def beta_int(a, b, d, vec=False):
    h = 1 + d/2
    if vec: (p1, p2), (q1, q2) = a, b
    else: p1 = p2 = a; q1 = q2 = b
    if d == 1:
        def f(bb, c, x):
            D = x*c - bb*bb; E = (1-x)*(1-c) - bb*bb
            if D <= 0 or E <= 0: return 0.0
            return x**(p1-p2) * D**(p2-h) * (1-x)**(q1-q2) * E**(q2-h)
        return nq(f, [lambda c, x: (-sqrt(min(x*c, (1-x)*(1-c))), sqrt(min(x*c, (1-x)*(1-c)))), (0, 1), (0, 1)])
    def f(r, c, x):
        D = x*c - r*r; E = (1-x)*(1-c) - r*r
        if D <= 0 or E <= 0: return 0.0
        return 2*pi*r * x**(p1-p2) * D**(p2-h) * (1-x)**(q1-q2) * E**(q2-h)
    return nq(f, [lambda c, x: (0, sqrt(min(x*c, (1-x)*(1-c)))), (0, 1), (0, 1)])
for d in (1, 2):
    a, b = 2.6, 3.1
    print(f"3.2 d={d} scalar: {beta_int(a,b,d):.10g} vs {gm(a,2,d)*gm(b,2,d)/gm(a+b,2,d):.10g}")
p, q = (2.7, 1.9), (2.2, 2.9)
val = beta_int(p, q, 1, vec=True)
pq = (p[0]+q[0], p[1]+q[1])
print(f"3.2 d=1 vector p={p} q={q}: {val:.10g} vs {gm(p,2,1)*gm(q,2,1)/gm(pq,2,1):.10g}")
# scaled form, m = 2 real, X0 = [[2, .5],[.5, 1]] : multiply by Δ(X0)^{a+b-h}
a, b, h = 2.6, 3.1, 1.5
X0 = np.array([[2.0, 0.5], [0.5, 1.0]])
def fsc(bb, c, x):
    U = np.array([[x, bb], [bb, c]]); D = np.linalg.det(U); E = np.linalg.det(X0 - U)
    if D <= 0 or E <= 0 or x <= 0 or X0[0,0]-x <= 0: return 0.0
    return D**(a-h) * E**(b-h)
val = nq(fsc, [(-2, 2), (0, 1), (0, 2)])
print(f"3.2 scaled d=1: {val:.8g} vs {gm(a,2,1)*gm(b,2,1)/gm(a+b,2,1)*np.linalg.det(X0)**(a+b-h):.8g}")

# vector scaled form, m = 2 real: ∫_{0<Y<X0} Δ_{p-h}(Y) Δ_{q-h}(X0-Y) dY = B(p,q) Δ_{p+q-h}(X0)
p, q = (2.7, 1.9), (2.2, 2.9)
def fvs(bb, c, x):
    U = np.array([[x, bb], [bb, c]]); V = X0 - U
    D = np.linalg.det(U); E = np.linalg.det(V)
    if D <= 0 or E <= 0 or x <= 0 or V[0,0] <= 0: return 0.0
    return x**(p[0]-p[1]) * D**(p[1]-h) * V[0,0]**(q[0]-q[1]) * E**(q[1]-h)
val = nq(fvs, [(-2, 2), (0, 1), (0, 2)])
pq = (p[0]+q[0], p[1]+q[1])
pred = gm(p,2,1)*gm(q,2,1)/gm(pq,2,1) * X0[0,0]**(pq[0]-pq[1]) * np.linalg.det(X0)**(pq[1]-h)
print(f"3.2 vector scaled d=1: {val:.8g} vs {pred:.8g}")

# ---- 3.3 beta second kind m = 2 real and complex
for d in (1, 2):
    a, b = 2.6, 3.1; h = 1 + d/2
    if d == 1:
        f = lambda bb, c, x: (x*c-bb*bb)**(a-h) * ((1+x)*(1+c)-bb*bb)**(-a-b)
        val = nq(f, [lambda c, x: (-sqrt(x*c), sqrt(x*c)), (0, np.inf), (0, np.inf)])
    else:
        f = lambda r, c, x: 2*pi*r*(x*c-r*r)**(a-h) * ((1+x)*(1+c)-r*r)**(-a-b)
        val = nq(f, [lambda c, x: (0, sqrt(x*c)), (0, np.inf), (0, np.inf)])
    print(f"3.3 d={d}: {val:.10g} vs {gm(a,2,d)*gm(b,2,d)/gm(a+b,2,d):.10g}")

# ---- 3.4 Dirichlet m = 1 (k = 2) by quadrature; m = 2 real (k = 2) by Monte Carlo
a = (1.7, 2.3, 1.4)
f = lambda y, x: x**(a[0]-1) * y**(a[1]-1) * (1-x-y)**(a[2]-1)
val = nq(f, [lambda x: (0, 1-x), (0, 1)])
print(f"3.4 m=1: {val:.10g} vs {np.prod([gamma(t) for t in a])/gamma(sum(a)):.10g}")
a = (2.0, 2.5, 3.0); h = 1.5; N = 4_000_000
tot = 0.0
for _ in range(5):
    U = rng.uniform(size=(N, 6)); U[:, 1] = 2*U[:, 1]-1; U[:, 4] = 2*U[:, 4]-1
    d1 = U[:,0]*U[:,2]-U[:,1]**2; d2 = U[:,3]*U[:,5]-U[:,4]**2
    r11 = 1-U[:,0]-U[:,3]; r22 = 1-U[:,2]-U[:,5]; r12 = -U[:,1]-U[:,4]
    d3 = r11*r22-r12**2
    ok = (d1 > 0) & (d2 > 0) & (d3 > 0) & (r11 > 0) & (U[:,0] > 0) & (U[:,3] > 0)
    w = np.where(ok, np.abs(d1)**(a[0]-h)*np.abs(d2)**(a[1]-h)*np.abs(d3)**(a[2]-h), 0.0)
    tot += 4.0 * w.mean()
mc = tot/5
print(f"3.4 m=2 real MC: {mc:.6g} vs {np.prod([gm(t,2,1) for t in a])/gm(sum(a),2,1):.6g}")

# ---- 2.3 spectral constant (ordered chamber): m! pi^{(n-m)/2} prod Γ(1+θ)/Γ(1+jθ)
def cm(m, d):
    th = d/2; from math import factorial
    return factorial(m) * pi**(d*m*(m-1)/4) * np.prod([gamma(1+th)/gamma(1+j*th) for j in range(1, m+1)])
# test with the invariant f(X) = exp(-tr X^4), m = 2, d = 1, 2
for d in (1, 2):
    if d == 1:
        g = lambda b, c, a: np.exp(-(a**4 + c**4 + 2*b*b*(a*a+c*c+a*c) + 2*b*b*(a*c) - 2*a*c*b*b + b**4*2))
        # tr X^4 for X=[[a,b],[b,c]]: (a^2+b^2)^2 + 2 b^2 (a+c)^2 + (b^2+c^2)^2
        g = lambda b, c, a: np.exp(-((a*a+b*b)**2 + 2*b*b*(a+c)**2 + (b*b+c*c)**2))
        lhs = nq(g, [(-4, 4), (-4, 4), (-4, 4)])
    else:
        g = lambda r, c, a: 2*pi*r*np.exp(-((a*a+r*r)**2 + 2*r*r*(a+c)**2 + (r*r+c*c)**2))
        lhs = nq(g, [(0, 4), (-4, 4), (-4, 4)])
    rhs = cm(2, d) * nq(lambda y, x: np.exp(-(x**4+y**4)) * abs(x-y)**d, [lambda x: (-4, x), (-4, 4)])
    print(f"2.3 d={d} m=2 tr X^4 test: {lhs:.10g} vs c_2 * chamber {rhs:.10g} (c_2 = {cm(2,d):.8g})")

# ---- 2.5 polar: E|det(A*A)|^t under density pi^{-dlm/2} e^{-tr A*A} = Γ_m(lθ+t)/Γ_m(lθ)
for d in (1, 2):
    for (l, m) in [(1, 1), (3, 2), (2, 2)]:
        t = 0.7; N = 2_000_000; th = d/2
        A = rng.normal(scale=sqrt(0.5), size=(N, l, m))
        if d == 2: A = A + 1j*rng.normal(scale=sqrt(0.5), size=(N, l, m))
        G = np.einsum('nki,nkj->nij', A.conj(), A)
        mc = np.mean(np.linalg.det(G).real**t)
        print(f"2.5 d={d} l={l} m={m}: MC {mc:.5g} vs Γ_m(lθ+t)/Γ_m(lθ) {gm(l*th+t,m,d)/gm(l*th,m,d):.5g}")
