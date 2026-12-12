# Checks of the tube logarithm (4.1), the complex Laplace transform of Δ^(a-h) (4.3), the
# complementary minors of S^{-1} (4.3) and the inversion constant (4.2).
# Run: python3 -I checks_tube.py
import numpy as np, cmath
from math import gamma, pi, sqrt
from scipy import integrate
rng = np.random.default_rng(3)

def herm(m, d):
    A = rng.normal(size=(m, m)) + (1j*rng.normal(size=(m, m)) if d == 2 else 0)
    return (A + A.conj().T) / 2
def pd(m, d):
    A = rng.normal(size=(m, m)) + (1j*rng.normal(size=(m, m)) if d == 2 else 0)
    return A @ A.conj().T + 0.5*np.eye(m)

def tubelog(Z):
    S = (Z + Z.conj().T)/2; T = (Z - Z.conj().T)/(2j)
    tau = np.linalg.eigvals(np.linalg.solve(S, T))
    return np.log(np.linalg.det(S).real) + sum(cmath.log(1 + 1j*t) for t in tau)

# exp(tubeLogDet) = det; eigenvalues tau real; continuity along T -> 10 T where principal log jumps
for d in (1, 2):
    for m in (1, 2, 3, 4):
        S = pd(m, d); T = herm(m, d); Z = S + 1j*T
        tau = np.linalg.eigvals(np.linalg.solve(S, T))
        print(f"d={d} m={m}: |exp(L) - det Z| = {abs(cmath.exp(tubelog(Z)) - np.linalg.det(Z)):.2e}, max|Im tau| = {max(abs(tau.imag)):.1e}")
m, d = 3, 2
S = np.eye(3); T = np.diag([5.0, 4.0, 3.0]).astype(complex)
ts = np.linspace(0, 1, 2001); L = [tubelog(S + 1j*t*T) for t in ts]
P = [cmath.log(np.linalg.det(S + 1j*t*T)) for t in ts]
print("max step of tubeLogDet along the path:", max(abs(L[i+1]-L[i]) for i in range(2000)))
print("negative control: max step of principal log det:", max(abs(P[i+1]-P[i]) for i in range(2000)))
print("Im tubeLogDet at t=1:", L[-1].imag, " (sum arctan =", np.arctan(5)+np.arctan(4)+np.arctan(3), ")")

# 4.3 complex tube, m = 2 real: ∫ e^{-tr(Z X)} det^{a-h} dX = Γ_2(a) exp(-a L(Z)), Z = S + iT
a, h = 2.7, 1.5
S = np.array([[1.2, 0.3], [0.3, 0.8]]); T = np.array([[0.7, -0.4], [-0.4, 1.1]]); Z = S + 1j*T
def f(part):
    def g(b, c, x):
        D = x*c - b*b
        w = np.exp(-(Z[0,0]*x + Z[1,1]*c + 2*Z[0,1]*b)) * D**(a-h)
        return w.real if part == 0 else w.imag
    return g
R = 40
opts = dict(limit=200, epsabs=1e-12, epsrel=1e-10)
re_ = integrate.nquad(f(0), [lambda c, x: (-sqrt(x*c), sqrt(x*c)), (0, R), (0, R)], opts=[opts]*3)[0]
im_ = integrate.nquad(f(1), [lambda c, x: (-sqrt(x*c), sqrt(x*c)), (0, R), (0, R)], opts=[opts]*3)[0]
G2 = sqrt(pi)*gamma(a)*gamma(a-0.5)
print(f"4.3 tube m=2 real: integral {re_:.10f}{im_:+.10f}i, Γ_2(a) e^(-a L) {G2*cmath.exp(-a*tubelog(Z)):.10f}")

# Jacobi complementary minors: Δ_k(S^{-1}) = (trailing minor of order m-k of S) / Δ(S)
for d in (1, 2):
    m = 4; S = pd(m, d); Si = np.linalg.inv(S)
    errs = [abs(np.linalg.det(Si[:k, :k]) - np.linalg.det(S[k:, k:]) / np.linalg.det(S)) for k in range(1, m)]
    print(f"d={d} complementary minors max error {max(errs):.2e}")

# 4.2 inversion constant: the trace pairing <T,X> = sum_i t_ii x_ii + 2 sum_{i>j} Re(conj t_ij x_ij)
# doubles exactly n - m coordinate frequencies, so dξ = 2^{n-m} dT and the Fourier constant is
# 2^{n-m}/(2π)^n.  Check: for Gaussian g(X) = exp(-|X|_F^2/2), m = 2 real (n = 3), compute
# 2^{n-m}/(2π)^n ∫ ĝ(T) dT with ĝ(T) = ∫ e^{-i<T,X>} g(X) dX; the result must be g(0) = 1.
# Per coordinate: diagonal x has weight e^{-x^2/2}, off-diagonal b has weight e^{-b^2}
# (two entries); ĝ factorizes: diag sqrt(2π) e^{-t^2/2}; off-diagonal sqrt(π) e^{-(2t)^2/4}.
val = (2**1/(2*pi)**3) * (sqrt(2*pi)*sqrt(2*pi))**2 * (sqrt(pi)*sqrt(pi))
print(f"4.2 inversion constant m=2 real Gaussian: {val:.12f} (expect 1)")
val_c = (2**2/(2*pi)**4) * (sqrt(2*pi)*sqrt(2*pi))**2 * (sqrt(pi)*sqrt(pi))**2
print(f"4.2 inversion constant m=2 complex Gaussian: {val_c:.12f} (expect 1)")
