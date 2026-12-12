# Numerical checks of the Jacobian headlines (2.1, 2.2, 2.4, 1.4-1.6) at m = 1, 2, 3,
# real (d = 1) and complex (d = 2).  Coordinates: real diagonal, real and imaginary parts of
# the strictly lower entries (coordinate Lebesgue dX).  Run: python3 -I checks_jacobians.py
import numpy as np
rng = np.random.default_rng(1)

def coords(X, d):
    m = X.shape[0]; c = [X[i, i].real for i in range(m)]
    for i in range(m):
        for j in range(i):
            c.append(X[i, j].real)
            if d == 2: c.append(X[i, j].imag)
    return np.array(c)

def herm(c, m, d):
    X = np.zeros((m, m), complex); k = m
    for i in range(m): X[i, i] = c[i]
    for i in range(m):
        for j in range(i):
            z = c[k]; k += 1
            if d == 2: z = z + 1j * c[k]; k += 1
            X[i, j] = z; X[j, i] = np.conj(z)
    return X

def jac(F, c, eps=1e-6):
    n = len(c); J = np.zeros((len(F(c)), n))
    for k in range(n):
        e = np.zeros(n); e[k] = eps
        J[:, k] = (F(c + e) - F(c - e)) / (2 * eps)
    return abs(np.linalg.det(J))

def randpd(m, d):
    A = rng.normal(size=(m, m)) + (1j * rng.normal(size=(m, m)) if d == 2 else 0)
    return A @ A.conj().T + m * np.eye(m)

def lowcoords(T, d):
    m = T.shape[0]; c = [T[i, i].real for i in range(m)]
    for i in range(m):
        for j in range(i):
            c.append(T[i, j].real)
            if d == 2: c.append(T[i, j].imag)
    return np.array(c)

def lowmat(c, m, d):
    T = np.zeros((m, m), complex); k = m
    for i in range(m): T[i, i] = c[i]
    for i in range(m):
        for j in range(i):
            z = c[k]; k += 1
            if d == 2: z = z + 1j * c[k]; k += 1
            T[i, j] = z
    return T

for d in (1, 2):
    for m in (1, 2, 3):
        h = 1 + d * (m - 1) / 2
        X = randpd(m, d); c = coords(X, d); det = np.linalg.det(X).real
        # congruence: Jacobian |det g|^{2h}
        g = rng.normal(size=(m, m)) + (1j * rng.normal(size=(m, m)) if d == 2 else 0)
        Jc = jac(lambda v: coords(g @ herm(v, m, d) @ g.conj().T, d), c)
        print(f"d={d} m={m} congruence  {Jc:.8g}  |det g|^(2h) = {abs(np.linalg.det(g))**(2*h):.8g}")
        # inversion: Jacobian Δ^{-2h}
        Ji = jac(lambda v: coords(np.linalg.inv(herm(v, m, d)), d), c)
        print(f"d={d} m={m} inversion   {Ji:.8g}  Δ^(-2h) = {det**(-2*h):.8g}")
        # triangular: dX = 2^m prod t_ii^{1 + d(m - i)} dT (one-based i)
        T = np.linalg.cholesky(X); ct = lowcoords(T, d)
        Jt = jac(lambda v: coords(lowmat(v, m, d) @ lowmat(v, m, d).conj().T, d), ct)
        pred = 2**m * np.prod([T[i, i].real**(1 + d * (m - 1 - i)) for i in range(m)])
        print(f"d={d} m={m} triangular  {Jt:.8g}  formula = {pred:.8g}")
        # negative control: the real exponent p - i applied in the complex case
        wrong = 2**m * np.prod([T[i, i].real**(m - i) for i in range(m)])
        if d == 2 and m > 1: print(f"      negative control (real exponents) {wrong:.8g}")
        # generalized power under lower congruence; leading minors
        s = rng.normal(size=m) + 1j * rng.normal(size=m)
        def genpow(Y):
            out = 1.0 + 0j
            for j in range(m):
                sj1 = s[j + 1] if j + 1 < m else 0
                out *= np.exp((s[j] - sj1) * np.log(np.linalg.det(Y[:j+1, :j+1]).real))
            return out
        Y = randpd(m, d); L = np.linalg.cholesky(randpd(m, d))
        lhs = genpow(L @ Y @ L.conj().T); rhs = genpow(L @ L.conj().T) * genpow(Y)
        tri = np.prod([np.exp(2 * s[i] * np.log(T[i, i].real)) for i in range(m)])
        print(f"      genPow congruence |diff| = {abs(lhs-rhs):.2e}; genPow(TT*) vs prod t^(2s) |diff| = {abs(genpow(X)-tri):.2e}")
        # negative control: upper triangular congruence breaks multiplicativity (m >= 2)
        if m > 1:
            U = L.conj().T
            print(f"      negative control upper: |diff| = {abs(genpow(U @ Y @ U.conj().T) - genpow(U @ U.conj().T)*genpow(Y)):.3e}")
        # determinant law and swap of spectra
        P = randpd(m, d); Q = randpd(m, d)
        print(f"      det(PQP) - det(P)^2 det(Q) = {abs(np.linalg.det(P@Q@P) - np.linalg.det(P)**2*np.linalg.det(Q)):.2e}")
        def sq(A):
            w, V = np.linalg.eigh(A); return V @ np.diag(np.sqrt(w)) @ V.conj().T
        e1 = np.sort(np.linalg.eigvalsh(sq(P) @ Q @ sq(P))); e2 = np.sort(np.linalg.eigvalsh(sq(Q) @ P @ sq(Q)))
        print(f"      spectra of P^1/2 Q P^1/2 and Q^1/2 P Q^1/2 differ by {np.max(abs(e1-e2)):.2e}")

# 2.4 logarithmic coordinates: radial density c * |V(x)|^d prod x^{-h} dx at x = e^u, times e^{sum u}
for d in (1, 2):
    for m in (2, 3):
        h = 1 + d * (m - 1) / 2; u = rng.normal(size=m); x = np.exp(u)
        lhs = np.prod([abs(x[i]-x[j])**d for i in range(m) for j in range(i+1, m)]) * np.prod(x**(-h)) * np.exp(u.sum())
        rhs = np.prod([abs(2*np.sinh((u[i]-u[j])/2))**d for i in range(m) for j in range(i+1, m)])
        print(f"log coords d={d} m={m}: {lhs:.10g} vs {rhs:.10g}")
