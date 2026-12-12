# Checks at named points (pre-review 1, C07): every sampled README Check names its case here.
# Run: python3 -I checks_named.py
import numpy as np, cmath, math
exec(open('checks_jacobians.py').read().split('for d in (1, 2):')[0])  # coords, herm, jac, ...

I = 1j
P = {1: np.array([[2, 1], [1, 3]], complex), 2: np.array([[2, I], [-I, 3]], complex)}
Q = {1: np.array([[1, .5], [.5, 2]], complex), 2: np.array([[1, .5 + .5*I], [.5 - .5*I, 2]], complex)}
C = {1: np.array([[1, 2], [0.5, -1]], complex), 2: np.array([[2, I], [0.5, 1 + I]], complex)}
T = {1: np.array([[1.3, 0], [0.4, 0.7]], complex), 2: np.array([[1.3, 0], [0.4 + 0.2*I, 0.7]], complex)}
s = np.array([0.8, -0.5])
def genpow(Y):
    return np.exp((s[0]-s[1])*np.log(Y[0, 0].real) + s[1]*np.log(np.linalg.det(Y).real))
for d in (1, 2):
    m = 2; h = 1 + d/2
    det = lambda M: np.linalg.det(M).real
    print(f"1.1 d={d}: det(PQP) = {det(P[d]@Q[d]@P[d]):.10g}, det(P)^2 det(Q) = {det(P[d])**2*det(Q[d]):.10g}")
    Tl = T[d]; Tu = Tl.conj().T
    print(f"1.3 d={d} s={tuple(s)} Y=Q: lower |diff| = {abs(genpow(Tl@Q[d]@Tl.conj().T)-genpow(Tl@Tl.conj().T)*genpow(Q[d])):.2e}, "
          f"upper (T^H) |diff| = {abs(genpow(Tu@Q[d]@Tu.conj().T)-genpow(Tu@Tu.conj().T)*genpow(Q[d])):.4g}")
    c = coords(P[d], d)
    Jc = jac(lambda v: coords(C[d]@herm(v, m, d)@C[d].conj().T, d), c)
    print(f"2.2 d={d} C={C[d].tolist()} at X=P: FD {Jc:.8g} vs |det C|^(2h) {abs(np.linalg.det(C[d]))**(2*h):.8g}")
    Ji = jac(lambda v: coords(np.linalg.inv(herm(v, m, d)), d), c)
    print(f"2.2 d={d} inversion at X=P: FD {Ji:.8g} vs det(P)^(-2h) {det(P[d])**(-2*h):.8g}")
    ct = lowcoords(Tl, d)
    Jt = jac(lambda v: coords(lowmat(v, m, d)@lowmat(v, m, d).conj().T, d), ct)
    pred = 4*1.3**(1+d)*0.7; wrong = 4*1.3**2*0.7
    print(f"2.3 d={d} T={Tl.tolist()}: FD {Jt:.8g} formula {pred:.8g} real-exponent control {wrong:.8g}")
# 2.5 pointwise log-coordinate identity at named u
for d in (1, 2):
    for u in [(0.9, -0.4), (1.1, 0.3, -0.8)]:
        m = len(u); h = 1 + d*(m-1)/2; x = np.exp(u)
        V = np.prod([abs(x[i]-x[j]) for i in range(m) for j in range(i+1, m)])
        lhs = V**d*np.exp((1-h)*sum(u))
        rhs = np.prod([abs(2*math.sinh((u[i]-u[j])/2)) for i in range(m) for j in range(i+1, m)])**d
        print(f"2.5 d={d} u={u}: {lhs:.12g} vs {rhs:.12g}")
# 4.1 exp(tubeLogDet) = det at named Z
def tubelog(Z):
    S = (Z + Z.conj().T)/2; Tm = (Z - Z.conj().T)/(2j)
    tau = np.linalg.eigvals(np.linalg.solve(S, Tm))
    return np.log(np.linalg.det(S).real) + sum(cmath.log(1 + 1j*t) for t in tau)
for d in (1, 2):
    S, Tm = P[d], C[d] + C[d].conj().T
    Z = S + 1j*Tm
    print(f"4.1 d={d} S=P, T=C+C^H: exp(tubeLogDet) {cmath.exp(tubelog(Z)):.10f} det {np.linalg.det(Z):.10f}")
