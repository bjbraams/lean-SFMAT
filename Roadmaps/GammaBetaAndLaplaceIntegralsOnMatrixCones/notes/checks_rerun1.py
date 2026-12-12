# Pre-review 1 reruns: C05 (2.4 chamber integral without the kink) and C06 (3.4 Monte Carlo).
# Run: python3 -I checks_rerun1.py
import numpy as np
from math import pi, sqrt, gamma
from scipy import integrate
for d in (1, 2):
    ch = integrate.dblquad(lambda y, x: np.exp(-x**4 - y**4)*(x - y)**d, -6, 6, -6, lambda x: x,
                           epsabs=1e-13, epsrel=1e-12)[0]
    # left side: X = [[x, b], [conj b, c]] with |b| = r; real: db = 2 dr; complex: 2 pi r dr
    def lhs_int(r, c, x):
        m_ = (x + c)/2; disc = np.sqrt(((x - c)/2)**2 + r**2)
        w = 2.0 if d == 1 else 2*pi*r
        return w*np.exp(-(m_ + disc)**4 - (m_ - disc)**4)
    # rotate: eigen-coordinates p = (x+c)/2, q = (x-c)/2, polar (q, r) -> exact radial form
    # use tplquad on a box; the integrand is smooth (no kink)
    L = integrate.tplquad(lhs_int, -4, 4, -4, 4, 0, 4, epsabs=1e-11, epsrel=1e-10)[0]
    print(f"2.4 d={d}: left side {L:.10f}, pi * chamber {pi*ch:.10f}")
def gm(s, m, d):
    s = np.broadcast_to(np.asarray(s, float), (m,))
    return pi**(d*m*(m-1)/4)*np.prod([gamma(s[j] - j*d/2) for j in range(m)])
a = (2.0, 2.5, 3.0); h = 1.5
rng = np.random.default_rng(2026); tot = 0.0; tot2 = 0.0; N = 0
for _ in range(100):
    n = 2_000_000
    x1, c1, b1 = rng.random(n), rng.random(n), rng.uniform(-1, 1, n)
    x2, c2, b2 = rng.random(n), rng.random(n), rng.uniform(-1, 1, n)
    D1 = x1*c1 - b1**2; D2 = x2*c2 - b2**2; E = (1 - x1 - x2)*(1 - c1 - c2) - (b1 + b2)**2
    ok = (D1 > 0) & (D2 > 0) & (E > 0) & (x1 + x2 < 1)
    v = 4*np.where(ok, np.abs(D1)**(a[0]-h)*np.abs(D2)**(a[1]-h)*np.abs(E)**(a[2]-h), 0)
    tot += v.sum(); tot2 += (v**2).sum(); N += n
mean = tot/N; se = sqrt(tot2/N - mean**2)/sqrt(N)
exact = np.prod([gm(t, 2, 1) for t in a])/gm(sum(a), 2, 1)
print(f"3.4 m=2 d=1 a={a} MC N={N}: {mean:.6e} ± {se:.1e} vs exact {exact:.7e} (z = {(mean-exact)/se:.2f})")
