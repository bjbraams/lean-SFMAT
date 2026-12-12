"""Numerical checks of Layers 2-4 (Kober integrals, Riemann-Liouville of 1, Riesz shift, moments).

Measures: coordinate Lebesgue measure (x11, x22, Re/Im x12). Gamma functions of the cone in that
normalization: real m=2: sqrt(pi) G(a) G(a-1/2); complex m=2: pi G(a) G(a-1).
"""
import math
import mpmath as mp
import numpy as np
from scipy import integrate

mp.mp.dps = 30

def G2(a, field):
    if field == 'R':
        return mp.sqrt(mp.pi) * mp.gamma(a) * mp.gamma(a - mp.mpf(1) / 2)
    return mp.pi * mp.gamma(a) * mp.gamma(a - 1)

def h(field, m=2):
    th = 0.5 if field == 'R' else 1.0
    return 1 + th * (m - 1)

# ---------- m = 1 Kober ----------
def kober_m1():
    x, u, a, s = mp.mpf('1.7'), mp.mpf('0.3'), mp.mpf('1.4'), mp.mpf('0.6')
    left = x ** (-u - a) / mp.gamma(a) * mp.quad(lambda y: y ** u * (x - y) ** (a - 1) * y ** s, [0, x])
    left_pred = mp.gamma(u + s + 1) / mp.gamma(u + s + 1 + a) * x ** s
    u2, s2 = mp.mpf('1.1'), mp.mpf('0.2')
    right = x ** u2 / mp.gamma(a) * mp.quad(lambda y: y ** (-u2 - a) * (y - x) ** (a - 1) * y ** s2, [x, mp.inf])
    right_pred = mp.gamma(u2 - s2) / mp.gamma(u2 - s2 + a) * x ** s2
    wrong = mp.gamma(u + s) / mp.gamma(u + s + a) * x ** s   # v = u + s without h
    print("m=1 K+ :", mp.nstr(left, 15), mp.nstr(left_pred, 15), " (v=u+s gives", mp.nstr(wrong, 15), ")")
    print("m=1 K- :", mp.nstr(right, 15), mp.nstr(right_pred, 15))

# ---------- m = 2 left Kober, real ----------
def det2r(a11, a12, a22):
    return a11 * a22 - a12 * a12

def koberleft_real(X, u, a, s):
    x11, x12, x22 = X
    hh = h('R')
    def inner(y12, y22, y11):
        dY = det2r(y11, y12, y22)
        dXY = det2r(x11 - y11, x12 - y12, x22 - y22)
        if dY <= 0 or dXY <= 0:
            return 0.0
        return dY ** (u + s) * dXY ** (a - hh)
    def y12lo(y22, y11):
        r1 = math.sqrt(max(y11 * y22, 0)); r2 = math.sqrt(max((x11 - y11) * (x22 - y22), 0))
        return max(-r1, x12 - r2)
    def y12hi(y22, y11):
        r1 = math.sqrt(max(y11 * y22, 0)); r2 = math.sqrt(max((x11 - y11) * (x22 - y22), 0))
        return max(min(r1, x12 + r2), max(-r1, x12 - r2))
    val, err = integrate.tplquad(inner, 0, x11, 0, x22, y12lo, y12hi, epsabs=1e-12, epsrel=1e-10)
    dX = det2r(x11, x12, x22)
    res = dX ** (-u - a) * val / float(G2(a, 'R'))
    v = u + s + hh
    pred = float(G2(v, 'R') / G2(v + a, 'R')) * dX ** s
    return res, pred, err

# ---------- m = 2 left Kober, complex ----------
def koberleft_complex(X, u, a, s):
    x11, x12r, x12i, x22 = X
    hh = h('C')
    def integrand(vv, uu, y22, y11):
        dY = y11 * y22 - (uu * uu + vv * vv)
        dXY = (x11 - y11) * (x22 - y22) - ((x12r - uu) ** 2 + (x12i - vv) ** 2)
        if dY <= 0 or dXY <= 0:
            return 0.0
        return dY ** (u + s) * dXY ** (a - hh)
    def radii(y22, y11):
        return math.sqrt(max(y11 * y22, 0)), math.sqrt(max((x11 - y11) * (x22 - y22), 0))
    def ulo(y22, y11):
        r1, r2 = radii(y22, y11); return max(-r1, x12r - r2)
    def uhi(y22, y11):
        r1, r2 = radii(y22, y11); return max(min(r1, x12r + r2), ulo(y22, y11))
    def vlo(uu, y22, y11):
        r1, r2 = radii(y22, y11)
        w1 = math.sqrt(max(r1 * r1 - uu * uu, 0)); w2 = math.sqrt(max(r2 * r2 - (uu - x12r) ** 2, 0))
        return max(-w1, x12i - w2)
    def vhi(uu, y22, y11):
        r1, r2 = radii(y22, y11)
        w1 = math.sqrt(max(r1 * r1 - uu * uu, 0)); w2 = math.sqrt(max(r2 * r2 - (uu - x12r) ** 2, 0))
        return max(min(w1, x12i + w2), vlo(uu, y22, y11))
    opts = {'epsabs': 1e-11, 'epsrel': 1e-9, 'limit': 100}
    val, err = integrate.nquad(integrand, [lambda uu, y22, y11: (vlo(uu, y22, y11), vhi(uu, y22, y11)),
                                           lambda y22, y11: (ulo(y22, y11), uhi(y22, y11)),
                                           lambda y11: (0, x22), (0, x11)], opts=[opts] * 4)
    dX = x11 * x22 - (x12r ** 2 + x12i ** 2)
    res = dX ** (-u - a) * val / float(G2(a, 'C'))
    v = u + s + hh
    pred = float(G2(v, 'C') / G2(v + a, 'C')) * dX ** s
    return res, pred, err

# ---------- m = 2 right Kober via triangular coordinates Y = X + T T^H ----------
def koberright_real(X, u, a, s):
    x11, x12, x22 = X
    hh = h('R')
    def integrand(t21, t22, t11):
        w11, w12, w22 = t11 * t11, t11 * t21, t21 * t21 + t22 * t22
        dW = det2r(w11, w12, w22)
        dY = det2r(x11 + w11, x12 + w12, x22 + w22)
        jac = 4 * t11 ** 2 * t22
        return dY ** (s - u - a) * dW ** (a - hh) * jac
    val, err = integrate.tplquad(integrand, 0, np.inf, 0, np.inf, -np.inf, np.inf, epsabs=1e-12, epsrel=1e-10)
    dX = det2r(x11, x12, x22)
    res = dX ** u * val / float(G2(a, 'R'))
    v = u - s
    pred = float(G2(v, 'R') / G2(v + a, 'R')) * dX ** s
    return res, pred, err

def koberright_complex(X, u, a, s):
    x11, x12r, x12i, x22 = X
    hh = h('C')
    def integrand(ti, tr, t22, t11):
        w11 = t11 * t11; w12r, w12i = t11 * tr, -t11 * ti   # w12 = t11 * conj(t21)
        w22 = tr * tr + ti * ti + t22 * t22
        dW = w11 * w22 - (w12r ** 2 + w12i ** 2)
        dY = (x11 + w11) * (x22 + w22) - ((x12r + w12r) ** 2 + (x12i + w12i) ** 2)
        jac = 4 * t11 ** 3 * t22
        return dY ** (s - u - a) * dW ** (a - hh) * jac
    opts = {'epsabs': 1e-11, 'epsrel': 1e-9, 'limit': 100}
    val, err = integrate.nquad(integrand, [(-np.inf, np.inf), (-np.inf, np.inf), (0, np.inf), (0, np.inf)],
                               opts=[opts] * 4)
    dX = x11 * x22 - (x12r ** 2 + x12i ** 2)
    res = dX ** u * val / float(G2(a, 'C'))
    v = u - s
    pred = float(G2(v, 'C') / G2(v + a, 'C')) * dX ** s
    return res, pred, err

if __name__ == "__main__":
    kober_m1()
    X = (2.0, 0.5, 1.0)
    r = koberleft_real(X, 0.3, 2.5, 0.4)
    print("m=2 R K+ (u=0.3,a=2.5,s=0.4):", r)
    r = koberleft_real(X, 0.0, 2.5, 0.0)
    print("m=2 R I^a 1 / Delta^a = Gamma2(h)/Gamma2(a+h) (a=2.5):", r,
          " wrong h->1:", float(G2(1.0 + 0.5, 'R') / G2(1.0 + 0.5 + 2.5, 'R')) if False else
          float(mp.gamma(1) * mp.gamma(0.5) / (mp.gamma(3.5) * mp.gamma(3.0))))
    Xc = (2.0, 0.5, 0.3, 1.0)
    r = koberleft_complex(Xc, 0.3, 3.0, 0.4)
    print("m=2 C K+ (u=0.3,a=3,s=0.4):", r)
    r = koberright_real(X, 2.6, 2.5, 0.4)
    print("m=2 R K- (u=2.6,a=2.5,s=0.4):", r)
    r = koberright_complex(Xc, 3.6, 3.0, 0.4)
    print("m=2 C K- (u=3.6,a=3,s=0.4):", r)
