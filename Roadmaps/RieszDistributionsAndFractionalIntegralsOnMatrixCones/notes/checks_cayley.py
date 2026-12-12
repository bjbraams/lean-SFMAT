"""Checks of the Cayley operator of Layer 1.

D_ij is the derivative along selfAdjointPart(E_ij) plus I times the derivative along
selfAdjointPart(I E_ij) (the definition `partialD` of Suggested.lean), and
cayley = sum_pi sign(pi) prod_i D_{i, pi i}.
Real coordinates: x_ii, and for i < j the entry x_ij = u_ij (+ I v_ij over C).
"""
import itertools
import sympy as sp

def sign(p):
    s = 1
    p = list(p)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s

def setup(m, field):
    coords = {}
    X = sp.zeros(m, m)
    for i in range(m):
        coords[(i, i)] = sp.Symbol(f"x{i}{i}", real=True)
        X[i, i] = coords[(i, i)]
    for i in range(m):
        for j in range(i + 1, m):
            u = sp.Symbol(f"u{i}{j}", real=True)
            coords[(i, j, 'u')] = u
            if field == 'R':
                X[i, j] = u; X[j, i] = u
            else:
                v = sp.Symbol(f"v{i}{j}", real=True)
                coords[(i, j, 'v')] = v
                X[i, j] = u + sp.I * v; X[j, i] = u - sp.I * v
    return X, coords

def D(i, j, f, coords, field):
    if i == j:
        return sp.diff(f, coords[(i, i)])
    a, b = min(i, j), max(i, j)
    du = sp.Rational(1, 2) * sp.diff(f, coords[(a, b, 'u')])
    if field == 'R':
        return du
    dv = sp.Rational(1, 2) * sp.diff(f, coords[(a, b, 'v')])
    return du + (sp.I * dv if i < j else -sp.I * dv)

def cayley(f, m, coords, field):
    tot = 0
    for p in itertools.permutations(range(m)):
        g = f
        for i in reversed(range(m)):
            g = D(i, p[i], g, coords, field)
        tot += sign(p) * g
    return tot

def theta(field):
    return sp.Rational(1, 2) if field == 'R' else sp.Integer(1)

def check_detpow(m, field, s, point):
    X, coords = setup(m, field)
    det = sp.expand(X.det())
    f = det ** s
    lhs = cayley(f, m, coords, field)
    th = theta(field)
    rhs = sp.prod([s + th * j for j in range(m)]) * det ** (s - 1)
    subs = dict(zip(sorted(coords.values(), key=str), point))
    return complex(sp.N(lhs.subs(subs), 30)), complex(sp.N(rhs.subs(subs), 30))

def check_symbol(m, field, Yvals, point):
    X, coords = setup(m, field)
    # Y with given real coordinates in the same layout
    Y, ycoords = setup(m, field)
    ysub = dict(zip(sorted(ycoords.values(), key=str), Yvals))
    Yn = Y.subs(ysub)
    pair = sp.re(sp.expand((X * Yn).trace()))
    f = sp.exp(pair)
    lhs = cayley(f, m, coords, field)
    rhs = Yn.det() * f
    subs = dict(zip(sorted(coords.values(), key=str), point))
    return complex(sp.N(lhs.subs(subs), 30)), complex(sp.N(rhs.subs(subs), 30))

if __name__ == "__main__":
    s = sp.Symbol('s')
    # symbolic m = 1, 2 identities
    for field in ['R', 'C']:
        for m in [1, 2]:
            X, coords = setup(m, field)
            det = sp.expand(X.det())
            lhs = cayley(det ** s, m, coords, field)
            th = theta(field)
            rhs = sp.prod([s + th * j for j in range(m)]) * det ** (s - 1)
            print(f"symbolic m={m} {field}: lhs - rhs simplifies to",
                  sp.simplify(sp.expand(lhs / det ** (s - 1)) - sp.expand(rhs / det ** (s - 1))))
    # numeric m = 3 at a positive definite point, s = 0.7 + 0.3i
    sv = sp.Rational(7, 10) + sp.Rational(3, 10) * sp.I
    # real m=3 coords sorted by name: u01,u02,u12,x00,x11,x22
    ptR = [0.3, -0.2, 0.4, 2.0, 1.5, 1.8]
    print("m=3 R detPow:", check_detpow(3, 'R', sv, ptR))
    # complex m=3: u01,u02,u12,v01,v02,v12,x00,x11,x22
    ptC = [0.3, -0.2, 0.4, 0.1, 0.25, -0.15, 2.0, 1.5, 1.8]
    print("m=3 C detPow:", check_detpow(3, 'C', sv, ptC))
    # symbol checks
    print("symbol m=2 R:", check_symbol(2, 'R', [0.7, 1.3, -0.4], [0.2, 0.5, -0.3]))
    print("symbol m=2 C:", check_symbol(2, 'C', [0.7, 0.4, 1.3, -0.4], [0.2, 0.1, 0.5, -0.3]))
    print("symbol m=3 C:", check_symbol(3, 'C', [0.1, 0.2, -0.3, 0.05, -0.1, 0.2, 1.1, 0.9, 1.3],
                                         [0.2, 0.1, 0.0, -0.1, 0.3, 0.2, 0.5, -0.3, 0.4]))
    # negative control: real m = 2 with full (not half) off-diagonal derivative
    X, coords = setup(2, 'R')
    det = sp.expand(X.det())
    f = det ** s
    wrong = sp.diff(f, coords[(0, 0)], coords[(1, 1)]) - sp.diff(f, coords[(0, 1, 'u')], 2)
    print("negative control (full off-diagonal derivative), ratio to Delta^(s-1):",
          sp.factor(sp.simplify(wrong / det ** (s - 2))))
    # the shift in the real m=2 identity: s(s + 1/2)
    print("m=2 R value at s=1 (Delta(d) Delta):", sp.simplify(cayley(det, 2, coords, 'R')))
    X, coords = setup(2, 'C')
    detc = sp.expand(X.det())
    print("m=2 C value at s=1 (Delta(d) Delta):", sp.simplify(cayley(detc, 2, coords, 'C')))
    print("m=2 C value at s=2 (Delta(d) Delta^2)/Delta:", sp.simplify(cayley(detc**2, 2, coords, 'C') / detc))
