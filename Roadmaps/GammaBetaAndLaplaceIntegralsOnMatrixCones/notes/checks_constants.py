# Constants: spectral constant c_m on the decreasing chamber against Muirhead Thm 3.2.17
# (real: pi^{m^2/2}/Γ_m(m/2)) and against the Gaussian/Mehta normalization; polar constant
# against Muirhead/Chikuse (real) and the complex unitary volume.  mpmath, 50 digits.
# Run: python3 -I checks_constants.py
from mpmath import mp, mpf, pi, gamma, factorial, sqrt, quad, exp, inf
mp.dps = 50
def gm(a, m, d):
    return pi**(mpf(d)*m*(m-1)/4) * mp.fprod(gamma(a - mpf(j)*d/2) for j in range(m))
def cm(m, d):
    th = mpf(d)/2
    return factorial(m) * pi**(mpf(d)*m*(m-1)/4) * mp.fprod(gamma(1+th)/gamma(1+j*th) for j in range(1, m+1))
for m in range(1, 6):
    print(f"real m={m}: spectralConstant {mp.nstr(cm(m,1),25)}  Muirhead pi^(m^2/2)/Γ_m(m/2) {mp.nstr(pi**(mpf(m*m)/2)/gm(mpf(m)/2,m,1),25)}")
for m in range(1, 6):
    print(f"complex m={m}: spectralConstant {mp.nstr(cm(m,2),25)}  pi^(m(m-1))/Γ~_m(m) {mp.nstr(pi**(m*(m-1))/gm(m,m,2),25)}")
# Gaussian test: ∫ e^{-tr X^2/2} dX = (2π)^{m/2} π^{(n-m)/2}; Mehta (2π)^{m/2} ∏ Γ(1+jθ)/Γ(1+θ) over R^m
for d in (1, 2):
    for m in range(1, 5):
        th = mpf(d)/2
        lhs = (2*pi)**(mpf(m)/2) * pi**(mpf(d)*m*(m-1)/4)
        mehta = (2*pi)**(mpf(m)/2) * mp.fprod(gamma(1+j*th)/gamma(1+th) for j in range(1, m+1))
        print(f"d={d} m={m}: Gaussian {mp.nstr(lhs,20)}  c_m * Mehta/m! {mp.nstr(cm(m,d)*mehta/factorial(m),20)}")
# negative control: the unordered constant (without m!) on the chamber
print("negative control m=2 real: c_2/2! =", mp.nstr(cm(2,1)/2, 20), "gives Gaussian/2")
# FK vs coordinate gamma at m = 2
for d in (1, 2):
    a = mpf('2.5')
    print(f"d={d} m=2 Γ_FK/Γ_coord = {mp.nstr((2*pi)**(mpf(d)/2)*gamma(a)*gamma(a-mpf(d)/2) / gm(a,2,d), 20)} = 2^((n-m)/2) = {mp.nstr(mpf(2)**(mpf(d)/2),20)}")
