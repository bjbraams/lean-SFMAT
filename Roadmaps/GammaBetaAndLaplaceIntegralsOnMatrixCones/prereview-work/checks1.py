import mpmath as mp
mp.mp.dps=30
# 2.4 Check: exp(-tr X^4), m=2
def chamber(d):
    f=lambda x1,x2: abs(x1-x2)**d*mp.e**(-(x1**4+x2**4))
    full=mp.quad(lambda x1: mp.quad(lambda x2: f(x1,x2),[-mp.inf,0,mp.inf]),[-mp.inf,0,mp.inf])
    return mp.pi*full/2
print("2.4 RHS real", chamber(1), "complex", chamber(2))
# LHS real: X=[[a,b],[b,c]], tr X^4 ; compute via eigen formula? direct 3D quad
import numpy as np
from scipy import integrate
def trX4_real(a,b,c):
    X=np.array([[a,b],[b,c]]); return np.trace(np.linalg.matrix_power(X,4))
# use symmetry: integrate in rotated coords is the identity itself; do direct cubature with nquad
L=3.0
val,err=integrate.nquad(lambda a,b,c: np.exp(-trX4_real(a,b,c)),[[-L,L]]*3,opts={'epsabs':1e-10,'epsrel':1e-10})
print("2.4 LHS real",val,err)
# 3.4 Dirichlet m=1
print("3.4", mp.gamma(1.7)*mp.gamma(2.3)*mp.gamma(1.4)/mp.gamma(5.4))
print("3.3 neg", mp.e*mp.e1(1))
print("2.5", (mp.e-1)*mp.e**-0.5, 2*mp.sinh(0.5), 2*mp.sinh(1))
print("4.1", mp.atan(5)+mp.atan(4)+mp.atan(3))
