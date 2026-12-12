import numpy as np
from scipy import integrate
f=lambda x2,x1,d: abs(x1-x2)**d*np.exp(-(x1**4+x2**4))
for d in (1,2):
    v,e=integrate.dblquad(lambda x2,x1: f(x2,x1,d), -6,6, lambda x1:-6, lambda x1:x1, epsabs=1e-13, epsrel=1e-13)
    w=d+1  # power of r in LHS: real r^1 (2D polar), complex r^2 (3D)
    g=lambda r,p: r**(w-1)*np.exp(-((p+r)**4+(p-r)**4))
    L,e2=integrate.dblquad(g,-6,6,lambda p:0,lambda p:6,epsabs=1e-13,epsrel=1e-13)
    L*= 2*(2*np.pi if d==1 else 4*np.pi)
    print(f"d={d}: pi*chamber={np.pi*v:.10f}  LHS(via p,q,b coords)={L:.10f}")
