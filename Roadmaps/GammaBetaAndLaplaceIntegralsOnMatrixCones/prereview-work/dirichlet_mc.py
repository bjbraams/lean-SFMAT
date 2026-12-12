import numpy as np, mpmath as mp
G2=lambda a: mp.sqrt(mp.pi)*mp.gamma(a)*mp.gamma(a-0.5)
exact=G2(2)*G2(2.5)*G2(3)/G2(7.5)
print("exact",exact)
rng=np.random.default_rng(1)
h=1.5; a=(2,2.5,3)
N=2*10**6; tot=0; tot2=0; n=0
def det(x,y,z): return x*z-y*y
for it in range(100):
    u=rng.random((N,6)); 
    a0,b0,c0=u[:,0],2*u[:,1]-1,u[:,2]
    a1,b1,c1=u[:,3],2*u[:,4]-1,u[:,5]
    d0=det(a0,b0,c0); d1=det(a1,b1,c1)
    a2,b2,c2=1-a0-a1,-b0-b1,1-c0-c1
    d2=det(a2,b2,c2)
    ok=(a0>0)&(d0>0)&(a1>0)&(d1>0)&(a2>0)&(d2>0)
    f=np.zeros(N)
    f[ok]=d0[ok]**(a[0]-h)*d1[ok]**(a[1]-h)*d2[ok]**(a[2]-h)
    f*=4.0
    tot+=f.sum(); tot2+=(f*f).sum(); n+=N
m=tot/n; s=np.sqrt((tot2/n-m*m)/n)
print("MC",m,"+-",s,"z",(m-float(exact))/s)
