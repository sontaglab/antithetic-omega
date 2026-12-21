import numpy as np
from scipy.integrate import solve_ivp
from common import *
H=np.load('hopf.npy')
def rhs(t,x,a):
    a1,a2,a3,a4,a5,a6,a7,a8=a
    return [a1-a2*x[0]*x[3],a3*x[0]-a4*x[1],a5*x[1]-a6*x[2],a7*x[2]-a8*x[0]*x[3]]
for idx in [np.argmax(H[:,8]), np.argmin(np.where(H[:,8]<0,np.abs(np.log(H[:,:8])).max(1),99))]:
    a=H[idx,:8]; print("l1=",H[idx,8])
    aa=a.copy(); aa[0]*=1.05
    s=solve_ivp(rhs,[0,20000],eq(aa)*1.01,args=(aa,),rtol=1e-9,atol=1e-12,method='LSODA'); xc=s.y[:,-1]
    for eps in [0.05,0.01,0.002,-0.002,-0.01,-0.05]:
        ab=a.copy(); ab[0]*=(1+eps); ee=eq(ab)
        s=solve_ivp(rhs,[0,30000],xc,args=(ab,),rtol=1e-9,atol=1e-12,method='LSODA',dense_output=True)
        X=s.sol(np.linspace(27000,30000,6000)); amp=np.abs((X.T-ee)/ee).max()
        print(f"  eps={eps:+.3f} maxRe={np.linalg.eigvals(J(ab)).real.max():+.2e} amp from big-cycle IC: {amp:.4f}")
