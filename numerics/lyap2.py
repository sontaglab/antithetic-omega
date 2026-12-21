import numpy as np
from scipy.optimize import brentq
from scipy.integrate import solve_ivp
rng=np.random.default_rng(1)
def eq(a):
    a1,a2,a3,a4,a5,a6,a7,a8=a
    return np.array([a1*a4*a6*a8/(a2*a3*a5*a7), a1*a6*a8/(a2*a5*a7), a1*a8/(a2*a7), a3*a5*a7/(a4*a6*a8)])
def J(a):
    a1,a2,a3,a4,a5,a6,a7,a8=a; e=eq(a)
    return np.array([[-a2*e[3],0,0,-a2*e[0]],[a3,-a4,0,0],[0,a5,-a6,0],[-a8*e[3],0,a7,-a8*e[0]]])
def maxre(a): return np.linalg.eigvals(J(a)).real.max()
def l1(a):
    A=J(a); w,V=np.linalg.eig(A); i=np.argmax(w.real+1e-9*np.sign(w.imag)); om=w[i].imag; assert om>0
    q=V[:,i]; wl,U=np.linalg.eig(A.T); j=np.argmin(abs(wl+1j*om)); p=U[:,j]
    p=p/np.vdot(p,q).conj()   # now vdot(p,q)=1
    a2,a8=a[1],a[7]
    B=lambda x,y: np.array([-a2*(x[0]*y[3]+x[3]*y[0]),0,0,-a8*(x[0]*y[3]+x[3]*y[0])],dtype=complex)
    h11=np.linalg.solve(A,B(q,q.conj())); h20=np.linalg.solve(2j*om*np.eye(4)-A,B(q,q))
    return np.vdot(p,-2*B(q,h11)+B(q.conj(),h20)).real/(2*om), om, w
res=[];pts=[]
for k in range(1500):
    a=np.exp(rng.uniform(-3,3,8))
    f=lambda s: maxre(np.r_[a[0]*s,a[1:]])
    S=np.exp(np.linspace(-8,8,81)); vals=[f(s) for s in S]
    for m in range(80):
        if vals[m]*vals[m+1]<0:
            s=brentq(f,S[m],S[m+1],xtol=1e-15,rtol=1e-15); aa=np.r_[a[0]*s,a[1:]]
            try:
                L,om,w=l1(aa)
            except AssertionError:
                print("skip",f(s)); continue
            res.append(L/ np.abs(eq(aa)).max()); pts.append((aa,L,om,f(s)))
res=np.array(res); print(len(res),"Hopf pts; l1>0:",(res>0).sum()," l1<0:",(res<0).sum())
np.save('hopf.npy',np.array([np.r_[p[0],p[1],p[2]] for p in pts]))
