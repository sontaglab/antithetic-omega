import numpy as np, mpmath as mp
from common import *
mp.mp.dps=60
rng=np.random.default_rng(5)
def check(a,ngrid=361):
    A=mp.matrix(J(a).tolist())
    # recompute J exactly in mp from params
    a=[mp.mpf(x) for x in a]; a1,a2,a3,a4,a5,a6,a7,a8=a
    e1=a1*a4*a6*a8/(a2*a3*a5*a7); e4=a3*a5*a7/(a4*a6*a8)
    A=mp.matrix([[-a2*e4,0,0,-a2*e1],[a3,-a4,0,0],[0,a5,-a6,0],[-a8*e4,0,a7,-a8*e1]])
    w,V=mp.eig(A); idx=sorted(range(4),key=lambda i:-mp.re(w[i])); w=[w[i] for i in idx]
    V=[V[:,i] for i in idx]
    def basis(i,j):
        if abs(mp.im(w[i]))>mp.mpf(10)**-40: return [[mp.re(x) for x in V[i]],[mp.im(x) for x in V[i]]]
        return [[mp.re(x) for x in V[i]],[mp.re(x) for x in V[j]]]
    B1=basis(0,1); B3=basis(2,3); bad1=bad3=0
    for t in np.linspace(0,np.pi,ngrid,endpoint=False):
        c,s=mp.cos(t),mp.sin(t)
        v1=np.array([float(c*B1[0][k]+s*B1[1][k]) for k in range(4)])
        v3=[c*B3[0][k]+s*B3[1][k] for k in range(4)]
        m=max(abs(x) for x in v3); v3=np.array([float(x/m) for x in v3])
        # s^- with essentially exact zeros only
        if sm(v1/np.abs(v1).max(),1e-30)>1: bad1+=1
        if sm(v3,1e-30)<2: bad3+=1
    return bad1,bad3,w
tot1=tot3=0;un=0
for k in range(400):
    a=np.exp(rng.uniform(-2.5,2.5,8))
    b1,b3,w=check(a); tot1+=b1; tot3+=b3; un+= mp.re(w[0])>0
    if b1 or b3: print("viol",a,b1,b3)
print("cases",400,"unstable",un,"E1 viol",tot1,"E3 viol",tot3)
