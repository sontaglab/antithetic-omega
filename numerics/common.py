import numpy as np
def eq(a):
    a1,a2,a3,a4,a5,a6,a7,a8=a
    return np.array([a1*a4*a6*a8/(a2*a3*a5*a7), a1*a6*a8/(a2*a5*a7), a1*a8/(a2*a7), a3*a5*a7/(a4*a6*a8)])
def J(a):
    a1,a2,a3,a4,a5,a6,a7,a8=a; e=eq(a)
    return np.array([[-a2*e[3],0,0,-a2*e[0]],[a3,-a4,0,0],[0,a5,-a6,0],[-a8*e[3],0,a7,-a8*e[0]]])
def sm(v,tol=1e-9):
    s=np.sign(v[np.abs(v)>tol]); return int(np.sum(s[1:]!=s[:-1]))
