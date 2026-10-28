import random, math, cmath
random.seed(1)
def sample(n):
    v=[random.gauss(0,1) for _ in range(2*n)]; r=math.sqrt(sum(t*t for t in v)); return [t/r for t in v]
def check(n,funcs,M=60000):
    pts=[sample(n) for _ in range(M)]
    for name,f in funcs:
        h=1e-6; S=0; E=0; m=0
        for X in pts:
            JX=[-X[n+j] for j in range(n)]+[X[j] for j in range(n)]
            G=[]
            for a in range(2*n):
                Xp=X[:];Xm=X[:];Xp[a]+=h;Xm[a]-=h
                G.append((f(Xp,n)-f(Xm,n))/(2*h))
            gx=sum(g*x for g,x in zip(G,X)); gj=sum(g*x for g,x in zip(G,JX))
            Gb=[g-gx*x-gj*j for g,x,j in zip(G,X,JX)]
            E+=sum(t*t for t in Gb); v=f(X,n); S+=v*v; m+=v
        print(n,name,"mean %.3f"%(m/M)," ratio %.3f"%(E/S)," (2n-2)=",2*n-2)
z=lambda X,n,j: complex(X[j],X[n+j])
fs=[("Re z1",lambda X,n: z(X,n,0).real),("Re z1 zb2",lambda X,n:(z(X,n,0)*z(X,n,1).conjugate()).real),
    ("Re z1^2",lambda X,n:(z(X,n,0)**2).real),("|z1|^2-1/n",lambda X,n:abs(z(X,n,0))**2-1/n),
    ("Re z1^2 zb2",lambda X,n:(z(X,n,0)**2*z(X,n,1).conjugate()).real)]
for n in [2,3]: check(n,fs)
