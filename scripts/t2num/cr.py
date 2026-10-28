import sympy as sp, itertools
def run(n, monos):
    xs=sp.symbols('x0:%d'%n, real=True); ys=sp.symbols('y0:%d'%n, real=True)
    X=list(xs)+list(ys); N=2*n
    r2=sum(v**2 for v in X)
    def L(a,b,f): return X[a]*sp.diff(f,X[b])-X[b]*sp.diff(f,X[a])
    # Hopf field T = i z: (x,y) -> (-y, x): T f = sum -y_j d_xj f + x_j d_yj f
    def T(f): return sum(-ys[j]*sp.diff(f,xs[j])+xs[j]*sp.diff(f,ys[j]) for j in range(n))
    def E(f): return sum(v*sp.diff(f,v) for v in X)
    def Lap(f): return sum(sp.diff(f,v,2) for v in X)
    zs=[xs[j]+sp.I*ys[j] for j in range(n)]; zb=[xs[j]-sp.I*ys[j] for j in range(n)]
    # random test function for operator identity
    f=sp.Function('f')(*X)
    lhs=sum(L(a,b,L(a,b,f)) for a in range(N) for b in range(a+1,N))
    rhs=r2*Lap(f)-E(E(f))-(N-2)*E(f)
    print("n=%d Casimir identity:"%n, sp.simplify(sp.expand(lhs-rhs))==0)
    for (al,be) in monos:
        P=sp.Integer(1)
        for j in range(n): P*=zs[j]**al[j]*zb[j]**be[j]
        p=sum(al); q=sum(be)
        Ab=-sum(L(a,b,L(a,b,P)) for a in range(N) for b in range(a+1,N))+T(T(P))
        lam=4*p*q+(2*n-2)*(p+q)
        diff=sp.expand(Ab-(lam*P-r2*Lap(P)))
        TP=sp.expand(T(P)-sp.I*(p-q)*P)
        print("  mono",al,be,"(p,q)=",(p,q),"lambda=",lam," Delta_b formula:",diff==0," T=i(p-q):",TP==0)
run(2,[((1,0),(0,0)),((1,0),(0,1)),((1,1),(0,0)),((2,0),(1,0)),((1,0),(1,0)),((0,0),(2,1))])
run(3,[((1,0,0),(0,1,0)),((1,1,0),(0,0,1)),((1,0,0),(1,0,0))])
