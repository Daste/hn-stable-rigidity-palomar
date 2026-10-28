import mpmath as mp
mp.mp.dps = 30
pi=mp.pi
def check(n,K=7):
    # basis f_k = sec(u)*sin^k(u) and cos-polys: use f_k = sin^k u * sec u (k=0..K) and sin^k (k=0..K)
    fs=[]; dfs=[]
    for k in range(K+1):
        fs.append(lambda u,k=k: mp.sin(u)**k/mp.cos(u))
        dfs.append(lambda u,k=k: (k*mp.sin(u)**(k-1)*mp.cos(u)**2 + mp.sin(u)**(k+1))/mp.cos(u)**2 if k>0 else mp.sin(u)/mp.cos(u)**2)
    for k in range(K+1):
        fs.append(lambda u,k=k: mp.sin(u)**k)
        dfs.append(lambda u,k=k: k*mp.sin(u)**(k-1)*mp.cos(u) if k>0 else mp.mpf(0))
    m=len(fs)
    I=lambda g: mp.quad(g,[-pi/2,0,pi/2])
    Q=mp.matrix(m,m); G=mp.matrix(m,m); c=mp.matrix(m,1); s=mp.matrix(m,1)
    for i in range(m):
        c[i]=I(lambda u: mp.cos(u)**(2*n)*fs[i](u))
        s[i]=I(lambda u: mp.cos(u)**(2*n-1)*fs[i](u))
        for j in range(i,m):
            Q[i,j]=Q[j,i]=I(lambda u: mp.cos(u)**(2*n)*dfs[i](u)*dfs[j](u)-(2*n-2)*mp.cos(u)**(2*n-2)*fs[i](u)*fs[j](u))
            G[i,j]=G[j,i]=I(lambda u: mp.cos(u)**(2*n)*fs[i](u)*fs[j](u))
    def geneig(Q,G):
        # Cholesky of G
        L=mp.cholesky(G); Li=L**-1
        A=Li*Q*Li.T
        A=(A+A.T)/2
        E,_=mp.eigsy(A)
        return sorted([E[i] for i in range(A.rows)])
    # basis may be degenerate (sin^0 sec vs sin^k...) ; fine
    print("n=",n,"full spectrum (lowest 4):",[mp.nstr(x,8) for x in geneig(Q,G)[:4]])
    # restrict to constraint c^T x = 0: null space basis
    def restrict(v):
        # build basis x_j = e_j - (v_j/v_0) e_0 for j>=1 (v_0 != 0)
        p=max(range(m),key=lambda i: abs(v[i]))
        B=mp.matrix(m,m-1); col=0
        for j in range(m):
            if j==p: continue
            B[j,col]=1; B[p,col]=-v[j]/v[p]; col+=1
        return B
    B=restrict(c)
    print("  volume-constrained (lowest 3):",[mp.nstr(x,8) for x in geneig(B.T*Q*B,B.T*G*B)[:3]])
    B=restrict(s)
    print("  sec-orthogonal (lowest 3):",[mp.nstr(x,8) for x in geneig(B.T*Q*B,B.T*G*B)[:3]])
    # dilation pairing: phi_D=1+u tan u ; check Q(phi_D, f) = -2n int f cos^{2n}
    fD=lambda u: 1+u*mp.tan(u); dfD=lambda u: mp.tan(u)+u/mp.cos(u)**2
    for i in [0,2,K+1,K+3]:
        lhs=I(lambda u: mp.cos(u)**(2*n)*dfD(u)*dfs[i](u)-(2*n-2)*mp.cos(u)**(2*n-2)*fD(u)*fs[i](u))
        print("  pairing check",i,mp.nstr(lhs,12),mp.nstr(-2*n*c[i],12))
for n in [2,3,4]:
    check(n)
