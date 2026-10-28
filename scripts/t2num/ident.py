import sympy as sp
u=sp.symbols('u'); G=sp.Function('G')(u); f=sp.Function('f')(u)
c,s=sp.cos(u),sp.sin(u)
for k in [2,3,4,6]:
    w=c**k
    e=w*(-G.diff(u)+k*s/c*G)**2-(k+1)*w*G**2+(k+1)*sp.diff(c**(k-1)*s*G**2,u)-c**(k-2)*(G.diff(u)*c+G*s)**2
    print("k",k,"Picone identity:",sp.simplify(sp.expand(e))==0)
for n in [2,3,5]:
    F=f*c
    # pointwise: cos^{2n} f'^2 -(2n-2)cos^{2n-2} f^2 = cos^{2n-2}(F'^2-(2n-1)F^2) + d/du(...)
    lhs=c**(2*n)*f.diff(u)**2-(2*n-2)*c**(2*n-2)*f**2
    rhs=c**(2*n-2)*(F.diff(u)**2-(2*n-1)*F**2)+sp.diff(c**(2*n-1)*s*f**2,u)
    print("n",n,"radial->zonal identity:",sp.simplify(sp.expand(lhs-rhs))==0)
    FD=c+u*s; k=2*n-2
    e=sp.diff(c**k*FD.diff(u),u)+(2*n-1)*c**k*FD-2*n*c**(2*n-1)
    print("   F_D equation:",sp.simplify(e)==0)
