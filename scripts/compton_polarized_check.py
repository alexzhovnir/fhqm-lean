"""Tree-level Compton scattering of a circularly polarised photon by an electron at rest with its spin along the beam,
summed over final states, from Dirac matrices (standard library only).  Checks the formula used in section AU of
koide_bridges.py: |M|^2 = 2 [Phi0 -/+ Phi1], Phi0 = 1 + c^2 + (k - k')(1 - c), Phi1 = (1 - c)(k + k') c,
minus for photon helicity and electron spin parallel."""
import math, cmath
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def add(*Ms): return [[sum(M[i][j] for M in Ms) for j in range(4)] for i in range(4)]
def sc(a,M): return [[a*M[i][j] for j in range(4)] for i in range(4)]
I2=[[1,0],[0,1]]; sx=[[0,1],[1,0]]; sy=[[0,-1j],[1j,0]]; sz=[[1,0],[0,-1]]
def blk(a,b,c,d): return [a[0]+b[0],a[1]+b[1],c[0]+d[0],c[1]+d[1]]
Z=[[0,0],[0,0]]; neg=lambda s:[[-x for x in r] for r in s]
g0=blk(I2,Z,Z,neg(I2)); gs=[blk(Z,s,neg(s),Z) for s in (sx,sy,sz)]
ID=[[1 if i==j else 0 for j in range(4)] for i in range(4)]
def slash(a): return add(sc(a[0],g0),sc(-a[1],gs[0]),sc(-a[2],gs[1]),sc(-a[3],gs[2]))
def u_rest(s): return [math.sqrt(2)*(1 if (s>0)==(i==0) and i<2 else 0) for i in range(4)]
def u_mov(p,chi):
    E=math.sqrt(1+sum(x*x for x in p)); n=math.sqrt(E+1)
    sp=[[p[2],p[0]-1j*p[1]],[p[0]+1j*p[1],-p[2]]]
    low=[sum(sp[i][j]*chi[j] for j in range(2))/n for i in range(2)]
    return [n*chi[0],n*chi[1],low[0],low[1]]
def amp2(k,th,hel,spin):
    c,s=math.cos(th),math.sin(th); k1=k/(1+k*(1-c))
    K=(k,0,0,k); K1=(k1,k1*s,0,k1*c); P=(1,0,0,0)
    eps=tuple(x*(-hel)/math.sqrt(2) for x in (0,1,hel*1j,0))
    tot=0.0
    u=u_rest(spin)
    pf=(-k1*s, 0.0, k-k1*c)
    for h1 in (1,-1):
        e1=(c,0,-s); e2=(0,1,0)
        ep=tuple(-h1*(a+h1*1j*b)/math.sqrt(2) for a,b in zip(e1,e2))
        epc=(0,)+tuple(x.conjugate() for x in ep)
        A=mm(mm(slash(epc), add(slash(tuple(a+b for a,b in zip(P,K))),ID)), slash(eps))
        B=mm(mm(slash(eps), add(slash(tuple(a-b for a,b in zip(P,K1))),ID)), slash(epc))
        M=add(sc(1/(2*k),A), sc(-1/(2*k1),B))
        Mu=[sum(M[i][j]*u[j] for j in range(4)) for i in range(4)]
        for chi in ((1,0),(0,1)):
            uf=u_mov(pf,chi)
            ubar=[uf[0].conjugate() if hasattr(uf[0],'conjugate') else uf[0], uf[1].conjugate() if hasattr(uf[1],'conjugate') else uf[1], -complex(uf[2]).conjugate(), -complex(uf[3]).conjugate()]
            a=sum(ubar[i]*Mu[i] for i in range(4))
            tot+=abs(a)**2
    return tot
for k in (0.3,1.0,2.4):
    for thd in (30,60,90,120,150):
        th=math.radians(thd); c=math.cos(th); k1=k/(1+k*(1-c))
        par=amp2(k,th,+1,+1); anti=amp2(k,th,+1,-1)
        un=(par+anti)/2
        phi0=1+c*c+(k-k1)*(1-c); phi1=(1-c)*(k+k1)*c
        print(f"k={k} th={thd}: |M|^2 unpol/Phi0 = {un/phi0:.6f};  (par-anti)/(par+anti) = {(par-anti)/(par+anti):+.6f};  -Phi1/Phi0 = {-phi1/phi0:+.6f}")
