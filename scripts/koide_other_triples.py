"""Record 114: Koide Q on a closed list of triples (masses from memory, see record)."""
from math import sqrt
def Q(*m): return sum(m) / sum(sqrt(x) for x in m)**2
T = [  # MeV
 ('1 u,c,t @MZ', (1.27, 619., 171700.)),
 ('2 d,s,b @MZ', (2.90, 55., 2850.)),
 ('3 c,b,t own/pole', (1270., 4180., 172500.)),
 ('4 s,c,b', (93.4, 1270., 4180.)),
 ('5 pi,K,eta', (139.570, 493.677, 547.862)),
 ('6 rho,K*,phi', (775.26, 891.67, 1019.461)),
 ('7 N,Sigma,Xi', (938.92, 1193.15, 1318.3)),
 ('8 W,Z,H', (80370., 91187.6, 125200.)),
 ('9 phi,J/psi,Ups', (1019.461, 3096.9, 9460.3)),
 ('ref e,mu,tau', (0.51099895, 105.6583755, 1776.93)),
]
for n, m in T:
    q = Q(*m); hit = abs(q - 2/3) < 0.005
    print(f'{n:20s} Q = {q:.5f}  |Q-2/3| = {abs(q-2/3):.5f}  {"HIT" if hit else ""}')
# sensitivity of triple 3,4 to scheme choice
print('3 with mc(MZ),mb(MZ),mt(MZ):', round(Q(619., 2850., 171700.), 5))
print('4 with ms,mc,mb @MZ        :', round(Q(55., 619., 2850.), 5))
