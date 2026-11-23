"""A model for the flux: three generations as three coherent states.

Take three spin-j coherent states |n_k>, the unit vectors n_k forming an equilateral spherical
triangle (the only shape compatible with the three-fold form).  Their Gram matrix
    G = 1 + g (e^{i Phi/3} S + h.c.),   g = cos(gamma/2)^(2j),   Phi = j * Omega,
(gamma = side, Omega = solid angle of the triangle) has eigenvalues 1 + 2g cos((Phi+2 pi k)/3).
If sqrt(m_k) are these eigenvalues, Koide (Q = 2/3) fixes 2g = sqrt(2), hence gamma, hence the
flux Phi -- with no free parameter left.  j -> infinity is three Gaussian (oscillator) coherent
states at the corners of a triangle in the phase plane: Phi = 2*area = (sqrt(3)/2) ln 2.
"""
import math

THETA, SIG = 0.666674, 0.000019

def flux(j):
    c = 2 ** (-1 / (4 * j))                 # cos(gamma/2)
    cg = 2 * c * c - 1                      # cos(gamma)
    A = math.acos(cg / (1 + cg))            # vertex angle of the equilateral spherical triangle
    return j * (3 * A - math.pi), math.degrees(math.acos(cg))

def main():
    print(f"measured flux Theta = {THETA} +/- {SIG}")
    for j in (0.5, 1, 1.5, 2, 3, 10, 100):
        f, g = flux(j)
        print(f"  j = {j:5}: side = {g:6.2f} deg, flux = {f:.6f}  ({(f - THETA) / SIG:+9.0f} sigma)")
    print(f"  j -> inf (Gaussian): flux = sqrt(3)/2*ln 2 = {math.sqrt(3) / 2 * math.log(2):.6f}")
    print(f"  j = 1/2 exactly: flux = pi/4 = {math.pi / 4:.6f} (octant; one massless state)")
    lo, hi = 1.0, 1.5
    for _ in range(60):
        mid = (lo + hi) / 2
        if flux(mid)[0] > THETA: lo = mid
        else: hi = mid
    print(f"  flux = Theta would need j = {lo:.4f}  (not a spin)")

if __name__ == "__main__":
    main()
