"""A stable "synthetic life" model: contracting driven modes (needs numpy).

State: K complex mode amplitudes.  Law (the one proved about in FHQM/SynLife.lean):

    x_{t+1} = M x_t + d_t,      sum_j |M[i, j]| <= q < 1   for every row i.

M[i, i] = rho_i * exp(i * omega_i) is a decaying rotation (an oscillator), the off-diagonal
couplings are sparse and scaled so that every row sum equals q, and the drive is
d_t[i] = a_i * exp(i * Omega_i * t).  A "system" (organism) is the tuple (M, a, Omega): its
genotype.  Nothing is clipped anywhere; boundedness is a theorem (traj_bounded).
"""
from dataclasses import dataclass

import numpy as np


@dataclass
class System:
    M: np.ndarray       # (K, K) complex
    a: np.ndarray       # (K,) drive amplitudes
    Omega: np.ndarray   # (K,) drive frequencies
    q: float

    @property
    def K(self):
        return len(self.a)

    def drive(self, t):
        return self.a * np.exp(1j * self.Omega * t)

    def bound(self):
        """Radius of the invariant box of traj_bounded: D / (1 - q)."""
        return float(np.max(np.abs(self.a)) / (1 - self.q))


def make_system(seed, K=16, q=0.9, rho=0.6, sparsity=0.3):
    rng = np.random.default_rng(seed)
    omega = rng.uniform(0.2, 1.5, K)
    M = np.zeros((K, K), complex)
    for i in range(K):
        others = [j for j in range(K) if j != i and rng.random() < sparsity]
        if not others:
            others = [(i + 1) % K]
        w = rng.standard_normal(len(others)) + 1j * rng.standard_normal(len(others))
        M[i, others] = w / np.sum(np.abs(w)) * (q - rho)
        M[i, i] = rho * np.exp(1j * omega[i])
    return System(M=M, a=rng.uniform(0.5, 1.5, K), Omega=rng.uniform(0.2, 1.5, K), q=q)


def mutate(sys, eps, seed):
    """A copy with every parameter perturbed by relative size eps; rows rescaled back to sum q."""
    rng = np.random.default_rng(seed)
    M = sys.M * (1 + eps * (rng.standard_normal(sys.M.shape) + 1j * rng.standard_normal(sys.M.shape)))
    M *= (sys.q / np.sum(np.abs(M), axis=1))[:, None]
    return System(M=M, a=sys.a * (1 + eps * rng.standard_normal(sys.K)),
                  Omega=sys.Omega * (1 + eps * rng.standard_normal(sys.K)), q=sys.q)


def simulate(sys, steps, x0=None, noise=0.0, seed=0):
    """Trajectory of shape (steps + 1, K).  `noise` is the modulus bound of a per-step kick."""
    rng = np.random.default_rng(seed)
    x = np.zeros(sys.K, complex) if x0 is None else np.asarray(x0, complex)
    out = np.empty((steps + 1, sys.K), complex)
    out[0] = x
    for t in range(steps):
        x = sys.M @ x + sys.drive(t)
        if noise:
            x = x + noise * rng.uniform(0, 1, sys.K) * np.exp(2j * np.pi * rng.random(sys.K))
        out[t + 1] = x
    return out


def invariants(traj):
    """Two invariant families of a steady-state window (T, K):
    'log'  : log of time-averaged amplitude ratios, log<|x_i|> - log<|x_j|>   (rescale invariant)
    'corr' : correlation matrix of the amplitudes |x_i(t)|
    """
    amp = np.abs(traj)
    la = np.log(amp.mean(axis=0))
    return {"log": la[:, None] - la[None, :], "corr": np.corrcoef(amp.T)}


def distance(a, b):
    """Symmetric normalized distance between two invariant sets (0 = identical)."""
    tot = 0.0
    for k in ("log", "corr"):
        iu = np.triu_indices_from(a[k], 1)
        u, v = a[k][iu], b[k][iu]
        tot += np.linalg.norm(u - v) / (0.5 * (np.linalg.norm(u) + np.linalg.norm(v)))
    return tot
