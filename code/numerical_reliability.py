"""Reliability of the double-precision computations (Table 3 and Figure 2(a) of the paper).

For every linear system behind a reported number this script prints
  * the normwise backward residual  eta = ||A x - 1||_inf / (||A||_inf ||x||_inf + 1),
  * the condition number of A in the infinity norm,
  * the smallest component of the normalised solution,
and, for the rational kernel 1/(1+t^2), the sign of the smallest component recomputed in exact
rational arithmetic on the two smallest grids of Table 3.

A small residual does not by itself guarantee a correct sign for an ill-conditioned system; the
condition numbers and the exact spot checks are reported for that reason. These are numerical
diagnostics, not proofs.

Run:  python numerical_reliability.py     (needs NumPy)
"""
import math
from fractions import Fraction as F
import numpy as np
from verify import equilibrium_vector, cauchy

KERNELS = {
    "1/(1+t^2)": lambda s: 1 / (1 + s * s),
    "exp(-t^2)": lambda s: np.exp(-s * s),
    "exp(-t)(1+t)": lambda s: np.exp(-s) * (1 + s),
}
TABLE3 = {  # kernel -> {theta/theta*: first N with a negative component}, as reported in the paper
    "1/(1+t^2)": {1: 8, 2: 64, 4: 128, 8: 256},
    "exp(-t^2)": {1: 8, 2: 32, 4: 64, 8: 128, 16: 256},
    "exp(-t)(1+t)": {1: 8, 2: 64, 4: 128, 8: 256},
}


def system(t, G, c, D):
    d = np.abs(t[:, None] - t[None, :])
    A = np.where(t[None, :] > t[:, None], G(d), c * G(d))
    np.fill_diagonal(A, D)
    return A


def diagnostics(A):
    one = np.ones(len(A))
    x = np.linalg.solve(A, one)
    eta = np.abs(A @ x - one).max() / (np.abs(A).sum(axis=1).max() * np.abs(x).max() + 1)
    return x / x.sum(), eta, np.linalg.cond(A, np.inf)


if __name__ == "__main__":
    worst_eta = worst_cond = 0.0
    print("Table 3 (n = 2, gamma = 0, grid of [0, 2] with N steps, theta = m * G(0)/4)")
    print("%-14s %3s %4s %12s %10s %12s" % ("kernel", "m", "N", "min v", "eta", "cond_inf"))
    for name, G in KERNELS.items():
        for m, N in TABLE3[name].items():
            t = np.linspace(0.0, 2.0, N + 1)
            v, eta, cond = diagnostics(system(t, G, 2.0, 1.5 + 2 * m * 0.25))
            assert v.min() < -1e-12
            worst_eta, worst_cond = max(worst_eta, eta), max(worst_cond, cond)
            print("%-14s %3d %4d %12.3e %10.1e %12.1f" % (name, m, N, v.min(), eta, cond))

    print()
    print("Figure 2(a) (G = 1/(1+t), n = 2, grid of [0, 1] with N steps), at the computed levels")
    G1 = lambda s: 1 / (1 + s)
    for N, r in zip((4, 8, 16, 32, 64, 128, 256), (0.3407, 0.6587, 0.8288, 0.9149, 0.9577, 0.9789, 0.9895)):
        t = np.linspace(0.0, 1.0, N + 1)
        v, eta, cond = diagnostics(system(t, G1, 2.0, 1.5 + 2 * r * 0.25))
        worst_eta, worst_cond = max(worst_eta, eta), max(worst_cond, cond)
        print("N = %3d  theta/theta* = %.4f  min v = %10.2e  eta = %.1e  cond_inf = %.1f" % (N, r, v.min(), eta, cond))

    print()
    print("largest backward residual: %.1e   largest condition number: %.1f" % (worst_eta, worst_cond))

    print()
    print("Exact rational spot checks for 1/(1+t^2), theta = G(0)/4 and 2 G(0)/4, grid of [0, 2]:")
    for m, N in ((1, 4), (1, 8), (2, 32)):
        t = [F(2 * k, N) for k in range(N + 1)]
        v = equilibrium_vector(t, cauchy, F(2), F(3, 2) + 2 * F(m, 4))
        tf = np.linspace(0.0, 2.0, N + 1)
        vf, _, _ = diagnostics(system(tf, KERNELS["1/(1+t^2)"], 2.0, 1.5 + 2 * m * 0.25))
        print("  m = %d, N = %2d: exact min v = %+.6e, double precision min v = %+.6e, same sign: %s"
              % (m, N, float(min(v)), vf.min(), (min(v) < 0) == (vf.min() < 0)))
        assert (min(v) < 0) == (vf.min() < 0)
        assert math.isclose(float(min(v)), vf.min(), rel_tol=1e-8, abs_tol=1e-12)
    print("all checks passed")
