"""Reliability of the double-precision computations (Table 3 and Figure 2(a) of the paper).

This script audits EVERY linear system that those two computations solve, and says which set of
systems each reported bound refers to.

  Table 3 (explore_float.py). All 126 candidate systems are solved: 3 kernels x 6 cost multiples
      x 7 grid sizes. Three nested sets are reported separately:
        "all candidates"   the 126 systems, including those that the scan never reaches because
                           it stops at the first grid with a negative component;
        "scan"             the systems that the scan actually solves (up to and including the
                           first detection, or all seven grids if there is none);
        "first detections" the systems behind the entries of Table 3 that are numbers.
      The scan uses its own Gaussian elimination in pure Python; the audit measures the residual
      of that solution and, for comparison, of the LAPACK solution of the same matrix.

  Figure 2(a) (make_figures.py). Every system solved by critical_ratio() is recorded: for each
      of the eight grid sizes, the 2041 points of the scan of theta and the 50 bisection steps.

For each system the script computes
  * the normwise backward residual  eta = ||A x - 1||_inf / (||A||_inf ||x||_inf + 1),
  * the condition number of A in the infinity norm,
  * their product, which bounds the relative error of the computed solution in the infinity
    norm up to a factor of about two (first-order perturbation bound),
  * the smallest component of the normalised solution,
and prints the largest values in each set together with the system at which they occur.

For the rational kernel 1/(1+t^2), three systems are recomputed in exact rational arithmetic:
(cost multiple, N) = (1, 4), (1, 8) and (2, 32). The second is the first detection at theta*;
in the first and the third the smallest component is positive, that is, the scan reports no
negative component there, and the exact computation confirms it.

A small residual does not by itself guarantee a correct sign for an ill-conditioned system; the
condition numbers and the exact spot checks are reported for that reason. Residuals in double
precision depend on the platform and on the linear-algebra library, so the last digits of the
maxima can differ between machines. These are numerical diagnostics, not proofs, and not
interval arithmetic: they do not exclude a negative component on a grid or at a cost that was
not evaluated.

Run:  python numerical_reliability.py     (needs NumPy; about five minutes)
"""
import math
import platform
import sys
from fractions import Fraction as F
import numpy as np
from verify import equilibrium_vector, cauchy
from explore_float import KERNELS, v_system, solve as scan_solve

TOL = 1e-12          # a component counts as negative if it is below -TOL (double precision)
MULTIPLES = (1, 2, 4, 8, 16, 32)
GRIDS = (4, 8, 16, 32, 64, 128, 256)
TABLE3 = {  # kernel -> {theta/theta*: first N with a negative component}, as reported in the paper
    "1/(1+t^2)": {1: 8, 2: 64, 4: 128, 8: 256},
    "exp(-t^2)": {1: 8, 2: 32, 4: 64, 8: 128, 16: 256},
    "exp(-t)(1+t)": {1: 8, 2: 64, 4: 128, 8: 256},
}


# ------------------------------------------------------------------ shared with make_figures.py
def float_system(N, T, c, D):
    """The matrix A_c for G(t) = 1/(1+t) on the equidistant grid of [0, T] with N steps."""
    t = np.linspace(0, T, N + 1)
    d = np.abs(t[:, None] - t[None, :])
    Gm = 1 / (1 + d)
    A = np.where(t[None, :] > t[:, None], Gm, c * Gm)   # above diagonal G, below c*G
    np.fill_diagonal(A, D)
    return A


def equilibrium_float(N, T, c, D):
    x = np.linalg.solve(float_system(N, T, c, D), np.ones(N + 1))
    return x / x.sum()


def critical_ratio(N, c, base, T=1.0, points=2041, r_max=1.02, record=None):
    """Largest theta/theta* in [0, r_max] at which some component is below -TOL.

    The whole interval is scanned on a uniform grid, so that the result does not rely on the
    set of such theta being an interval; the number of sign changes found in the scan is
    returned as well. The last crossing is then refined by bisection inside its bracket. The
    result is an approximation: a negative component between two scan points is not excluded.
    If record is given, it is called as record(r, A, x) for every system that is solved.
    """
    def neg(r):
        A = float_system(N, T, c, base + 2 * r * 0.25)
        x = np.linalg.solve(A, np.ones(N + 1))
        if record is not None:
            record(r, A, x)
        return (x / x.sum()).min() < -TOL

    rs = np.linspace(0.0, r_max, points)
    flags = np.array([neg(r) for r in rs])
    switches = int(np.abs(np.diff(flags.astype(int))).sum())
    if not flags.any():
        return 0.0, switches
    k = int(np.nonzero(flags)[0][-1])
    lo, hi = rs[k], rs[min(k + 1, points - 1)]
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if neg(mid) else (lo, mid)
    return lo, switches


# ------------------------------------------------------------------ diagnostics
def residual(A, x):
    return np.abs(A @ x - 1.0).max() / (np.abs(A).sum(axis=1).max() * np.abs(x).max() + 1)


class Worst:
    """Largest residual and condition number of a set of systems, with where they occur."""

    def __init__(self, name):
        self.name, self.n = name, 0
        self.eta, self.eta_at, self.cond, self.cond_at = 0.0, None, 0.0, None
        self.prod, self.prod_at = 0.0, None

    def add(self, eta, cond, label):
        self.n += 1
        if eta > self.eta:
            self.eta, self.eta_at = eta, label
        if cond > self.cond:
            self.cond, self.cond_at = cond, label
        if eta * cond > self.prod:
            self.prod, self.prod_at = eta * cond, label

    def report(self):
        print("  %-17s %5d systems   largest residual %.3e  at %s" % (self.name, self.n, self.eta, self.eta_at))
        print("  %-17s %5s           largest condition number %.3f  at %s" % ("", "", self.cond, self.cond_at))
        print("  %-17s %5s           largest product residual x condition number %.3e  at %s" % ("", "", self.prod, self.prod_at))


def audit_table3():
    print("Table 3 (n = 2, gamma = 0, equidistant grid of [0, 2] with N steps, theta = m * G(0)/4)")
    sets = {k: Worst(k) for k in ("all candidates", "scan", "first detections")}
    lapack = Worst("LAPACK, all")
    smallest_negative, closest_nonnegative = None, None
    print("first detections, as reported in Table 3:")
    print("  %-14s %3s %4s %12s %10s %12s" % ("kernel", "m", "N", "min v", "eta", "cond_inf"))
    for name, G in KERNELS.items():
        for m in MULTIPLES:
            first = None
            for N in GRIDS:
                t = [2.0 * k / N for k in range(N + 1)]
                M = v_system(t, G, m * G(0.0) / 4)
                x = np.array(scan_solve(M, [1.0] * (N + 1)))        # the solver of the scan
                A = np.array(M)
                eta, cond = residual(A, x), np.linalg.cond(A, np.inf)
                x_lapack = np.linalg.solve(A, np.ones(N + 1))
                v, v_lapack = x / x.sum(), x_lapack / x_lapack.sum()
                hit = v.min() < -TOL
                assert hit == (v_lapack.min() < -TOL), "the two solvers disagree on the sign"
                label = "%s, m = %d, N = %d" % (name, m, N)
                sets["all candidates"].add(eta, cond, label)
                lapack.add(residual(A, x_lapack), cond, label)
                if first is None:
                    sets["scan"].add(eta, cond, label)
                if hit:
                    smallest_negative = v.min() if smallest_negative is None else max(smallest_negative, v.min())
                else:
                    closest_nonnegative = v.min() if closest_nonnegative is None else min(closest_nonnegative, v.min())
                if hit and first is None:
                    first = N
                    sets["first detections"].add(eta, cond, label)
                    print("  %-14s %3d %4d %12.3e %10.1e %12.1f" % (name, m, N, v.min(), eta, cond))
            assert first == TABLE3[name].get(m), "Table 3 is not reproduced for " + name
    print("Table 3 is reproduced: every first detection and every 'none' entry.")
    print("largest values, with the set of systems they refer to (solver of the scan):")
    for k in ("first detections", "scan", "all candidates"):
        sets[k].report()
    print("for comparison, LAPACK on the same 126 matrices:")
    lapack.report()
    print("  over all 126 candidates: negative minima are at most %.3e (tolerance %.0e);" % (smallest_negative, -TOL))
    print("  minima that are not counted as negative are at least %.3e" % closest_nonnegative)
    return sets


def audit_figure2a():
    print("Figure 2(a) (G = 1/(1+t), n = 2, equidistant grid of [0, 1] with N steps)")
    print("every system solved: 2041 scan points and 50 bisection steps for each N")
    total, near = Worst("all solves"), Worst("bisection steps")
    print("  %4s %8s %22s %12s %12s" % ("N", "solves", "computed level/theta*", "max eta", "max cond_inf"))
    for N in (2, 4, 8, 16, 32, 64, 128, 256):
        here, calls = Worst("N = %d" % N), [0]

        def record(r, A, x, N=N, here=here, calls=calls):
            eta, cond = residual(A, x), np.linalg.cond(A, np.inf)
            label = "N = %d, theta/theta* = %.6f" % (N, r)
            here.add(eta, cond, label)
            total.add(eta, cond, label)
            calls[0] += 1
            if calls[0] > 2041:          # after the 2041 scan points: the bisection near the level
                near.add(eta, cond, label)

        level, switches = critical_ratio(N, 2.0, 1.5, record=record)
        print("  %4d %8d %14.4f (%d sign change%s) %10.1e %12.1f"
              % (N, here.n, level, switches, "" if switches == 1 else "s", here.eta, here.cond))
    print("the computed levels are approximations from a scan and a bisection, not exact sign-change points")
    total.report()
    print("of these, the systems of the bisections, which lie within one scan step of the computed levels:")
    near.report()
    return total


if __name__ == "__main__":
    print("environment: Python %s, NumPy %s, %s %s" % (platform.python_version(), np.__version__,
                                                    platform.system(), platform.machine()))
    print()
    audit_table3()
    print()
    audit_figure2a()

    print()
    print("Exact rational spot checks for 1/(1+t^2), grid of [0, 2], (cost multiple m, N) = (1, 4), (1, 8), (2, 32):")
    for m, N in ((1, 4), (1, 8), (2, 32)):
        t = [F(2 * k, N) for k in range(N + 1)]
        v = equilibrium_vector(t, cauchy, F(2), F(3, 2) + 2 * F(m, 4))
        tf = [2.0 * k / N for k in range(N + 1)]
        xf = np.array(scan_solve(v_system(tf, KERNELS["1/(1+t^2)"], m / 4), [1.0] * (N + 1)))
        vf = xf / xf.sum()
        print("  m = %d, N = %2d: exact min v = %+.6e, double precision min v = %+.6e, %s, same sign: %s"
              % (m, N, float(min(v)), vf.min(), "negative component" if min(v) < 0 else "no negative component",
                 (min(v) < 0) == (vf.min() < 0)))
        assert (min(v) < 0) == (vf.min() < -TOL)
        assert math.isclose(float(min(v)), vf.min(), rel_tol=1e-8, abs_tol=1e-12)
    print("all checks passed")
