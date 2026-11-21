"""Floating-point exploration behind Table 3 of the paper (the scan for non-convex kernels).

Unlike verify.py, this script uses double precision, so its output is
numerical evidence and not a proof. Standard library only.

For a kernel G that is positive definite and decreasing but not convex, it
looks for the first equidistant grid on [0, 2] (N in 4, 8, ..., 256) on which
the two-player vector v has a negative component, at theta = m * G(0)/4.
"""
import math


def solve(A, b):
    n = len(A)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / pv
            if f:
                Mr, Mc = M[r], M[c]
                for k in range(c, n + 1):
                    Mr[k] -= f * Mc[k]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][k] * x[k] for k in range(i + 1, n))) / M[i][i]
    return x


def v_system(t, G, theta):
    """Matrix of the two-player v-system: upper triangle G, lower triangle 2G, diagonal
    3G(0)/2 + 2 theta. (Also used by numerical_reliability.py, which audits these systems.)"""
    n = len(t)
    D = 1.5 * G(0.0) + 2 * theta
    return [[G(t[j] - t[i]) if i < j else D if i == j else 2 * G(t[i] - t[j]) for j in range(n)]
            for i in range(n)]


def v_vector(t, G, theta):
    """Two-player v, normalised to sum one."""
    n = len(t)
    x = solve(v_system(t, G, theta), [1.0] * n)
    s = sum(x)
    return [a / s for a in x]


KERNELS = {
    "1/(1+t^2)": lambda s: 1 / (1 + s * s),
    "exp(-t^2)": lambda s: math.exp(-s * s),
    "exp(-t)(1+t)": lambda s: math.exp(-s) * (1 + s),
}

if __name__ == "__main__":
    T = 2.0
    print("first N in {4,...,256} with min v < -1e-12 on the equidistant grid of [0,2]")
    for name, G in KERNELS.items():
        for m in (1, 2, 4, 8, 16, 32):
            hit = None
            for N in (4, 8, 16, 32, 64, 128, 256):
                v = v_vector([T * k / N for k in range(N + 1)], G, m * G(0.0) / 4)
                if min(v) < -1e-12:
                    hit = (N, min(v), "index", v.index(min(v)))
                    break
            print(f"{name:14s} theta = {m:2d} theta*: {hit}")

    # A kernel that is neither convex nor monotone, at theta = theta*: any negative component?
    def w_vector(t, G, theta):
        n = len(t)
        d = 0.5 * G(0.0) + 2 * theta
        M = [[G(t[j] - t[i]) if i < j else d if i == j else 0.0 for j in range(n)] for i in range(n)]
        x = solve(M, [1.0] * n)
        s = sum(x)
        return [a / s for a in x]

    for amp in (0.15, 0.3):
        Gc = lambda s, amp=amp: math.exp(-s) * (1 + amp * math.cos(10 * s))
        worst_v = worst_w = 0.0
        for N in (2, 3, 5, 8, 13, 21, 34, 55, 89, 144):
            for horizon in (0.2, 0.5, 1.0, 2.0, 5.0):
                t = [horizon * k / N for k in range(N + 1)]
                worst_v = min(worst_v, min(v_vector(t, Gc, Gc(0.0) / 4)))
                worst_w = min(worst_w, min(w_vector(t, Gc, Gc(0.0) / 4)))
        print(f"exp(-t)(1+{amp} cos 10t): min v = {worst_v:.2e}, min w = {worst_w:.2e}")
