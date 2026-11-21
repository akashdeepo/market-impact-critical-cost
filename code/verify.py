"""Exact-arithmetic checks for the paper.

Everything here uses Python's `fractions.Fraction`, so every reported sign is
exact, not a floating-point estimate. Standard library only.

Run:  python verify.py            (all checks, a few seconds)
      python verify.py --quick    (fewer random instances)

Notation (0-based indices, grid t_0 < ... < t_N):

  M_ij = G(t_j - t_i) + gamma*phi(t_i)        for i < j
  M_ii = D + gamma*phi(t_i)
  M_ij = c*G(t_i - t_j) + gamma*phi(t_j)      for i > j

Special cases, with theta the transaction-cost parameter:
  n-player v-system (Luo-Schied):  c = n,  D = (n+1) G(0)/2 + 2 theta
  two-player v (Schied-Zhang):     c = 2,  D = 3 G(0)/2 + 2 theta
  w-system:                        c = 0,  D = G(0)/2 + 2 theta
  single agent:                    c = 1,  D = G(0) + 2 theta
"""
from fractions import Fraction as F
import random
import sys


# ---------------------------------------------------------------- linear algebra
def solve(A, b):
    """Solve A x = b exactly by Gauss-Jordan elimination over the rationals."""
    n = len(A)
    M = [list(map(F, A[i])) + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            raise ZeroDivisionError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        M[col] = [x / p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def build_M(t, G, c, D, gamma=F(0), phi=lambda s: s):
    n = len(t)
    M = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i < j:
                M[i][j] = G(t[j] - t[i]) + gamma * phi(t[i])
            elif i == j:
                M[i][j] = D + gamma * phi(t[i])
            else:
                M[i][j] = c * G(t[i] - t[j]) + gamma * phi(t[j])
    return M


def difference_matrix(t):
    """Weighted path-graph Laplacian T (minus second divided differences)."""
    n = len(t)
    T = [[F(0)] * n for _ in range(n)]
    for i in range(n - 1):
        w = 1 / (t[i + 1] - t[i])
        T[i][i] += w
        T[i + 1][i + 1] += w
        T[i][i + 1] -= w
        T[i + 1][i] -= w
    return T


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def normalised(x):
    s = sum(x)
    return [xi / s for xi in x]


def equilibrium_vector(t, G, c, D, gamma=F(0), phi=lambda s: s):
    return normalised(solve(build_M(t, G, c, D, gamma, phi), [1] * len(t)))


# ---------------------------------------------------------------------- kernels
def tent_mixture(g_inf, pieces):
    """G(t) = g_inf + sum m_k (y_k - t)^+ : convex, nonincreasing, piecewise linear."""
    return lambda s: g_inf + sum(m * max(y - s, F(0)) for m, y in pieces)


def power_law(p):
    return lambda s: 1 / (1 + s) ** p          # convex, decreasing; rational for integer p


def cauchy(s):
    return 1 / (1 + s * s)                      # positive definite, decreasing, NOT convex near 0


def rebound(s):
    """(9/10)^t (1 + cos(2 pi t / 3)) evaluated at integer t (exact)."""
    assert s.denominator == 1
    k = int(s)
    cosv = F(1) if k % 3 == 0 else F(-1, 2)
    return F(9, 10) ** k * (1 + cosv)


# ------------------------------------------------------------------------ checks
def check_theorem_convex(trials, rng):
    """Theorem 2.1: K = T M is a Z-matrix with zero column sums and M^{-1} 1 >= 0."""
    worst_offdiag, worst_min = F(-10**9), F(10**9)
    for _ in range(trials):
        N = rng.randint(1, 9)
        gaps = [F(rng.randint(1, 40), rng.randint(5, 40)) for _ in range(N)]
        if rng.random() < 0.3:
            gaps = [gaps[0]] * N                                   # equidistant
        t = [F(rng.randint(0, 3), 4)]
        for g in gaps:
            t.append(t[-1] + g)
        kind = rng.random()
        if kind < 0.6:
            pieces = [(F(rng.randint(1, 9), rng.randint(1, 9)), F(rng.randint(1, 60), 10))
                      for _ in range(rng.randint(1, 4))]
            G = tent_mixture(F(rng.randint(0, 3), 4), pieces)
        else:
            G = power_law(rng.randint(1, 3))
        c = F(rng.choice([0, 1, 2, 3, 5, 8]))
        gamma = F(rng.choice([0, 0, 1, 3, 10]), rng.choice([1, 2, 7]))
        phi = rng.choice([lambda s: s, lambda s: s * s, lambda s: 2 * s + s * s * s])
        Dmin = max(F(1), c) * G(F(0))
        D = Dmin + rng.choice([F(0), F(0), F(1, 7), F(3)])
        M = build_M(t, G, c, D, gamma, phi)
        K = matmul(difference_matrix(t), M)
        n = len(t)
        for i in range(n):
            for j in range(n):
                if i != j:
                    worst_offdiag = max(worst_offdiag, K[i][j])
        assert all(sum(K[i][j] for i in range(n)) == 0 for j in range(n)), "column sums"
        v = normalised(solve(M, [1] * n))
        worst_min = min(worst_min, min(v))
    assert worst_offdiag <= 0, worst_offdiag
    assert worst_min >= 0, worst_min
    return worst_offdiag, worst_min


def check_theorem_monotone(trials, rng):
    """Theorem 2.5: for G merely nonincreasing (any gamma, any nondecreasing phi), w >= 0."""
    worst = F(10**9)
    for _ in range(trials):
        N = rng.randint(1, 10)
        t = [F(0)]
        for _ in range(N):
            t.append(t[-1] + F(rng.randint(1, 40), rng.randint(5, 40)))
        kind = rng.choice(["cauchy", "step", "random"])
        if kind == "cauchy":
            G = cauchy
        elif kind == "step":
            G = lambda s: F(1) if s < 1 else F(1, 3) if s < 2 else F(0)
        else:
            lv = sorted([F(rng.randint(0, 100), 100) for _ in range(6)], reverse=True)
            G = lambda s, lv=lv: lv[min(int(s * 2), 5)]
        d = G(F(0)) + rng.choice([F(0), F(1, 5)])
        if d == 0:
            continue
        gamma = F(rng.choice([0, 0, 1, 7, 100]), rng.choice([1, 3]))
        phi = rng.choice([lambda s: s, lambda s: s * s, lambda s: min(s, F(1)),
                          lambda s: s / (1 + s), lambda s: F(0) if s < 1 else F(2)])
        w = equilibrium_vector(t, G, F(0), d, gamma, phi)
        worst = min(worst, min(w))
    assert worst >= 0, worst
    return worst


def check_theorem_oscillation(trials, rng):
    """Theorem 2.2: below the threshold (relative to the first / last mesh) a component is negative."""
    count_v = count_w = 0
    for _ in range(trials):
        N = rng.randint(1, 8)
        t = [F(0)]
        for _ in range(N):
            t.append(t[-1] + F(rng.randint(1, 30), rng.randint(10, 60)))
        G = rng.choice([power_law(1), power_law(2), cauchy,
                        lambda s: 1 / (1 + s) + 1 / (1 + s * s),
                        tent_mixture(F(0), [(F(1), F(1, 2))]),          # compact support
                        tent_mixture(F(1, 4), [(F(2), F(1, 3)), (F(1), F(2))])])
        gamma = F(rng.choice([0, 0, 1, 5]), rng.choice([1, 3]))
        phi = rng.choice([lambda s: s, lambda s: s * s])
        # (a) v-system with n >= 2 players: D < n G(t_1 - t_0)
        n = rng.randint(2, 6)
        theta_max = (n * G(t[1] - t[0]) - F(n + 1, 2) * G(F(0))) / 2
        if theta_max > 0:
            theta = theta_max * F(rng.randint(0, 99), 100)
            v = equilibrium_vector(t, G, F(n), F(n + 1, 2) * G(F(0)) + 2 * theta, gamma, phi)
            assert min(v) < 0, ("v", n, t, theta)
            count_v += 1
        # (b) w-system: d + gamma (phi(t_N) - phi(t_{N-1})) < G(t_N - t_{N-1})
        theta_max = (G(t[-1] - t[-2]) - gamma * (phi(t[-1]) - phi(t[-2])) - G(F(0)) / 2) / 2
        if theta_max > 0:
            theta = theta_max * F(rng.randint(0, 99), 100)
            w = equilibrium_vector(t, G, F(0), G(F(0)) / 2 + 2 * theta, gamma, phi)
            assert min(w) < 0, ("w", t, theta)
            count_w += 1
    return count_v, count_w


def nonconvex_phi_example():
    """After Theorem 2.1: convexity of phi cannot be dropped for v when gamma > 0."""
    t = [F(0), F(1), F(2)]
    x = solve(build_M(t, power_law(1), F(2), F(3, 2) + 2 * F(1, 4), F(10), lambda s: min(s, F(1))), [1] * 3)
    assert x == [F(329, 666), F(-34, 999), F(29, 333)], x
    return x


def jump_kernel_check(trials, rng):
    """A kernel with a jump at 0: G(0)=2, G(t)=1/(1+t) for t>0. v, w >= 0 already at theta = 0."""
    G = lambda s: F(2) if s == 0 else 1 / (1 + s)
    worst = F(10**9)
    for _ in range(trials):
        N = rng.randint(1, 8)
        t = [F(0)]
        for _ in range(N):
            t.append(t[-1] + F(1, rng.choice([2, 10, 1000, 10**6])) * rng.randint(1, 9))
        for c in (0, 1, 2, 5):
            D = F(c + 1, 2) * G(F(0))            # theta = 0
            worst = min(worst, min(equilibrium_vector(t, G, F(c), D)))
    assert worst >= 0, worst
    return worst


def study_notes_examples():
    """Hand-computed examples of the study notes (detailed-proofs.tex): tent kernel on {0, 1/2, 1}, n = 2."""
    tent = tent_mixture(F(0), [(F(1), F(1))])
    t = [F(0), F(1, 2), F(1)]
    assert equilibrium_vector(t, tent, F(2), F(2)) == [F(11, 25), F(4, 25), F(10, 25)]      # theta = 1/4
    assert solve(build_M(t, tent, F(2), F(3, 2)), [1] * 3) == [F(2, 3), F(0), F(2, 3)]       # theta = 0
    K = matmul(difference_matrix(t), build_M(t, tent, F(2), F(2)))
    assert [[x / 2 for x in row] for row in K] == [[F(1), F(-3, 2), F(-1, 2)], [F(0), F(5, 2), F(-1)],
                                                    [F(-1), F(-1), F(3, 2)]]
    return True


def check_sharpness():
    """Two-point grids: just below the threshold a component is negative."""
    out = []
    G = power_law(1)
    for n in (1, 2, 3, 5):
        for gamma in (F(0), F(2)):
            theta_star = F(n - 1, 4) * G(F(0))
            theta = theta_star - F(1, 50)
            if theta < 0:
                continue
            D = F(n + 1, 2) * G(F(0)) + 2 * theta
            v = equilibrium_vector([F(0), F(1, 1000)], G, F(n), D, gamma)
            assert min(v) < 0, (n, gamma, v)
            out.append((n, gamma, min(v)))
    d = G(F(0)) / 2 + 2 * (F(1, 4) - F(1, 50))
    for gamma in (F(0), F(2)):
        w = equilibrium_vector([F(0), F(1, 1000)], G, F(0), d, gamma)
        assert min(w) < 0
        out.append(("w", gamma, min(w)))
    return out


def counterexample_w():
    """Non-monotone positive definite kernel: w has a negative entry at theta = G(0)/4."""
    t = [F(k) for k in range(4)]
    G0 = rebound(F(0))
    theta = G0 / 4
    return equilibrium_vector(t, rebound, F(0), G0 / 2 + 2 * theta)


def counterexample_v(theta_multiple=1, N=None, T=None):
    """Monotone, non-convex positive definite kernel 1/(1+t^2): v has a negative entry."""
    best = None
    grids = [(N, T)] if N else [(n, F(a, 10)) for n in range(2, 9) for a in (3, 5, 8, 10, 15, 20)]
    for n, horizon in grids:
        t = [horizon * k / n for k in range(n + 1)]
        theta = F(theta_multiple, 4)
        v = equilibrium_vector(t, cauchy, F(2), F(3, 2) + 2 * theta)
        if min(v) < 0 and (best is None or n < best[0]):
            best = (n, horizon, v)
    return best


def threshold_scan_cauchy(multiples, Ns, T=F(2)):
    """Does a negative entry of v persist for 1/(1+t^2) at multiples of theta* = 1/4?"""
    rows = []
    for m in multiples:
        hit = None
        for n in Ns:
            t = [T * k / n for k in range(n + 1)]
            v = equilibrium_vector(t, cauchy, F(2), F(3, 2) + 2 * F(m, 4))
            if min(v) < 0:
                hit = (n, float(min(v)))
                break
        rows.append((m, hit))
    return rows


# ------------------------------------------------------- checks added in the revision
def _random_grid(rng, m):
    t = [F(0)]
    for _ in range(m):
        t.append(t[-1] + F(rng.randint(1, 6), rng.randint(2, 9)))
    return t


def check_sharp_monotone(trials, rng):
    """Theorem 2.5, sharp form: G(h_i) <= d + gamma*Delta_i for all i  =>  A_0^{-1} 1 >= 0,
    and > 0 if all inequalities are strict. Kernel 1/(1+t^2): nonincreasing, not convex."""
    worst = None
    for _ in range(trials):
        t = _random_grid(rng, rng.randint(1, 6))
        vals = [F(rng.randint(0, 3), 4)]
        for _ in t[1:]:
            vals.append(vals[-1] + F(rng.randint(0, 5), rng.randint(2, 7)))
        phi = lambda s, t=t, vals=vals: vals[t.index(s)]
        gam = F(rng.randint(0, 4), 3)
        need = max(cauchy(t[i + 1] - t[i]) - gam * (vals[i + 1] - vals[i]) for i in range(len(t) - 1))
        strict = rng.random() < 0.5
        d = max(need, F(1, 2)) + (F(1, 50) if strict else F(0))       # d >= G(0)/2, i.e. theta >= 0
        x = solve(build_M(t, cauchy, F(0), d, gam, phi), [1] * len(t))
        assert min(x) >= 0
        if strict:
            assert min(x) > 0
        worst = min(x) if worst is None else min(worst, min(x))
    return worst


def check_exact_threshold(trials, rng):
    """Proposition 2.7: if the last step is binding, w >= 0 iff d + gamma*Delta_last >= G(h_last)."""
    done = 0
    while done < trials:
        t = _random_grid(rng, rng.randint(1, 6))
        if rng.random() < 0.5:                                         # equidistant grid
            h = t[1] - t[0]
            t = [h * k for k in range(len(t))]
        gam, b = F(rng.randint(0, 3), 3), F(rng.randint(0, 3), 2)
        phi = lambda s, b=b: F(1, 3) + b * s
        q = [cauchy(t[i + 1] - t[i]) - gam * b * (t[i + 1] - t[i]) for i in range(len(t) - 1)]
        if q[-1] < max(q):
            continue
        dstar = q[-1]
        for d in (dstar, dstar + F(1, 40), dstar - F(1, 200)):
            if d < F(1, 2):                                            # would need theta < 0
                continue
            x = solve(build_M(t, cauchy, F(0), d, gam, phi), [1] * len(t))
            w = normalised(x)
            assert (min(w) >= 0) == (d >= dstar)
            if d < dstar:
                assert x[-1] * x[-2] < 0
        done += 1
    # the closed form for G(t) = 1/(1+t), gamma = 0, T = 1: theta_w / theta* = (N-1)/(N+1)
    G = power_law(1)
    for N in (1, 2, 3, 5, 8, 13):
        t = [F(k, N) for k in range(N + 1)]
        th = F(N - 1, N + 1) / 4
        assert min(equilibrium_vector(t, G, F(0), F(1, 2) + 2 * th)) >= 0
        if th > 0:
            assert min(equilibrium_vector(t, G, F(0), F(1, 2) + 2 * (th - F(1, 10**6)))) < 0
    return done


def check_strict_positivity(trials, rng):
    """Theorem 2.1, strict part: theta > |c-1| G(0)/4  =>  A_c^{-1} 1 > 0 (convex kernels)."""
    worst = None
    for _ in range(trials):
        t = _random_grid(rng, rng.randint(1, 6))
        G = tent_mixture(F(rng.randint(0, 2), 3),
                         [(F(rng.randint(1, 4), rng.randint(1, 3)), F(rng.randint(1, 9), rng.randint(1, 4)))
                          for _ in range(3)])
        c, gam = F(rng.choice([0, 1, 2, 3, 5])), F(rng.randint(0, 3), 2)
        th = abs(c - 1) * G(F(0)) / 4 + F(1, 1000)
        x = solve(build_M(t, G, c, (c + 1) / 2 * G(F(0)) + 2 * th, gam, lambda s: s * s + s), [1] * len(t))
        assert min(x) > 0
        worst = min(x) if worst is None else min(worst, min(x))
    return worst


def inventory_example():
    """Example 2.9: positive basis vectors, yet a trader with a small inventory buys back."""
    G, t = power_law(1), [F(0), F(1)]
    v = equilibrium_vector(t, G, F(2), F(3, 2) + F(1, 2))
    w = equilibrium_vector(t, G, F(0), F(1, 2) + F(1, 2))
    X1, X2 = F(1), F(9)
    Xbar = (X1 + X2) / 2
    xi1 = [Xbar * a + (X1 - Xbar) * b for a, b in zip(v, w)]
    xi2 = [Xbar * a + (X2 - Xbar) * b for a, b in zip(v, w)]
    assert v == [F(3, 5), F(2, 5)] and w == [F(1, 3), F(2, 3)]
    assert xi1 == [F(5, 3), F(-2, 3)] and xi2 == [F(13, 3), F(14, 3)]
    rho = max(1 - a / b for a, b in zip(v, w) if b > 0)
    assert rho == F(2, 5)
    # the same matrices arise from the exponential kernel 2^(-t), which has the same values on {0, 1}
    E = lambda s: F(1, 2) ** int(s)
    assert equilibrium_vector(t, E, F(2), F(2)) == v and equilibrium_vector(t, E, F(0), F(1)) == w
    # every theta >= 0: closed forms, and the smaller trader buys back exactly when theta < 7/8
    for th in [F(k, 40) for k in range(0, 121)] + [F(7, 8) - F(1, 10**9), F(7, 8) + F(1, 10**9), F(50)]:
        vt = equilibrium_vector(t, G, F(2), F(3, 2) + 2 * th)
        wt = equilibrium_vector(t, G, F(0), F(1, 2) + 2 * th)
        assert vt == [(1 + 2 * th) / (F(3, 2) + 4 * th), (F(1, 2) + 2 * th) / (F(3, 2) + 4 * th)]
        assert wt == [2 * th / (F(1, 2) + 4 * th), (F(1, 2) + 2 * th) / (F(1, 2) + 4 * th)]
        assert min(vt) >= 0 and min(wt) >= 0
        second = Xbar * vt[1] + (X1 - Xbar) * wt[1]
        assert second == (F(1, 2) + 2 * th) * (4 * th - F(7, 2)) / ((F(3, 2) + 4 * th) * (F(1, 2) + 4 * th))
        assert (second < 0) == (th < F(7, 8))
        assert Xbar * vt[0] + (X1 - Xbar) * wt[0] > 0
        assert max(1 - a / b for a, b in zip(vt, wt) if b > 0) == 1 / (F(3, 2) + 4 * th)
    return v, w, xi1, xi2, rho


def algorithm1_unnormalised(t, G, d, gamma=F(0), phi=lambda s: F(0)):
    """Steps 1 to 3 of Algorithm 1 of the paper: the UNNORMALISED solution x of A_0 x = 1, by the
    backward recursion (9). The return value is x, not w.

    alpha_N = 1 and, for i = N-1, ..., 0,
        d * alpha_i = (d - G(h_i) + gamma*Delta_i) * alpha_{i+1}
                      + sum_{j >= i+2} (G(t_j - t_{i+1}) - G(t_j - t_i) + gamma*Delta_i) * alpha_j ;
    then B = d + gamma*phi(t_N) + gamma * sum_{j<N} phi(t_j) alpha_j, x_N = 1/B and x_i = alpha_i x_N.
    This takes O(N^2) arithmetic operations and at most N^2 evaluations of G; no matrix is formed
    or factorised, and only the N+1 numbers alpha_i are stored.

    Requirements: d != 0 (true in the model, where d = G(0)/2 + 2 theta > 0) and the scalar
    divisor B != 0; ZeroDivisionError is raised otherwise. Nothing is assumed about the
    normalising sum Z = sum(x): it can be zero although B is not, see
    normalisation_guard_example(). Under condition (4) all alpha_i >= 0 and alpha_N = 1, so that
    B >= d > 0 and Z > 0.
    """
    N = len(t) - 1
    alpha = [F(0)] * (N + 1)
    alpha[N] = F(1)
    for i in range(N - 1, -1, -1):
        delta = phi(t[i + 1]) - phi(t[i])
        acc = (d - G(t[i + 1] - t[i]) + gamma * delta) * alpha[i + 1]
        for j in range(i + 2, N + 1):
            acc += (G(t[j] - t[i + 1]) - G(t[j] - t[i]) + gamma * delta) * alpha[j]
        alpha[i] = acc / d
    B = d + gamma * phi(t[N]) + gamma * sum(phi(t[j]) * alpha[j] for j in range(N))
    return [a / B for a in alpha]


def algorithm1_w(t, G, d, gamma=F(0), phi=lambda s: F(0)):
    """Algorithm 1 complete: the normalised vector w = x / Z, with its inputs and both divisions
    checked. Raises ValueError with a message that says which requirement fails:
      * the grid must have at least two dates and be strictly increasing;
      * d must be nonzero;
      * the scalar divisor B of step 3 must be nonzero (otherwise x does not exist this way);
      * the normalising sum Z of step 4 must be nonzero (otherwise x exists but w does not).
    No sign is checked: outside condition (4) the returned w can have negative components.
    """
    if len(t) < 2 or any(t[i + 1] <= t[i] for i in range(len(t) - 1)):
        raise ValueError("the grid needs at least two strictly increasing dates")
    if d == 0:
        raise ValueError("d = G(0)/2 + 2 theta must be nonzero")
    try:
        x = algorithm1_unnormalised(t, G, d, gamma, phi)
    except ZeroDivisionError:
        raise ValueError("the scalar divisor B of step 3 is zero") from None
    Z = sum(x)
    if Z == 0:
        raise ValueError("the normalising sum Z of step 4 is zero: w is not defined")
    return [xi / Z for xi in x]


def check_recursion_algorithm(trials, rng):
    """Algorithm 1 agrees exactly with Gaussian elimination, whether or not condition (4) holds."""
    for _ in range(trials):
        t = _random_grid(rng, rng.randint(1, 7))
        vals = [F(rng.randint(0, 3), 4)]
        for _ in t[1:]:
            vals.append(vals[-1] + F(rng.randint(0, 5), rng.randint(2, 7)))
        phi = lambda s, t=t, vals=vals: vals[t.index(s)]
        gam, d = F(rng.randint(0, 4), 3), F(rng.randint(3, 12), 5)
        G = rng.choice([cauchy, power_law(1), power_law(2)])
        assert algorithm1_unnormalised(t, G, d, gam, phi) == solve(build_M(t, G, F(0), d, gam, phi), [1] * len(t))
    return trials


def normalisation_guard_example():
    """After Algorithm 1 in the paper: two trading dates, G = 1 identically, gamma = theta = 0.
    Condition (4) fails (G(h_0) = 1 > d = 1/2). The scalar divisor B of step 3 is 1/2, so the
    unnormalised system is solved: x = (-2, 2). The normalising sum Z is zero, so step 4 is
    impossible and w is not defined; algorithm1_w() says so."""
    t, d = [F(0), F(1)], F(1, 2)
    one = lambda s: F(1)
    A = build_M(t, one, F(0), d)
    assert A == [[F(1, 2), F(1)], [F(0), F(1, 2)]]
    x = algorithm1_unnormalised(t, one, d)
    assert x == solve(A, [1, 1]) == [F(-2), F(2)] and sum(x) == 0
    try:
        algorithm1_w(t, one, d)
    except ValueError as e:
        assert "normalising sum" in str(e)
        return x
    raise AssertionError("normalising a vector with zero sum must fail")


def check_algorithm_normalisation(trials, rng):
    """Under condition (4) the scalar divisor B and the normalising sum Z of Algorithm 1 are
    positive: every alpha_i >= 0, so B >= d > 0, the solution is nonnegative and Z > 0."""
    smallest, done = None, 0
    while done < trials:
        t = _random_grid(rng, rng.randint(1, 7))
        vals = [F(rng.randint(0, 3), 4)]
        for _ in t[1:]:
            vals.append(vals[-1] + F(rng.randint(0, 5), rng.randint(2, 7)))
        phi = lambda s, t=t, vals=vals: vals[t.index(s)]
        gam, d = F(rng.randint(0, 4), 3), F(rng.randint(3, 12), 5)
        G = rng.choice([cauchy, power_law(1), power_law(2)])
        if any(G(t[i + 1] - t[i]) > d + gam * (vals[i + 1] - vals[i]) for i in range(len(t) - 1)):
            continue
        x = algorithm1_unnormalised(t, G, d, gam, phi)
        divisor = d + gam * vals[-1] + gam * sum(vals[j] * x[j] / x[-1] for j in range(len(t) - 1))
        assert divisor >= d > 0 and min(x) >= 0 and sum(x) > 0
        assert algorithm1_w(t, G, d, gam, phi) == normalised(solve(build_M(t, G, F(0), d, gam, phi), [1] * len(t)))
        smallest = sum(x) if smallest is None else min(smallest, sum(x))
        done += 1
    return done, smallest


def risk_aversion_table():
    """Section 2.6: theta_w(N, gamma) = max(0, (N-1)/(4(N+1)) - gamma/(2N)) for G = 1/(1+t), phi(t) = t,
    on the equidistant grid of [0, 1] (Proposition 2.7), checked on both sides of the level."""
    G, rows = power_law(1), []
    for N in (2, 4, 10, 20):
        row = [N]
        for gam in (F(0), F(1)):
            t = [F(k, N) for k in range(N + 1)]
            th = max(F(0), F(N - 1, 4 * (N + 1)) - gam / (2 * N))
            assert min(equilibrium_vector(t, G, F(0), F(1, 2) + 2 * th, gam, lambda s: s)) >= 0
            if th > 0:
                below = equilibrium_vector(t, G, F(0), F(1, 2) + 2 * (th - F(1, 10**6)), gam, lambda s: s)
                assert min(below) < 0
            row.append(th)
        rows.append(row)
    assert [r[1:] for r in rows] == [[F(1, 12), F(0)], [F(3, 20), F(1, 40)], [F(9, 44), F(17, 110)],
                                     [F(19, 84), F(169, 840)]]
    return rows


def nonbinding_grid_example():
    """Section 2.6: on the grid {0, 1/10, 1} (gamma = 0, G = 1/(1+t)) the last step is not the
    binding one. The unnormalised solution of A_0 x = 1 is, with d = 1/2 + 2 theta,
        x_0 = 8 (836 th^2 - 171 th + 5) / (209 (4 th + 1)^3),  x_1 = 2 (76 th - 1) / (19 (4 th + 1)^2),
        x_2 = 2 / (4 th + 1),
    so w has a negative component exactly for th < 1/76 and for th between the two roots of
    836 th^2 - 171 th + 5 (about 0.0353 and 0.1692): the set of such th is not an interval."""
    G, t = power_law(1), [F(0), F(1, 10), F(1)]
    for th in [F(k, 400) for k in range(0, 121)]:
        x = solve(build_M(t, G, F(0), F(1, 2) + 2 * th), [1, 1, 1])
        assert x == [8 * (836 * th**2 - 171 * th + 5) / (209 * (4 * th + 1)**3),
                     2 * (76 * th - 1) / (19 * (4 * th + 1)**2), 2 / (4 * th + 1)]
        # the normalising sum is positive, so w = x / sum(x) is defined and has the signs of x
        assert sum(x) == 4 * (5016 * th**2 + 890 * th + 109) / (209 * (4 * th + 1)**3) > 0
        negative = min(x) < 0
        assert negative == (th < F(1, 76) or 836 * th**2 - 171 * th + 5 < 0)
    signs = ["-" if min(solve(build_M(t, G, F(0), F(1, 2) + 2 * th), [1, 1, 1])) < 0 else "+"
             for th in (F(0), F(1, 50), F(1, 10), F(1, 5))]
    assert signs == ["-", "+", "-", "+"]
    # the level that the formula of Proposition 2.7 would give, and the bound from condition (4)
    return F(1, 2) * G(F(9, 10)) - F(1, 4), F(1, 2) * G(F(1, 10)) - F(1, 4), signs


def main():
    quick = "--quick" in sys.argv
    rng = random.Random(20261110)

    off, mn = check_theorem_convex(150 if quick else 600, rng)
    print(f"[Thm 2.1] convex kernels: max off-diagonal of K = {off} (<= 0), min component = {mn} (>= 0)")

    print(f"[Thm 2.5] monotone kernels, any gamma and phi, w-system: min component = {check_theorem_monotone(100 if quick else 600, rng)} (>= 0)")

    cv, cw = check_theorem_oscillation(100 if quick else 600, rng)
    print(f"[Thm 2.2] below-threshold instances with a negative component: v-system {cv}/{cv}, w-system {cw}/{cw}")

    print(f"[Thm 2.1] strict part: theta slightly above the level, min component = {float(check_strict_positivity(60 if quick else 300, rng)):.3e} (> 0)")
    print(f"[Thm 2.5] sharp step condition, irregular grids: min component = {check_sharp_monotone(60 if quick else 300, rng)} (>= 0)")
    print(f"[Prop 2.7] exact critical level of a grid whose last step is binding: {check_exact_threshold(40 if quick else 200, rng)} instances pass")
    v, w, xi1, xi2, rho = inventory_example()
    print("[Ex 2.9] v =", [str(a) for a in v], " w =", [str(a) for a in w],
          " inventories (1, 9): xi_1 =", [str(a) for a in xi1], " xi_2 =", [str(a) for a in xi2], " rho =", rho)
    print("[Ex 2.9] every theta in a rational sample of [0, 50]: closed forms hold, buy-back exactly when theta < 7/8")

    print(f"[Alg 1] backward recursion equals Gaussian elimination exactly: {check_recursion_algorithm(60 if quick else 300, rng)} instances")
    print("[Alg 1] two dates, G = 1, gamma = theta = 0: x =", [str(a) for a in normalisation_guard_example()],
          "has zero sum, so w is undefined (condition (4) fails)")
    done, smallest = check_algorithm_normalisation(60 if quick else 300, random.Random(20261118))  # own stream: earlier results unchanged
    print(f"[Alg 1] under condition (4): scalar divisor B and normalising sum Z positive in {done} instances, smallest Z = {smallest}")
    print("[Sec 2.6] theta_w(N, gamma) for gamma = 0 and 1:", [(r[0], str(r[1]), str(r[2])) for r in risk_aversion_table()])
    last, step, signs = nonbinding_grid_example()
    print(f"[Sec 2.6] grid {{0, 1/10, 1}}: last-step formula {last}, bound from (4) {step}; "
          f"negative component at theta = 0, 1/50, 1/10, 1/5: {signs} (not an interval)")

    print("[phi]  non-convex phi, n=2, gamma=10, theta=1/4, grid {0,1,2}: A^{-1} 1 =",
          [str(x) for x in nonconvex_phi_example()])
    print(f"[jump] kernel with a jump at 0, theta=0: min component = {float(jump_kernel_check(50 if quick else 300, rng)):.3e} (>= 0, exact test)")

    print("[notes] hand-computed examples of the study notes:", study_notes_examples())

    for row in check_sharpness():
        print(f"[sharp] {row[0]!s:>2}  gamma={row[1]}  min component = {float(row[2]):+.4f}")

    w = counterexample_w()
    print("[CE-w] G(t)=(9/10)^t (1+cos(2 pi t/3)), grid {0,1,2,3}, theta=G(0)/4:")
    print("       w =", [str(x) for x in w], "~", [round(float(x), 5) for x in w])
    assert w[0] < 0

    n, horizon, v = counterexample_v()
    print(f"[CE-v] G(t)=1/(1+t^2), smallest equidistant grid found: N={n}, T={horizon}, theta=G(0)/4:")
    print("       v ~", [round(float(x), 6) for x in v], " exact min =", min(v))
    n, horizon, v = counterexample_v(N=8, T=F(1))
    print(f"[CE-v] G(t)=1/(1+t^2), N=8, T=1, theta=G(0)/4:")
    print("       v ~", [round(float(x), 5) for x in v])
    assert min(v) < 0

    if not quick:
        print("[scan] 1/(1+t^2), T=2: first N (equidistant) with a negative entry of v")
        for m, hit in threshold_scan_cauchy([1, 2], [4, 8, 16, 32]):
            print(f"       theta = {m} * theta*: {hit}")
    print("all assertions passed")


if __name__ == "__main__":
    main()
