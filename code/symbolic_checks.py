"""Symbolic checks with SymPy (exact), independent of verify.py.

Re-derives: the positivity of v for every theta on the 2-step grid (Figure 2, N = 2); the
example showing that T*Phi can have a positive off-diagonal entry when phi is not convex; the
first-order conditions of the game in Example 2.9; and the formulas of Example 2.9 for every
theta. Run:  python symbolic_checks.py   (needs SymPy).
"""
import sympy as S

th = S.symbols("theta", nonnegative=True)
half = S.Rational(1, 2)


def mats(ts, G, c, theta, gamma=0, phi=lambda t: 0):
    m = len(ts)
    Gam = S.Matrix(m, m, lambda i, j: G(abs(ts[i] - ts[j])))
    L = S.Matrix(m, m, lambda i, j: G(0) / 2 if i == j else (G(ts[i] - ts[j]) if i > j else 0))
    Phi = S.Matrix(m, m, lambda i, j: phi(min(ts[i], ts[j])))
    return Gam, L, Phi, Gam + (c - 1) * L + 2 * theta * S.eye(m) + gamma * Phi


G = lambda t: 1 / (1 + S.sympify(t))

# --- R2: N = 2, T = 1, c = 2: v is positive for every theta >= 0
ts = [S.Integer(0), half, S.Integer(1)]
_, _, _, A = mats(ts, G, 2, th)
x = A.LUsolve(S.ones(3, 1))
fr = [S.fraction(S.cancel(c)) for c in x]
fr = [(-a, -b) if S.Poly(b, th).LC() < 0 else (a, b) for a, b in fr]
num = [S.factor(a) for a, b in fr]
den = [S.factor(b) for a, b in fr]
print("N=2 unnormalised v: numerators", num)
print("             denominators", set(den))
for n_ in num:
    assert all(c > 0 for c in S.Poly(S.expand(n_), th).all_coeffs())
for d_ in den:
    assert all(c > 0 for c in S.Poly(S.expand(d_), th).all_coeffs())
print("  all coefficients positive -> v > 0 for every theta >= 0 on this grid")

# --- R3: (T Phi)_{1,2} = 1 for dates 0,1,2 and phi = min(t,1)
ts = [S.Integer(0), S.Integer(1), S.Integer(2)]
phi = lambda t: S.Min(t, 1)
Phi = S.Matrix(3, 3, lambda i, j: phi(min(ts[i], ts[j])))
T = S.zeros(3)
for i in range(2):
    q = 1 / (ts[i + 1] - ts[i]); T[i, i] += q; T[i + 1, i + 1] += q; T[i, i + 1] -= q; T[i + 1, i] -= q
print("T*Phi =", (T * Phi).tolist(), " entry (1,2) =", (T * Phi)[1, 2])
assert (T * Phi)[1, 2] == 1

# --- Example 2.9: first-order conditions of the game, and the formulas in theta
ts = [S.Integer(0), S.Integer(1)]
Gam, L, _, A2 = mats(ts, G, 2, th)
_, _, _, A0 = mats(ts, G, 0, th)
v = A2.LUsolve(S.ones(2, 1)); v = S.simplify(v / sum(v))
w = A0.LUsolve(S.ones(2, 1)); w = S.simplify(w / sum(w))
print("v =", list(v), " w =", list(w))
xi1, xi2 = S.simplify(5 * v - 4 * w), S.simplify(5 * v + 4 * w)
H = Gam + 2 * th * S.eye(2)
f1, f2 = S.simplify(H * xi1 + L * xi2), S.simplify(H * xi2 + L * xi1)
assert S.simplify(f1[0] - f1[1]) == 0 and S.simplify(f2[0] - f2[1]) == 0      # constant vectors, every theta
print("first-order conditions hold for every theta; multipliers at theta=1/4:",
      f1[0].subs(th, S.Rational(1, 4)), f2[0].subs(th, S.Rational(1, 4)))
second = S.factor(xi1[1])
print("xi_{1,1}(theta) =", second)
assert S.simplify(second - (4 * th + 1) * (8 * th - 7) / ((8 * th + 1) * (8 * th + 3))) == 0
assert S.simplify(second - (half + 2 * th) * (4 * th - S.Rational(7, 2)) / ((S.Rational(3, 2) + 4 * th) * (half + 4 * th))) == 0
rho = S.simplify(1 - v[1] / w[1])
assert S.simplify(rho - 1 / (S.Rational(3, 2) + 4 * th)) == 0
print("rho(theta) =", rho, "  first ratio 1 - v0/w0 =", S.factor(S.simplify(1 - v[0] / w[0])))

# --- the level of the 20-step grid used in the README animation, for w (Proposition 2.7)
print("w level on the 20-step grid of [0,1]:", S.Rational(1, 2) * G(S.Rational(1, 20)) - S.Rational(1, 4), "= (19/21) * 1/4")
print("all checks passed")
