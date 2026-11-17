import Mathlib

/-!
Proj Alpha, problem 01: the two counterexamples of the paper (Proposition 2.6) and the
inventory example (Example 2.9), checked by Lean.

LESSON 1. How to read this file.

* `import Mathlib` loads the shared library of already-checked mathematics.
* `def` defines something (a number, a function, a matrix).
* `theorem name (hypotheses) : statement := by tactics` states a claim and proves it.
  Everything after `by` is a list of *tactics*: commands that transform the goal
  until nothing is left. If any step is wrong, Lean refuses the whole file.
* `ℚ` is the rational numbers, `ℝ` the reals. `Fin 4` is the set {0, 1, 2, 3},
  used as an index set. A vector of length 4 is a function `Fin 4 → ℚ`.
* `M *ᵥ x` is the matrix-vector product, `∑ i, x i` is the sum of the entries.

The tactics used here:
* `simp [defs]`   : unfold definitions and simplify (computes sums, `if`s, arithmetic).
* `norm_num`      : prove numerical facts like `1/(1 + (2/5)^2) = 25/29`.
* `linarith`      : given linear equations and inequalities as hypotheses, prove a
                    linear consequence. This is what solves our linear systems.
-/


open Matrix

namespace ProjAlpha.Problem01

/-! ## The general matrix of the paper

On a grid `t 0 < ... < t (n-1)`, with kernel `G`, coupling constant `c` and diagonal `D`:

    M i j = G (t j - t i)      if i < j
    M i i = D
    M i j = c * G (t i - t j)  if i > j

The equilibrium vector is `x / (∑ x)` where `M x = (1, ..., 1)`.
-/

/-- The paper's matrix, written once for every grid size `n`. -/
def gameMatrix {n : ℕ} (G : ℚ → ℚ) (c D : ℚ) (t : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i < j then G (t j - t i) else if i = j then D else c * G (t i - t j)

/-! ## Counterexample 1: a kernel that is not monotone breaks the `w`-conjecture

Kernel `G(t) = (9/10)^t (1 + cos(2πt/3))` on the grid `0, 1, 2, 3`.
At integers the cosine is `1, -1/2, -1/2, 1`, so `G = 2, 9/20, 81/200, 729/500`
(the real-number check of these four values is `rebound_values` below).
The `w`-system has `c = 0` and `D = G(0)/2 + 2θ` with `θ = G(0)/4`, the conjectured threshold.
-/

/-- The kernel at the integers 0, 1, 2, 3 (values for other arguments are irrelevant). -/
def reboundQ (s : ℚ) : ℚ :=
  if s = 0 then 2 else if s = 1 then 9/20 else if s = 2 then 81/200 else 729/500

def gridW : Fin 4 → ℚ := ![0, 1, 2, 3]

/-- **Counterexample 1.** At `θ = G(0)/4`, every solution of `M x = 1` has a negative first
entry and a positive total, so the normalised equilibrium vector `w = x / ∑ x` has `w 0 < 0`.
(The paper's exact value is `w = (-1673, 39880, 49600, 64000) / 151807`.) -/
theorem counterexample_w (x : Fin 4 → ℚ)
    (hx : gameMatrix reboundQ 0 (reboundQ 0 / 2 + 2 * (reboundQ 0 / 4)) gridW *ᵥ x = fun _ => 1) :
    x 0 < 0 ∧ 0 < ∑ i, x i := by
  -- Read off the four equations, one per row.
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  -- Unfold the matrix and compute every entry.
  simp [gameMatrix, gridW, reboundQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  rw [Fin.sum_univ_four]
  -- Now four linear equations; `linarith` finds the combination that proves each claim.
  constructor <;> linarith

/-- The same system, solved exactly: the solution is unique and equals the paper's. -/
theorem counterexample_w_exact (x : Fin 4 → ℚ)
    (hx : gameMatrix reboundQ 0 (reboundQ 0 / 2 + 2 * (reboundQ 0 / 4)) gridW *ᵥ x = fun _ => 1) :
    x = ![-1673/128000, 997/3200, 31/80, 1/2] := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp [gameMatrix, gridW, reboundQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  -- Two vectors are equal if they agree at every index `i`.
  funext i
  fin_cases i <;> simp <;> linarith

/-- The four kernel values, checked over the real numbers from the actual formula. -/
theorem rebound_values :
    (9/10 : ℝ)^(0:ℕ) * (1 + Real.cos (2 * Real.pi * 0 / 3)) = 2 ∧
    (9/10 : ℝ)^(1:ℕ) * (1 + Real.cos (2 * Real.pi * 1 / 3)) = 9/20 ∧
    (9/10 : ℝ)^(2:ℕ) * (1 + Real.cos (2 * Real.pi * 2 / 3)) = 81/200 ∧
    (9/10 : ℝ)^(3:ℕ) * (1 + Real.cos (2 * Real.pi * 3 / 3)) = 729/500 := by
  -- cos(2π/3) = cos(π - π/3) = -cos(π/3) = -1/2
  have c1 : Real.cos (2 * Real.pi * 1 / 3) = -1/2 := by
    have : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  -- cos(4π/3) = cos(π/3 + π) = -cos(π/3) = -1/2
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -1/2 := by
    have : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  -- cos(2π) = 1
  have c3 : Real.cos (2 * Real.pi * 3 / 3) = 1 := by
    have : 2 * Real.pi * 3 / 3 = 2 * Real.pi := by ring
    rw [this, Real.cos_two_pi]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [c1]; norm_num
  · rw [c2]; norm_num
  · rw [c3]; norm_num

/-! ## Counterexample 2: a monotone kernel that is not convex breaks the `v`-conjecture

Kernel `G(t) = 1/(1 + t²)` on the grid `0, 1/5, 2/5, 3/5, 4/5`, two players
(`c = 2`, `D = 3G(0)/2 + 2θ`) at the conjectured threshold `θ = G(0)/4 = 1/4`.
-/

def cauchy (s : ℚ) : ℚ := 1 / (1 + s ^ 2)

def gridV : Fin 5 → ℚ := ![0, 1/5, 2/5, 3/5, 4/5]

/-- **Counterexample 2.** Every solution of `M x = 1` has `x 1 < 0` and a positive total,
so the normalised equilibrium vector has a negative second entry. -/
theorem counterexample_v (x : Fin 5 → ℚ)
    (hx : gameMatrix cauchy 2 (3 * cauchy 0 / 2 + 2 * (cauchy 0 / 4)) gridV *ᵥ x = fun _ => 1) :
    x 1 < 0 ∧ 0 < ∑ i, x i := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  have h4 := congrFun hx 4
  simp [gameMatrix, gridV, cauchy, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five]
  constructor <;> linarith

/-- The paper's exact value:
`v 1 = x 1 / (sum of x) = -52421434170942304 / 94908984524711400105`. -/
theorem counterexample_v_value (x : Fin 5 → ℚ)
    (hx : gameMatrix cauchy 2 (3 * cauchy 0 / 2 + 2 * (cauchy 0 / 4)) gridV *ᵥ x = fun _ => 1) :
    x 1 / ∑ i, x i = -52421434170942304 / 94908984524711400105 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  have h4 := congrFun hx 4
  simp [gameMatrix, gridV, cauchy, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  -- Solve the system exactly, one unknown at a time.
  have e0 : x 0 = 57689402323330361271 / 141663770458079540542 := by linarith
  have e1 : x 1 = -26210717085471152 / 70831885229039770271 := by linarith
  have e2 : x 2 = 3896456428180431948 / 70831885229039770271 := by linarith
  have e3 : x 3 = 6540995938293075298 / 70831885229039770271 := by linarith
  have e4 : x 4 = 8198549451302483323 / 70831885229039770271 := by linarith
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4]
  norm_num

/-! ## Nonnegative basis vectors do not make every trader's strategy one-directional

Kernel `G(t) = 1/(1 + t)` (convex, decreasing) on the two-point grid `{0, 1}`, two traders, no
risk aversion, at the critical level `θ = G(0)/4`. Both basis vectors are strictly positive:
`v = (3/5, 2/5)` and `w = (1/3, 2/3)`. With inventories `X₁ = 1` and `X₂ = 9` (average `5`),
trader 1's equilibrium strategy `5 v - 4 w` is `(5/3, -2/3)`: a purchase at the second date.
This is Example 2.9 of the paper.
-/

def hyperbolic (s : ℚ) : ℚ := 1 / (1 + s)

def gridTwo : Fin 2 → ℚ := ![0, 1]

theorem inventory_example (x y : Fin 2 → ℚ)
    (hx : gameMatrix hyperbolic 2 (3 * hyperbolic 0 / 2 + 2 * (hyperbolic 0 / 4)) gridTwo *ᵥ x
      = fun _ => 1)
    (hy : gameMatrix hyperbolic 0 (hyperbolic 0 / 2 + 2 * (hyperbolic 0 / 4)) gridTwo *ᵥ y
      = fun _ => 1) :
    -- the normalised vectors v = x / ∑ x and w = y / ∑ y
    (x 0 / ∑ i, x i = 3/5 ∧ x 1 / ∑ i, x i = 2/5) ∧
    (y 0 / ∑ i, y i = 1/3 ∧ y 1 / ∑ i, y i = 2/3) ∧
    -- trader 1's strategy 5 v - 4 w
    (5 * (x 0 / ∑ i, x i) - 4 * (y 0 / ∑ i, y i) = 5/3 ∧
     5 * (x 1 / ∑ i, x i) - 4 * (y 1 / ∑ i, y i) = -2/3) := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have k0 := congrFun hy 0
  have k1 := congrFun hy 1
  simp [gameMatrix, gridTwo, hyperbolic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    at h0 h1 k0 k1
  norm_num at h0 h1 k0 k1
  have ex0 : x 0 = 3/7 := by linarith
  have ex1 : x 1 = 2/7 := by linarith
  have ey1 : y 1 = 1 := by linarith
  have ey0 : y 0 = 1/2 := by linarith
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ex0, ex1, ey0, ey1]
  norm_num

end ProjAlpha.Problem01

-- Which basic axioms do the proofs rest on? (Expected: only Lean's three standard axioms.)
#print axioms ProjAlpha.Problem01.counterexample_w_exact
#print axioms ProjAlpha.Problem01.counterexample_v_value
#print axioms ProjAlpha.Problem01.rebound_values
#print axioms ProjAlpha.Problem01.inventory_example
