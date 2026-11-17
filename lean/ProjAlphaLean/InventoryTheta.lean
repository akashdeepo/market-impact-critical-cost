import Mathlib
import ProjAlphaLean.Counterexamples

/-!
# Problem 01, Example 2.9 for every transaction cost level

Kernel `G(t) = 1/(1 + t)` on the two-point grid `{0, 1}`, two traders, no risk aversion, and an
arbitrary level `θ ≥ 0` of transaction costs. With inventories `1` and `9` (average `5`), the
second trade of the trader with the smaller inventory is

    5 v₁ - 4 w₁ = (1/2 + 2θ)(4θ - 7/2) / ((3/2 + 4θ)(1/2 + 4θ)),

so it is a purchase exactly when `θ < 7/8`. In particular the buy-back persists strictly above
the critical level `θ* = 1/4` of the basis vectors.

LESSON 10. `linear_combination`. To prove an equation that follows from other equations by
multiplying them by known factors and adding, we tell Lean the factors:
`linear_combination a * h1 + b * h2` asks Lean to check, by pure algebra, that
`goal = a * h1 + b * h2`. Unlike `linarith`, the factors may contain the unknown `θ`.
-/

open Matrix

namespace ProjAlpha.Problem01

theorem inventory_example_theta (θ : ℚ) (hθ : 0 ≤ θ) (x y : Fin 2 → ℚ)
    (hx : gameMatrix hyperbolic 2 (3 * hyperbolic 0 / 2 + 2 * θ) gridTwo *ᵥ x = fun _ => 1)
    (hy : gameMatrix hyperbolic 0 (hyperbolic 0 / 2 + 2 * θ) gridTwo *ᵥ y = fun _ => 1) :
    5 * (x 1 / ∑ i, x i) - 4 * (y 1 / ∑ i, y i)
      = (1/2 + 2*θ) * (4*θ - 7/2) / ((3/2 + 4*θ) * (1/2 + 4*θ)) := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have k0 := congrFun hy 0
  have k1 := congrFun hy 1
  simp [gameMatrix, gridTwo, hyperbolic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    at h0 h1 k0 k1
  norm_num at h0 h1 k0 k1
  -- the two systems, solved up to their determinants
  have e1 : x 1 * ((3/2 + 2*θ)^2 - 1/2) = 1/2 + 2*θ := by
    linear_combination (3/2 + 2*θ) * h1 - h0
  have es : (x 0 + x 1) * ((3/2 + 2*θ)^2 - 1/2) = 3/2 + 4*θ := by
    linear_combination (1/2 + 2*θ) * h0 + (1 + 2*θ) * h1
  have f1 : y 1 * (1/2 + 2*θ) = 1 := by linear_combination k1
  have fs : (y 0 + y 1) * (1/2 + 2*θ)^2 = 1/2 + 4*θ := by
    linear_combination (1/2 + 2*θ) * k0 + (2*θ) * k1
  have hA : 0 < (3/2 + 2*θ)^2 - 1/2 := by nlinarith
  have hB : 0 < 3/2 + 4*θ := by linarith
  have hC : 0 < 1/2 + 2*θ := by linarith
  have hD : 0 < 1/2 + 4*θ := by linarith
  have hsx : x 0 + x 1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at es
    linarith
  have hsy : y 0 + y 1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at fs
    linarith
  -- the second components of the normalised vectors v and w
  have ev : x 1 / (x 0 + x 1) = (1/2 + 2*θ) / (3/2 + 4*θ) := by
    rw [div_eq_div_iff hsx hB.ne']
    have h : (x 1 * (3/2 + 4*θ) - (1/2 + 2*θ) * (x 0 + x 1)) * ((3/2 + 2*θ)^2 - 1/2) = 0 := by
      linear_combination (3/2 + 4*θ) * e1 - (1/2 + 2*θ) * es
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hA.ne'
  have ew : y 1 / (y 0 + y 1) = (1/2 + 2*θ) / (1/2 + 4*θ) := by
    rw [div_eq_div_iff hsy hD.ne']
    have h : (y 1 * (1/2 + 4*θ) - (1/2 + 2*θ) * (y 0 + y 1)) * (1/2 + 2*θ)^2 = 0 := by
      linear_combination (1/2 + 4*θ) * (1/2 + 2*θ) * f1 - (1/2 + 2*θ) * fs
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h (pow_pos hC 2).ne'
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ev, ew]
  have hB' := hB.ne'
  have hD' := hD.ne'
  field_simp
  ring

/-- The trader with the smaller inventory buys back at the second date exactly when `θ < 7/8`. -/
theorem inventory_buyback_iff (θ : ℚ) (hθ : 0 ≤ θ) (x y : Fin 2 → ℚ)
    (hx : gameMatrix hyperbolic 2 (3 * hyperbolic 0 / 2 + 2 * θ) gridTwo *ᵥ x = fun _ => 1)
    (hy : gameMatrix hyperbolic 0 (hyperbolic 0 / 2 + 2 * θ) gridTwo *ᵥ y = fun _ => 1) :
    5 * (x 1 / ∑ i, x i) - 4 * (y 1 / ∑ i, y i) < 0 ↔ θ < 7/8 := by
  rw [inventory_example_theta θ hθ x y hx hy]
  have hpos : (0 : ℚ) < (3/2 + 4*θ) * (1/2 + 4*θ) := by positivity
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have : 0 ≤ (1/2 + 2*θ) * (4*θ - 7/2) / ((3/2 + 4*θ) * (1/2 + 4*θ)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
    linarith
  · intro h
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hpos

/-- **Proposition 2.8, the equivalence.** The `k`th trade `X̄ v + (X - X̄) w` of a trader with
inventory `X` is nonnegative exactly when `X w ≥ X̄ (w - v)`. -/
theorem inventory_condition (Xbar X v w : ℝ) :
    0 ≤ Xbar * v + (X - Xbar) * w ↔ Xbar * (w - v) ≤ X * w := by
  have e : Xbar * v + (X - Xbar) * w = X * w - Xbar * (w - v) := by ring
  rw [e]
  exact sub_nonneg

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.inventory_condition
#print axioms ProjAlpha.Problem01.inventory_example_theta
#print axioms ProjAlpha.Problem01.inventory_buyback_iff
