import Mathlib
import ProjAlphaLean.LemmaK

/-!
# Problem 01, Lemma 3.3, the risk-aversion part

With risk aversion the matrix `A_c` gains the term `γ Φ`, where `Φ k j = φ(t_{min(k, j)})`.
Paper: "For `i > j` the entries ... are all equal to `φ(t_j)`, so `K^φ_ij = 0`. For `1 ≤ i < j`
... nonpositive by convexity. For `i = 0 < j` ... `≤ 0` because `φ` is nondecreasing."

LESSON 5. Hypotheses on an interval. `MonotoneOn φ (Icc (t 0) (t N))` says `φ` is
nondecreasing on the closed interval `[t 0, t N]`; to use it at a grid point we must show the
point lies in the interval, which is what `mem_Icc` and `ht.monotone` are for.
-/

namespace ProjAlpha.Problem01

open Set

/-- Entry `k` of column `j` of `Φ`: `φ(t_{min(j, k)})`. -/
noncomputable def phicol (φ : ℝ → ℝ) (t : ℕ → ℝ) (j k : ℕ) : ℝ := φ (t (min j k))

/-- **Lemma 3.3, the `φ` part.** Off-diagonal entries of `T Φ` are `≤ 0`. -/
theorem lemmaPhi (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht : StrictMono t) {φ : ℝ → ℝ}
    (hφm : MonotoneOn φ (Icc (t 0) (t N))) (hφc : ConvexOn ℝ (Icc (t 0) (t N)) φ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) :
    Tapp N t (phicol φ t j) i ≤ 0 := by
  have mem : ∀ k ≤ N, t k ∈ Icc (t 0) (t N) := fun k hk =>
    ⟨ht.monotone (Nat.zero_le k), ht.monotone hk⟩
  have pos : ∀ a b : ℕ, a < b → 0 < t b - t a := fun a b h => sub_pos.2 (ht h)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · ------------------------------------------------------------ i < j: φ part varies
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · unfold Tapp
      rw [ite_eq_left rfl]
      simp only [phicol, show min j 1 = 1 by omega, show min j 0 = 0 by omega]
      apply first_row _ (pos 0 1 one_pos)
      exact hφm (mem 0 (Nat.zero_le N)) (mem 1 hN) (ht one_pos).le
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      unfold Tapp
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
      simp only [phicol, show min j k = k by omega, show min j (k + 1) = k + 1 by omega,
        show min j (k + 1 + 1) = k + 1 + 1 by omega]
      have key := hφc.slope_mono_adjacent (mem k (by omega)) (mem (k + 1 + 1) (by omega))
        (ht (Nat.lt_succ_self k)) (ht (Nat.lt_succ_self (k + 1)))
      linarith
  · ------------------------------------------------------------ i > j: φ part constant
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    unfold Tapp
    rw [ite_eq_right (by omega)]
    by_cases hN' : k + 1 = N
    · rw [ite_eq_left hN']
      subst hN'
      simp only [phicol, Nat.add_sub_cancel, show min j (k + 1) = j by omega,
        show min j k = j by omega, sub_self, zero_div, le_refl]
    · rw [ite_eq_right hN', Nat.add_sub_cancel]
      simp only [phicol, show min j (k + 1) = j by omega, show min j k = j by omega,
        show min j (k + 1 + 1) = j by omega, sub_self, zero_div, le_refl]

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.lemmaPhi
