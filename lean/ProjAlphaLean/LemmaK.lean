import Mathlib

/-!
# Problem 01, Lemma 3.3: the sign pattern of `K = T A_c` (the case `γ = 0`)

Paper: "Let `G` be convex and nonincreasing on `[0, ∞)` ... If `D_c ≥ max(1, c) G(0)`,
then every off-diagonal entry of `K = T A_c` is nonpositive."

LESSON 2. Splitting a proof into helper lemmas.

The paper's proof has a handful of cases (first row, last row, far from the diagonal on
either side, next to the diagonal on either side). We prove one small `lemma` per kind of
inequality, with plain real numbers `a, b, e, y, z`, and then the main theorem only has to
work out which case it is in and plug in the grid points. This is how large Lean proofs are
organised: small facts that are easy to check, then an assembly.

New things in this file:
* `ConvexOn ℝ (Ici 0) G` : "G is convex on [0, ∞)". `Ici 0` is the interval [0, ∞).
* `AntitoneOn G (Ici 0)` : "G is nonincreasing on [0, ∞)".
* `StrictMono t`          : the grid is strictly increasing, t 0 < t 1 < t 2 < ...
* `hG.slope_mono_adjacent` : Mathlib's fact that slopes of a convex function increase.
* `subst`                 : replace a variable by what it is equal to.
* `ring`                  : prove an algebraic identity (here, rearranging fractions).
* `omega`                 : prove facts about whole numbers, like `k + 1 ≠ 0`.
* `rcases`, `by_cases`    : split into cases.
-/

namespace ProjAlpha.Problem01

open Set

/-- Entry `k` of column `j` of the matrix `A_c` (with `γ = 0`): `G(t_j - t_k)` above the
diagonal, `D` on it, `c G(t_k - t_j)` below it. -/
noncomputable def col (G : ℝ → ℝ) (c D : ℝ) (t : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if k < j then G (t j - t k) else if k = j then D else c * G (t k - t j)

/-- Row `i` of `T m`, on the grid `t 0 < ... < t N`: the difference of the slopes of `m`
to the left and to the right of `t i` (one-sided at the two ends). -/
noncomputable def Tapp (N : ℕ) (t : ℕ → ℝ) (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then -(m 1 - m 0) / (t 1 - t 0)
  else if i = N then (m N - m (N - 1)) / (t N - t (N - 1))
  else (m i - m (i - 1)) / (t i - t (i - 1)) - (m (i + 1) - m i) / (t (i + 1) - t i)

variable {G : ℝ → ℝ}

/-! ## Helper lemmas: one per kind of entry -/

/-- Far above the diagonal: three points `a < b < e` where `G` is convex. -/
lemma conv_left (hG : ConvexOn ℝ (Ici 0) G) {a b e p q : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbe : b < e) (hp : p = e - b) (hq : q = b - a) :
    (G b - G e) / p - (G a - G b) / q ≤ 0 := by
  have key := hG.slope_mono_adjacent (mem_Ici.2 ha) (mem_Ici.2 (by linarith)) hab hbe
  subst hp hq
  have e1 : (G b - G e) / (e - b) = -((G e - G b) / (e - b)) := by ring
  have e2 : (G a - G b) / (b - a) = -((G b - G a) / (b - a)) := by ring
  rw [e1, e2]
  linarith

/-- Far below the diagonal: the same, for `c G` with `c ≥ 0`. -/
lemma conv_right (hG : ConvexOn ℝ (Ici 0) G) {c : ℝ} (hc : 0 ≤ c) {a b e p q : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbe : b < e) (hp : p = b - a) (hq : q = e - b) :
    (c * G b - c * G a) / p - (c * G e - c * G b) / q ≤ 0 := by
  have key := hG.slope_mono_adjacent (mem_Ici.2 ha) (mem_Ici.2 (by linarith)) hab hbe
  subst hp hq
  have e1 : (c * G b - c * G a) / (b - a) = c * ((G b - G a) / (b - a)) := by ring
  have e2 : (c * G e - c * G b) / (e - b) = c * ((G e - G b) / (e - b)) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left key hc
  linarith

/-- Just above the diagonal (the paper's inequality (3.3)): needs `D ≥ G(0)`. -/
lemma adj_upper (hG : ConvexOn ℝ (Ici 0) G) {y z p D : ℝ} (hy : 0 < y) (hyz : y < z)
    (hp : p = z - y) (hD : G 0 ≤ D) :
    (G y - G z) / p - (D - G y) / y ≤ 0 := by
  have key := hG.slope_mono_adjacent (x := 0) (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith))
    hy hyz
  subst hp
  rw [sub_zero] at key
  have e1 : (G y - G z) / (z - y) = -((G z - G y) / (z - y)) := by ring
  have e2 : (G y - G 0) / y + (D - G y) / y = (D - G 0) / y := by ring
  have e3 : 0 ≤ (D - G 0) / y := div_nonneg (by linarith) hy.le
  rw [e1]
  linarith

/-- Just below the diagonal (the paper's inequality (3.4)): needs `D ≥ c G(0)`. -/
lemma adj_lower (hG : ConvexOn ℝ (Ici 0) G) {c : ℝ} (hc : 0 ≤ c) {y z q D : ℝ} (hy : 0 < y)
    (hyz : y < z) (hq : q = z - y) (hD : c * G 0 ≤ D) :
    (c * G y - D) / y - (c * G z - c * G y) / q ≤ 0 := by
  have key := hG.slope_mono_adjacent (x := 0) (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith))
    hy hyz
  subst hq
  rw [sub_zero] at key
  have e1 : (c * G z - c * G y) / (z - y) = c * ((G z - G y) / (z - y)) := by ring
  have e2 : (c * G y - D) / y - c * ((G y - G 0) / y) = -((D - c * G 0) / y) := by ring
  have e3 : 0 ≤ (D - c * G 0) / y := div_nonneg (by linarith) hy.le
  have := mul_le_mul_of_nonneg_left key hc
  rw [e1]
  linarith

/-- First and last rows: a difference quotient of a nonincreasing step is `≤ 0`. -/
lemma first_row {x y d : ℝ} (h : x ≤ y) (hd : 0 < d) : -(y - x) / d ≤ 0 := by
  have := div_nonneg (sub_nonneg.2 h) hd.le
  have e : -(y - x) / d = -((y - x) / d) := by ring
  linarith

lemma last_row {x y d : ℝ} (h : x ≤ y) (hd : 0 < d) : (x - y) / d ≤ 0 := by
  have := div_nonneg (sub_nonneg.2 h) hd.le
  have e : (x - y) / d = -((y - x) / d) := by ring
  linarith

/-! ## The lemma -/

/-- **Lemma 3.3 (γ = 0).** On any grid `t 0 < ... < t N`, if `G` is convex and nonincreasing
on `[0, ∞)`, `c ≥ 0`, and `D ≥ G(0)` and `D ≥ c G(0)`, then every off-diagonal entry of
`K = T A_c` is `≤ 0`. Entry `(i, j)` of `K` is row `i` of `T` applied to column `j`. -/
theorem lemmaK (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht : StrictMono t)
    (hG : ConvexOn ℝ (Ici 0) G) (hGa : AntitoneOn G (Ici 0))
    {c D : ℝ} (hc : 0 ≤ c) (hD1 : G 0 ≤ D) (hDc : c * G 0 ≤ D)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) :
    Tapp N t (col G c D t j) i ≤ 0 := by
  -- grid steps are positive
  have pos : ∀ a b : ℕ, a < b → 0 < t b - t a := fun a b h => sub_pos.2 (ht h)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · ------------------------------------------------------------------ first row, i = 0
    have hj0 : 0 < j := Nat.pos_of_ne_zero (Ne.symm hij)
    rw [Tapp, ite_eq_left rfl]
    apply first_row _ (pos 0 1 one_pos)
    have m0 : col G c D t j 0 = G (t j - t 0) := by simp [col, hj0]
    rw [m0]
    rcases Nat.lt_or_ge 1 j with h1 | h1
    · have m1 : col G c D t j 1 = G (t j - t 1) := by simp [col, h1]
      rw [m1]
      have := pos 0 1 one_pos
      exact hGa (mem_Ici.2 (pos 1 j h1).le) (mem_Ici.2 (pos 0 j hj0).le) (by linarith)
    · obtain rfl : j = 1 := by omega
      have m1 : col G c D t 1 1 = D := by simp [col]
      rw [m1]
      exact (hGa (mem_Ici.2 le_rfl) (mem_Ici.2 (pos 0 1 one_pos).le)
        (pos 0 1 one_pos).le).trans hD1
  · by_cases hiN : i = N
    · ---------------------------------------------------------------- last row, i = N
      subst hiN
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hjk : j ≤ k := by omega
      rw [Tapp, ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel]
      apply last_row _ (pos k (k + 1) (by omega))
      have mN : col G c D t j (k + 1) = c * G (t (k + 1) - t j) := by
        simp [col, show ¬ k + 1 < j by omega, show k + 1 ≠ j by omega]
      rw [mN]
      rcases Nat.lt_or_ge j k with h1 | h1
      · have mk : col G c D t j k = c * G (t k - t j) := by
          simp [col, show ¬ k < j by omega, show k ≠ j by omega]
        rw [mk]
        have := pos k (k + 1) (by omega)
        exact mul_le_mul_of_nonneg_left
          (hGa (mem_Ici.2 (pos j k h1).le) (mem_Ici.2 (pos j (k + 1) (by omega)).le)
            (by linarith)) hc
      · obtain rfl : j = k := by omega
        have mk : col G c D t j j = D := by simp [col]
        rw [mk]
        have hy := pos j (j + 1) (by omega)
        exact (mul_le_mul_of_nonneg_left (hGa (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy.le)
          hc).trans hDc
    · ---------------------------------------------------------------- interior rows
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Tapp, ite_eq_right (by omega), ite_eq_right hiN, Nat.add_sub_cancel]
      have s0 := pos k (k + 1) (by omega)
      have s1 := pos (k + 1) (k + 1 + 1) (by omega)
      rcases Nat.lt_or_ge (k + 1 + 1) j with h | h
      · -- far above the diagonal: j > i + 1
        have mk : col G c D t j k = G (t j - t k) := by simp [col, show k < j by omega]
        have mk1 : col G c D t j (k + 1) = G (t j - t (k + 1)) := by
          simp [col, show k + 1 < j by omega]
        have mk2 : col G c D t j (k + 1 + 1) = G (t j - t (k + 1 + 1)) := by
          simp [col, h]
        rw [mk, mk1, mk2]
        refine conv_left hG ?_ ?_ ?_ ?_ ?_
        · exact (pos _ _ h).le
        · linarith
        · linarith
        · ring
        · ring
      · rcases Nat.lt_or_ge (k + 1) j with h' | h'
        · -- just above the diagonal: j = i + 1
          obtain rfl : j = k + 1 + 1 := by omega
          have mk : col G c D t (k + 1 + 1) k = G (t (k + 1 + 1) - t k) := by simp [col]
          have mk1 : col G c D t (k + 1 + 1) (k + 1) = G (t (k + 1 + 1) - t (k + 1)) := by
            simp [col]
          have mk2 : col G c D t (k + 1 + 1) (k + 1 + 1) = D := by simp [col]
          rw [mk, mk1, mk2]
          refine adj_upper hG s1 (by linarith) (by ring) hD1
        · rcases Nat.lt_or_ge j k with h'' | h''
          · -- far below the diagonal: j < i - 1
            have mk : col G c D t j k = c * G (t k - t j) := by
              simp [col, show ¬ k < j by omega, show k ≠ j by omega]
            have mk1 : col G c D t j (k + 1) = c * G (t (k + 1) - t j) := by
              simp [col, show ¬ k + 1 < j by omega, show k + 1 ≠ j by omega]
            have mk2 : col G c D t j (k + 1 + 1) = c * G (t (k + 1 + 1) - t j) := by
              simp [col, show ¬ k + 1 + 1 < j by omega, show k + 1 + 1 ≠ j by omega]
            rw [mk, mk1, mk2]
            refine conv_right hG hc ?_ ?_ ?_ ?_ ?_
            · exact (pos _ _ h'').le
            · linarith
            · linarith
            · ring
            · ring
          · -- just below the diagonal: j = i - 1
            obtain rfl : j = k := by omega
            have mk : col G c D t j j = D := by simp [col]
            have mk1 : col G c D t j (j + 1) = c * G (t (j + 1) - t j) := by simp [col]
            have mk2 : col G c D t j (j + 1 + 1) = c * G (t (j + 1 + 1) - t j) := by
              simp [col, show ¬ j + 1 + 1 < j by omega, show j + 1 + 1 ≠ j by omega]
            rw [mk, mk1, mk2]
            refine adj_lower hG hc s0 (by linarith) (by ring) hDc

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.lemmaK
