import Mathlib
import ProjAlphaLean.SchiedZhang

/-!
# Problem 01, Corollary 2.4: the conjectures of Luo and Schied

Luo and Schied (2019, conjectures (11) and (12)) conjectured that with `n` players and risk
aversion `γ ≥ 0`, the critical levels on equidistant grids of `[0, T]` are `(n - 1) G(0) / 4`
for `v` and `G(0) / 4` for `w`, whatever `γ`. The paper states this as
`sup_N θ_v(n, N, γ) = (n - 1) G(0)/4` and `sup_N θ_w(N, γ) = G(0)/4`. Here we prove the two
halves of each equality:

* at or above the level, no negative components on any grid (Theorems 2.1 and 2.6);
* below the level, negative components on every sufficiently fine equidistant grid
  (Theorem 2.2), which is what makes the supremum equal to the level.

The `n` players enter through `c = n`; we allow any real `c > 1`.
-/

namespace ProjAlpha.Problem01

open Finset Set

/-- The equidistant grid of `[0, T]` with `N` steps. -/
noncomputable def eqGrid (T : ℝ) (N : ℕ) : ℕ → ℝ := fun k => T / N * k

lemma eqGrid_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) : StrictMono (eqGrid T N) :=
  fun a b hab => by
    have : (0 : ℝ) < T / N := div_pos hT (by exact_mod_cast hN)
    simp only [eqGrid]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) this

lemma eqGrid_zero (T : ℝ) (N : ℕ) : eqGrid T N 0 = 0 := by simp [eqGrid]

lemma eqGrid_last {T : ℝ} {N : ℕ} (hN : 1 ≤ N) : eqGrid T N N = T := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [eqGrid]
  field_simp

lemma eqGrid_step (T : ℝ) (N k : ℕ) : eqGrid T N (k + 1) - eqGrid T N k = T / N := by
  simp only [eqGrid]
  push_cast
  ring

/-- Small steps: for every `δ > 0`, all sufficiently fine grids have step `T / N < δ`. -/
lemma eventually_step_lt {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N ≥ N0, T / N < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  refine ⟨n + 1, by omega, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_lt_iff₀ hNpos]
  have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have := (div_lt_iff₀ hδ).1 hn
  nlinarith

/-- **Luo–Schied, the `v` part.** -/
theorem luo_schied_v {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici 0) G) (hGa : AntitoneOn G (Ici 0))
    (hG0 : ∀ s, 0 ≤ s → 0 ≤ G s) (hGpos : 0 < G 0) (hcont : ContinuousWithinAt G (Ici 0) 0)
    {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφm : MonotoneOn φ (Icc 0 T)) (hφc : ConvexOn ℝ (Icc 0 T) φ)
    (hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s)
    {γ c θ : ℝ} (hγ : 0 ≤ γ) (hc : 1 < c) (hθ0 : 0 ≤ θ) :
    -- at or above (c - 1) G(0) / 4: positivity on every equidistant grid
    ((c - 1) / 4 * G 0 ≤ θ → ∀ N, 1 ≤ N →
      (∀ y : Fin (N + 1) → ℝ,
        (∀ k ≤ N, Aof N (colA G φ γ c θ (eqGrid T N)) y k = 0) → y = 0) →
      ∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ c θ (eqGrid T N)) x k = 1) →
        ∀ j, 0 ≤ x j) ∧
    -- below it: negative components on all fine equidistant grids
    (θ < (c - 1) / 4 * G 0 → ∃ N0, ∀ N ≥ N0,
      ∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ c θ (eqGrid T N)) x k = 1) →
        ∃ j, x j < 0) := by
  constructor
  · intro hθ N hN hinj x hx
    have ht := eqGrid_strictMono hT hN
    have hI : Icc (eqGrid T N 0) (eqGrid T N N) = Icc 0 T := by
      rw [eqGrid_zero, eqGrid_last hN]
    have hθ' : |c - 1| / 4 * G 0 ≤ θ := by rw [abs_of_pos (by linarith)]; exact hθ
    exact theorem21 N hN (eqGrid T N) ht hG hGa hG0 (hI ▸ hφm) (hI ▸ hφc) (hI ▸ hφ0) hγ
      (by linarith) hθ' hinj x hx
  · intro hθ
    -- need c G(T/N) > (c+1)/2 G(0) + 2θ; set ε so that G(h) > G(0) - ε suffices
    set ε := (c * G 0 - ((c + 1) / 2 * G 0 + 2 * θ)) / c with hε
    have hεpos : 0 < ε := by rw [hε]; apply div_pos _ (by linarith); nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcont ε hεpos
    obtain ⟨N0, hN0, hstep⟩ := eventually_step_lt hT hδ
    refine ⟨N0, fun N hN x hx => ?_⟩
    have hN1 : 1 ≤ N := le_trans hN0 hN
    have ht := eqGrid_strictMono hT hN1
    have hI : Icc (eqGrid T N 0) (eqGrid T N N) = Icc 0 T := by
      rw [eqGrid_zero, eqGrid_last hN1]
    have hh : 0 < T / N := div_pos hT (by exact_mod_cast hN1)
    have hGh : G 0 - ε < G (T / N) := by
      have := hball (mem_Ici.2 hh.le)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hstep N hN)
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (G (T / N) - G 0)]
    refine theorem22a N hN1 (eqGrid T N) ht hGa hGpos (hI ▸ hφm) hγ hc hθ0 ?_ x hx
    rw [show eqGrid T N 1 - eqGrid T N 0 = T / N from eqGrid_step T N 0]
    have hcε : c * ε = c * G 0 - ((c + 1) / 2 * G 0 + 2 * θ) := by
      rw [hε]; field_simp
    nlinarith

/-- **Luo–Schied, the `w` part.** -/
theorem luo_schied_w {G : ℝ → ℝ} (hGa : AntitoneOn G (Ici 0)) (hGpos : 0 < G 0)
    (hcont : ContinuousWithinAt G (Ici 0) 0)
    {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφm : MonotoneOn φ (Icc 0 T)) (hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s)
    (hφcont : ContinuousWithinAt φ (Iic T) T)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ0 : 0 ≤ θ) :
    -- at or above G(0)/4: invertible, and positivity on every equidistant grid
    (G 0 / 4 ≤ θ → ∀ N, 1 ≤ N →
      ∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ 0 θ (eqGrid T N)) x k = 1) →
        ∀ j, 0 ≤ x j) ∧
    -- below it: negative components on all fine equidistant grids
    (θ < G 0 / 4 → ∃ N0, ∀ M, N0 ≤ M + 1 →
      ∀ x : Fin (M + 2) → ℝ,
        (∀ k ≤ M + 1, Aof (M + 1) (colA G φ γ 0 θ (eqGrid T (M + 1))) x k = 1) →
        ∃ j, x j < 0) := by
  constructor
  · intro hθ N hN x hx
    have ht := eqGrid_strictMono hT hN
    have hI : Icc (eqGrid T N 0) (eqGrid T N N) = Icc 0 T := by
      rw [eqGrid_zero, eqGrid_last hN]
    exact (theorem25 N (eqGrid T N) ht hGa hGpos (hI ▸ hφm) (hI ▸ hφ0) hγ hθ).2 x hx
  · intro hθ
    -- margin: G(0)/2 + 2θ < G(0) - ε0 with ε0 = G(0)/2 - 2θ > 0; split it in two halves
    set ε0 := G 0 / 2 - 2 * θ with hε0
    have hε0pos : 0 < ε0 := by rw [hε0]; linarith
    obtain ⟨δ1, hδ1, hballG⟩ := Metric.continuousWithinAt_iff.1 hcont (ε0 / 2) (by linarith)
    obtain ⟨δ2, hδ2, hballφ⟩ :=
      Metric.continuousWithinAt_iff.1 hφcont (ε0 / (2 * (γ + 1))) (by positivity)
    obtain ⟨N0, hN0, hstep⟩ := eventually_step_lt hT (lt_min hδ1 hδ2)
    refine ⟨N0, fun M hM x hx => ?_⟩
    have hN1 : 1 ≤ M + 1 := by omega
    have hh : 0 < T / ((M + 1 : ℕ) : ℝ) := div_pos hT (by exact_mod_cast hN1)
    have hs := hstep (M + 1) hM
    have hGh : G 0 - ε0 / 2 < G (T / ((M + 1 : ℕ) : ℝ)) := by
      have := hballG (mem_Ici.2 hh.le)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact lt_of_lt_of_le hs (min_le_left _ _))
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (G (T / ((M + 1 : ℕ) : ℝ)) - G 0)]
    -- the last two grid points are T - T/(M+1) and T
    have hlast : eqGrid T (M + 1) (M + 1) = T := eqGrid_last hN1
    have hprev : eqGrid T (M + 1) M = T - T / ((M + 1 : ℕ) : ℝ) := by
      have := eqGrid_step T (M + 1) M
      rw [hlast] at this
      linarith
    have hφT : γ * (φ T - φ (T - T / ((M + 1 : ℕ) : ℝ))) < ε0 / 2 := by
      have hd := hballφ (show T - T / ((M + 1 : ℕ) : ℝ) ∈ Iic T from by
          simp only [Set.mem_Iic]; linarith)
        (by rw [Real.dist_eq, show T - T / ((M + 1 : ℕ) : ℝ) - T = -(T / ((M + 1 : ℕ) : ℝ)) by ring,
              abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hs (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have hab : φ T - φ (T - T / ((M + 1 : ℕ) : ℝ)) < ε0 / (2 * (γ + 1)) := by
        have := neg_abs_le (φ (T - T / ((M + 1 : ℕ) : ℝ)) - φ T)
        linarith
      have hmul : γ * (φ T - φ (T - T / ((M + 1 : ℕ) : ℝ))) ≤ γ * (ε0 / (2 * (γ + 1))) :=
        mul_le_mul_of_nonneg_left hab.le hγ
      have : γ * (ε0 / (2 * (γ + 1))) < ε0 / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hosc : (0 + 1) / 2 * G 0 + 2 * θ
        + γ * (φ (eqGrid T (M + 1) (M + 1)) - φ (eqGrid T (M + 1) M))
        < G (eqGrid T (M + 1) (M + 1) - eqGrid T (M + 1) M) := by
      rw [eqGrid_step T (M + 1) M, hlast, hprev]
      rw [hε0] at hGh hφT
      linarith
    obtain ⟨-, hprod⟩ := theorem22b M (eqGrid T (M + 1)) hGpos hθ0 hosc x hx
    rcases lt_or_ge (x (Fin.last M).castSucc) 0 with h0 | h0
    · exact ⟨_, h0⟩
    · refine ⟨Fin.last (M + 1), ?_⟩
      by_contra h1
      push Not at h1
      have := mul_nonneg h0 h1
      linarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.luo_schied_v
#print axioms ProjAlpha.Problem01.luo_schied_w
