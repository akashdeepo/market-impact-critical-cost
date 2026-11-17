import Mathlib
import ProjAlphaLean.Theorem22

/-!
# Problem 01, Corollary 2.3: the conjecture of Schied and Zhang for convex kernels

Schied and Zhang (2013, Theorem 2.7 and Remark 2.12) conjectured that `θ* = G(0)/4` is the
exact transaction cost level at and above which the two basis vectors `v` and `w` of the
equilibrium of the two-player market impact game have no negative component on any time grid.
This is a statement about the two basis vectors. It gives one-directional trading for equal
inventories (strategy `X v`) and for inventories that sum to zero (strategy `X w`), and not for
other inventories; see Proposition 2.8 and Example 2.9 of the paper. For convex, nonincreasing
kernels that are continuous at `0`, this file proves:

* **at or above `θ*`**: on every time grid, the `w`-system (`c = 0`) has a nonnegative solution
  (with invertibility proved, Theorem 2.5), and the `v`-system (`c = 2`) has a nonnegative
  solution whenever its matrix is invertible (Theorem 2.1; invertibility is supplied in the
  paper by Lemma 3.1);
* **below `θ*`**: there is a time grid (two points `0 < h`) on which every solution of the
  `v`-system and every solution of the `w`-system has a negative component (Theorem 2.2).

This is the setting of Schied and Zhang: two players, no risk aversion (`γ = 0`).

LESSON 8. Using continuity. `ContinuousWithinAt G (Ici 0) 0` says `G(h) → G(0)` as `h ↓ 0`.
`Metric.continuousWithinAt_iff` unpacks it into the familiar ε-δ form, which hands us a
small `h > 0` with `G(h)` as close to `G(0)` as we ask.
-/

namespace ProjAlpha.Problem01

open Finset Set

/-- The constant-zero risk-aversion function: the setting `γ = 0` of Schied and Zhang. -/
lemma zero_phi_facts (a b : ℝ) :
    MonotoneOn (fun _ : ℝ => (0 : ℝ)) (Icc a b) ∧ ConvexOn ℝ (Icc a b) (fun _ : ℝ => (0 : ℝ)) ∧
    ∀ s ∈ Icc a b, 0 ≤ (fun _ : ℝ => (0 : ℝ)) s :=
  ⟨monotoneOn_const, convexOn_const 0 (convex_Icc a b), fun _ _ => le_rfl⟩

/-- **The Schied–Zhang conjecture for convex kernels (Corollary 2.3).** -/
theorem schied_zhang {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici 0) G) (hGa : AntitoneOn G (Ici 0))
    (hG0 : ∀ s, 0 ≤ s → 0 ≤ G s) (hGpos : 0 < G 0) (hcont : ContinuousWithinAt G (Ici 0) 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) :
    -- at or above the critical level: positivity on every grid
    (G 0 / 4 ≤ θ → ∀ N, 1 ≤ N → ∀ t : ℕ → ℝ, StrictMono t →
      (∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G (fun _ => 0) 0 0 θ t) x k = 1) →
        ∀ j, 0 ≤ x j) ∧
      ((∀ y : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G (fun _ => 0) 0 2 θ t) y k = 0) → y = 0) →
        ∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G (fun _ => 0) 0 2 θ t) x k = 1) →
          ∀ j, 0 ≤ x j)) ∧
    -- below the critical level: oscillation on some grid
    (θ < G 0 / 4 → ∃ t : ℕ → ℝ, StrictMono t ∧
      (∀ x : Fin 2 → ℝ, (∀ k ≤ 1, Aof 1 (colA G (fun _ => 0) 0 2 θ t) x k = 1) →
        ∃ j, x j < 0) ∧
      (∀ x : Fin 2 → ℝ, (∀ k ≤ 1, Aof 1 (colA G (fun _ => 0) 0 0 θ t) x k = 1) →
        ∃ j, x j < 0)) := by
  constructor
  · ------------------------------------------------------------ at or above θ*
    intro hθ N hN t ht
    obtain ⟨hφm, hφc, hφ0⟩ := zero_phi_facts (t 0) (t N)
    constructor
    · exact (theorem25 N t ht hGa hGpos hφm hφ0 le_rfl hθ).2
    · intro hinj x hx
      have hθ' : |(2 : ℝ) - 1| / 4 * G 0 ≤ θ := by norm_num; linarith
      exact theorem21 N hN t ht hG hGa hG0 hφm hφc hφ0 le_rfl (by norm_num) hθ' hinj x hx
  · ------------------------------------------------------------ below θ*
    intro hθ
    -- continuity at 0 gives a small step h with G(h) > G(0) - ε, ε = G(0)/4 - θ
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcont (G 0 / 4 - θ) (by linarith)
    set h := δ / 2 with hh
    have hhpos : 0 < h := by rw [hh]; linarith
    have hGh : G 0 - (G 0 / 4 - θ) < G h := by
      have := hball (mem_Ici.2 hhpos.le) (by rw [Real.dist_eq, sub_zero, abs_of_pos hhpos]; linarith)
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (G h - G 0)]
    let t : ℕ → ℝ := fun k => h * k
    have ht : StrictMono t := fun a b hab => by
      simp only [t]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) hhpos
    have ht10 : t 1 - t 0 = h := by simp [t]
    obtain ⟨hφm, -, -⟩ := zero_phi_facts (t 0) (t 1)
    refine ⟨t, ht, ?_, ?_⟩
    · -- v: Theorem 2.2 (a) with c = 2 on the grid {0, h}
      intro x hx
      refine theorem22a 1 le_rfl t ht hGa hGpos hφm le_rfl (by norm_num : (1 : ℝ) < 2) hθ0
        ?_ x hx
      rw [ht10]
      linarith
    · -- w: Theorem 2.2 (b) with N = 1 on the grid {0, h}
      intro x hx
      have hosc : (0 + 1) / 2 * G 0 + 2 * θ + 0 * ((fun _ : ℝ => (0 : ℝ)) (t (0 + 1))
          - (fun _ : ℝ => (0 : ℝ)) (t 0)) < G (t (0 + 1) - t 0) := by
        simp only [zero_add, zero_mul, add_zero]
        rw [ht10]
        linarith
      obtain ⟨-, hprod⟩ := theorem22b 0 t hGpos hθ0 hosc x hx
      rcases lt_or_ge (x 0) 0 with h0 | h0
      · exact ⟨0, h0⟩
      · refine ⟨1, ?_⟩
        by_contra h1
        push Not at h1
        have : 0 ≤ x (Fin.last 0).castSucc * x (Fin.last 1) := mul_nonneg h0 h1
        linarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.schied_zhang
