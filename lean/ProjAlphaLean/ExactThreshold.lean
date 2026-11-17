import Mathlib
import ProjAlphaLean.Theorem22

/-!
# Problem 01, Proposition 2.7: the exact finite-grid threshold for `w`

Suppose that the last step of the grid is the binding one, that is,

    G(h_i) - γ Δ_i ≤ G(h_N) - γ Δ_N      for every step `i`,

where `h_i` is the length of step `i` and `Δ_i` the increment of `φ` over it. This holds on
every equidistant grid when `φ` is affine. Then, with `d = G(0)/2 + 2θ`:

* if `d + γ Δ_N ≥ G(h_N)`, the matrix `A_0` is invertible and the solution of `A_0 x = 1` is
  nonnegative (`theorem25_sharp`);
* if `d + γ Δ_N < G(h_N)`, every solution of `A_0 x = 1` has last two components of strictly
  opposite signs (`theorem22b`).

So the critical transaction cost for `w` on such a grid is exactly
`θ = max(0, G(h_N)/2 - G(0)/4 - γ Δ_N / 2)`. The grid has `M + 2` points, `t 0 < ... < t (M+1)`.

LESSON 9. A theorem that only combines earlier theorems. Nothing new is proved here: the two
halves are `theorem25_sharp` and `theorem22b`, and the work is to show that their hypotheses
follow from ours. This is the cheapest kind of formalisation, and it is how a library grows.
-/

namespace ProjAlpha.Problem01

open Finset Set

theorem exact_threshold_w (M : ℕ) (t : ℕ → ℝ) (ht : StrictMono t)
    {G : ℝ → ℝ} (hGa : AntitoneOn G (Ici 0)) (hGpos : 0 < G 0)
    {φ : ℝ → ℝ} (hφm : MonotoneOn φ (Icc (t 0) (t (M + 1))))
    (hφ0 : ∀ s ∈ Icc (t 0) (t (M + 1)), 0 ≤ φ s)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ0 : 0 ≤ θ)
    (hlast : ∀ i < M + 1, G (t (i + 1) - t i) - γ * (φ (t (i + 1)) - φ (t i))
      ≤ G (t (M + 1) - t M) - γ * (φ (t (M + 1)) - φ (t M))) :
    -- at or above the threshold: invertible, and the solution is nonnegative
    (G (t (M + 1) - t M) ≤ (0 + 1) / 2 * G 0 + 2 * θ + γ * (φ (t (M + 1)) - φ (t M)) →
      (∀ y : Fin (M + 2) → ℝ,
        (∀ k ≤ M + 1, Aof (M + 1) (colA G φ γ 0 θ t) y k = 0) → y = 0) ∧
      (∀ x : Fin (M + 2) → ℝ,
        (∀ k ≤ M + 1, Aof (M + 1) (colA G φ γ 0 θ t) x k = 1) → ∀ j, 0 ≤ x j)) ∧
    -- below the threshold: the last two components have opposite signs
    ((0 + 1) / 2 * G 0 + 2 * θ + γ * (φ (t (M + 1)) - φ (t M)) < G (t (M + 1) - t M) →
      ∀ x : Fin (M + 2) → ℝ, (∀ k ≤ M + 1, Aof (M + 1) (colA G φ γ 0 θ t) x k = 1) →
        x (Fin.last M).castSucc * x (Fin.last (M + 1)) < 0) := by
  constructor
  · intro h
    refine theorem25_sharp (M + 1) t ht hGa hGpos hφm hφ0 hγ hθ0 ?_
    intro i hi
    have := hlast i hi
    linarith
  · intro h x hx
    exact (theorem22b M t hGpos hθ0 h x hx).2

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.exact_threshold_w
