import Mathlib
import ProjAlphaLean.MainTheorem

/-!
# Problem 01, Theorem 2.5: monotone kernels, the `w`-system

Paper: "Let `G` be nonincreasing with `G(0) > 0`, let `φ` be nonnegative and nondecreasing, and
let `γ ≥ 0`. If `θ ≥ G(0)/4`, then `Γ^{γ,θ} - Γ̃` is invertible and all components of
`(Γ^{γ,θ} - Γ̃)⁻¹ 1` are nonnegative, for every time grid."

`Γ^{γ,θ} - Γ̃` is the matrix `A_0` (the case `c = 0`), which is `colA G φ γ 0 θ t` here.
Unlike Theorem 2.1, nothing is assumed about invertibility: it is proved. No convexity and no
positive definiteness are used. (Nor is `G ≥ 0`, which the paper assumes.)

The proof is the paper's. Subtracting row `i + 1` of `A x` from row `i` gives an equation
`∑_j c i j x j = 0` with `c i j = 0` for `j < i`, `c i i = D > 0` and `c i j ≤ 0` for `j > i`
(this is where monotonicity of `G` and `φ` and `θ ≥ G(0)/4` enter). Going backwards from the
last component, the sign of `x N` therefore propagates to every component (`downward`), and
the last row of `A x` then pins down the sign of `x N`.

LESSON 6. Downward induction, and reusing a lemma for the opposite sign.

* Lean's `induction` counts upwards. To go from the last index down, we induct on `m` and
  prove "every `x j` with `N - j ≤ m` is `≥ 0`".
* To get "all `x j ≤ 0`" we do not write a second proof: we apply the same lemma to `-x`.
-/

namespace ProjAlpha.Problem01

open Finset Set

/-- **Backward sign propagation.** If, for every row `i < N`, `∑_j c i j x j = 0`, where `c` is
zero to the left of the diagonal, positive on it and nonpositive to the right of it, then
`x N ≥ 0` forces every `x j ≥ 0`. -/
lemma downward {N : ℕ} (x : Fin (N + 1) → ℝ) (c : ℕ → Fin (N + 1) → ℝ)
    (hlow : ∀ i (j : Fin (N + 1)), (j : ℕ) < i → c i j = 0) (hdiag : ∀ j : Fin (N + 1), 0 < c j j)
    (hup : ∀ i (j : Fin (N + 1)), i < (j : ℕ) → c i j ≤ 0)
    (heq : ∀ i < N, ∑ j, c i j * x j = 0) (hN : 0 ≤ x (Fin.last N)) :
    ∀ j, 0 ≤ x j := by
  have key : ∀ m, ∀ j : Fin (N + 1), N - (j : ℕ) ≤ m → 0 ≤ x j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have : j = Fin.last N := Fin.ext (by have := j.2; simp; omega)
      rw [this]
      exact hN
    | succ m ih =>
      intro j hj
      by_cases hjm : N - (j : ℕ) ≤ m
      · exact ih j hjm
      · have hjN : (j : ℕ) < N := by omega
        have h := heq j hjN
        rw [← add_sum_erase _ _ (mem_univ j)] at h
        have hrest : ∑ k ∈ univ.erase j, c j k * x k ≤ 0 := by
          apply sum_nonpos
          intro k hk
          have hkj : (k : ℕ) ≠ j := fun e => ne_of_mem_erase hk (Fin.ext e)
          rcases Nat.lt_or_gt_of_ne hkj with h1 | h1
          · rw [hlow _ _ h1, zero_mul]
          · have := k.2
            exact mul_nonpos_iff.2 (Or.inr ⟨hup _ _ h1, ih k (by omega)⟩)
        rcases lt_or_ge (x j) 0 with hneg | hok
        · have := mul_neg_of_pos_of_neg (hdiag j) hneg
          linarith
        · exact hok
  intro j
  exact key (N - j) j le_rfl

/-- `A (-x) = -(A x)`. -/
lemma Aof_neg (N : ℕ) (colF : ℕ → ℕ → ℝ) (x : Fin (N + 1) → ℝ) (k : ℕ) :
    Aof N colF (fun j => -x j) k = -Aof N colF x k := by
  simp only [Aof, mul_neg, sum_neg_distrib]

/-- **The monotone-kernel theorem, sharp form.** For `c = 0`, with `G` nonincreasing and
`G(0) > 0`, `φ` nonnegative and nondecreasing, `γ, θ ≥ 0`, and `d = G(0)/2 + 2θ`: if

    G(t_{i+1} - t_i) ≤ d + γ (φ(t_{i+1}) - φ(t_i))     for every step `i < N`,

then the matrix `A_0` is invertible and the solution of `A_0 x = 1` has no negative component.
Neither convexity nor positive definiteness is used. -/
theorem theorem25_sharp (N : ℕ) (t : ℕ → ℝ) (ht : StrictMono t)
    {G : ℝ → ℝ} (hGa : AntitoneOn G (Ici 0)) (hGpos : 0 < G 0)
    {φ : ℝ → ℝ} (hφm : MonotoneOn φ (Icc (t 0) (t N))) (hφ0 : ∀ s ∈ Icc (t 0) (t N), 0 ≤ φ s)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ0 : 0 ≤ θ)
    (hstep : ∀ i < N, G (t (i + 1) - t i)
      ≤ (0 + 1) / 2 * G 0 + 2 * θ + γ * (φ (t (i + 1)) - φ (t i))) :
    (∀ y : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) y k = 0) → y = 0) ∧
    (∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) x k = 1) → ∀ j, 0 ≤ x j) := by
  set D := (0 + 1) / 2 * G 0 + 2 * θ with hDdef
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have mem : ∀ k ≤ N, t k ∈ Icc (t 0) (t N) := fun k hk =>
    ⟨ht.monotone (Nat.zero_le k), ht.monotone hk⟩
  -- the row-difference coefficients
  let c : ℕ → Fin (N + 1) → ℝ := fun i j => colA G φ γ 0 θ t j i - colA G φ γ 0 θ t j (i + 1)
  have hlow : ∀ i (j : Fin (N + 1)), (j : ℕ) < i → c i j = 0 := by
    intro i j h
    simp only [c, colA, col, phicol, show ¬ i < (j : ℕ) by omega, show i ≠ (j : ℕ) by omega,
      show ¬ i + 1 < (j : ℕ) by omega, show i + 1 ≠ (j : ℕ) by omega, ↓reduceIte,
      show min (j : ℕ) i = j by omega, show min (j : ℕ) (i + 1) = j by omega]
    ring
  have hdiag : ∀ j : Fin (N + 1), 0 < c j j := by
    intro j
    simp only [c, colA, col, phicol, lt_irrefl, ↓reduceIte, show ¬ (j : ℕ) + 1 < j by omega,
      show (j : ℕ) + 1 ≠ j by omega, min_self, show min (j : ℕ) (j + 1) = j by omega]
    rw [← hDdef]
    linarith
  have hup : ∀ i (j : Fin (N + 1)), i < (j : ℕ) → c i j ≤ 0 := by
    intro i j h
    have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.2
    have hφi : φ (t i) ≤ φ (t (i + 1)) :=
      hφm (mem i (by omega)) (mem (i + 1) (by omega)) (ht.monotone (Nat.le_succ i))
    have hγφ := mul_le_mul_of_nonneg_left hφi hγ
    have hpos := sub_pos.2 (ht (Nat.lt_succ_self i))
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · -- column j > i + 1: both entries lie above the diagonal
      simp only [c, colA, col, phicol, h, h', ↓reduceIte, show min (j : ℕ) i = i by omega,
        show min (j : ℕ) (i + 1) = i + 1 by omega]
      have := hGa (mem_Ici.2 (sub_nonneg.2 (ht.monotone (show i + 1 ≤ j by omega))))
        (mem_Ici.2 (sub_nonneg.2 (ht.monotone (show i ≤ j by omega))))
        (by linarith)
      linarith
    · -- column j = i + 1: the second entry is the diagonal one
      have hj1 : (j : ℕ) = i + 1 := by omega
      simp only [c, colA, col, phicol, hj1, show i < i + 1 by omega, lt_irrefl, ↓reduceIte,
        show min (i + 1) i = i by omega, min_self]
      rw [← hDdef]
      have := hstep i (by omega)
      linarith
  -- if A x is constant, the row differences vanish
  have heq : ∀ x : Fin (N + 1) → ℝ, ∀ lam : ℝ,
      (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) x k = lam) → ∀ i < N, ∑ j, c i j * x j = 0 := by
    intro x lam hx i hi
    have e : ∑ j, c i j * x j
        = Aof N (colA G φ γ 0 θ t) x i - Aof N (colA G φ γ 0 θ t) x (i + 1) := by
      simp only [c, Aof, sub_mul, sum_sub_distrib]
    rw [e, hx i hi.le, hx (i + 1) hi]
    ring
  -- the last row: if x ≥ 0 then (A x)_N ≥ D x_N
  have lastrow : ∀ x : Fin (N + 1) → ℝ, (∀ j, 0 ≤ x j) →
      D * x (Fin.last N) ≤ Aof N (colA G φ γ 0 θ t) x N := by
    intro x hx
    simp only [Aof]
    rw [Fin.sum_univ_castSucc]
    have hrest : 0 ≤ ∑ j : Fin N, colA G φ γ 0 θ t (j.castSucc) N * x j.castSucc := by
      apply sum_nonneg
      intro j _
      have hj : (j : ℕ) < N := j.2
      apply mul_nonneg _ (hx _)
      simp only [colA, col, phicol, Fin.coe_castSucc, show ¬ N < (j : ℕ) by omega,
        show N ≠ (j : ℕ) by omega, ↓reduceIte, show min (j : ℕ) N = j by omega, zero_mul,
        zero_add]
      exact mul_nonneg hγ (hφ0 _ (mem j hj.le))
    have hl : colA G φ γ 0 θ t (Fin.last N : ℕ) N = D + γ * φ (t N) := by
      simp only [colA, col, phicol, Fin.val_last, lt_irrefl, ↓reduceIte, min_self, hDdef]
    rw [hl]
    have := mul_nonneg (mul_nonneg hγ (hφ0 _ (mem N le_rfl))) (hx (Fin.last N))
    nlinarith
  -- sign propagation in both directions
  have pos_of : ∀ x : Fin (N + 1) → ℝ, ∀ lam : ℝ,
      (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) x k = lam) → 0 ≤ x (Fin.last N) → ∀ j, 0 ≤ x j :=
    fun x lam hx hN => downward x c hlow hdiag hup (heq x lam hx) hN
  have neg_of : ∀ x : Fin (N + 1) → ℝ, ∀ lam : ℝ,
      (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) x k = lam) → x (Fin.last N) ≤ 0 → ∀ j, x j ≤ 0 := by
    intro x lam hx hN j
    have hx' : ∀ k ≤ N, Aof N (colA G φ γ 0 θ t) (fun j => -x j) k = -lam := by
      intro k hk
      rw [Aof_neg, hx k hk]
    have := pos_of (fun j => -x j) (-lam) hx' (by simp; linarith) j
    simp at this
    linarith
  -- the last row when x ≤ 0
  have lastrow' : ∀ x : Fin (N + 1) → ℝ, (∀ j, x j ≤ 0) →
      Aof N (colA G φ γ 0 θ t) x N ≤ D * x (Fin.last N) := by
    intro x hx
    have := lastrow (fun j => -x j) (fun j => by simp; linarith [hx j])
    rw [Aof_neg] at this
    linarith
  constructor
  · ------------------------------------------------------------ invertibility
    intro y hy
    have hyN : y (Fin.last N) = 0 := by
      rcases lt_trichotomy (y (Fin.last N)) 0 with h | h | h
      · have := lastrow' y (neg_of y 0 hy h.le)
        rw [hy N le_rfl] at this
        nlinarith
      · exact h
      · have := lastrow y (pos_of y 0 hy h.le)
        rw [hy N le_rfl] at this
        nlinarith
    funext j
    have h1 := pos_of y 0 hy hyN.ge j
    have h2 := neg_of y 0 hy hyN.le j
    simp only [Pi.zero_apply]
    linarith
  · ------------------------------------------------------------ positivity
    intro x hx
    apply pos_of x 1 hx
    rcases lt_or_ge (x (Fin.last N)) 0 with hneg | hok
    · have := lastrow' x (neg_of x 1 hx hneg.le)
      rw [hx N le_rfl] at this
      nlinarith
    · exact hok

/-- **Theorem 2.5 as first stated.** `θ ≥ G(0)/4` implies the step condition of
`theorem25_sharp` on every grid. -/
theorem theorem25 (N : ℕ) (t : ℕ → ℝ) (ht : StrictMono t)
    {G : ℝ → ℝ} (hGa : AntitoneOn G (Ici 0)) (hGpos : 0 < G 0)
    {φ : ℝ → ℝ} (hφm : MonotoneOn φ (Icc (t 0) (t N))) (hφ0 : ∀ s ∈ Icc (t 0) (t N), 0 ≤ φ s)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : G 0 / 4 ≤ θ) :
    (∀ y : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) y k = 0) → y = 0) ∧
    (∀ x : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ 0 θ t) x k = 1) → ∀ j, 0 ≤ x j) := by
  refine theorem25_sharp N t ht hGa hGpos hφm hφ0 hγ (by linarith) ?_
  intro i hi
  have mem : ∀ k ≤ N, t k ∈ Icc (t 0) (t N) := fun k hk =>
    ⟨ht.monotone (Nat.zero_le k), ht.monotone hk⟩
  have hpos := sub_pos.2 (ht (Nat.lt_succ_self i))
  have h1 := hGa (mem_Ici.2 le_rfl) (mem_Ici.2 hpos.le) hpos.le
  have h2 : φ (t i) ≤ φ (t (i + 1)) :=
    hφm (mem i (by omega)) (mem (i + 1) (by omega)) (ht.monotone (Nat.le_succ i))
  have h3 := mul_nonneg hγ (sub_nonneg.2 h2)
  linarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.theorem25_sharp
#print axioms ProjAlpha.Problem01.theorem25
