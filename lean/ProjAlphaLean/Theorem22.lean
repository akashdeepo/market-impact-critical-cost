import Mathlib
import ProjAlphaLean.Theorem25

/-!
# Problem 01, Theorem 2.2: oscillations below the critical level

Paper: "(a) Let `n ≥ 2` and `G` nonincreasing. If `(n+1)/2 G(0) + 2θ < n G(t_1 - t_0)`, then `v`
has a strictly negative component. (b) If `G(0)/2 + 2θ + γ(φ(t_N) - φ(t_{N-1})) < G(t_N - t_{N-1})`,
then `w_N` and `w_{N-1}` are nonzero and have opposite signs."

The formal statements are about *any* solution `x` of `A_c x = 1`, so they need neither
invertibility nor positive definiteness (the paper uses these only to define `v` and `w`).
Since `v` and `w` are `x` divided by the positive number `∑ x`, signs carry over. Part (a) is
stated for real `c > 1`, which includes every `n ≥ 2`. Part (b) needs no monotonicity at all.

LESSON 7. "Each term of a zero sum of nonnegative terms is zero."
`Finset.sum_eq_zero_iff_of_nonneg` turns `∑ a_j x_j = 0` with all `a_j x_j ≥ 0` into
`a_j x_j = 0` for every `j`; then a positive `a_j` forces `x_j = 0`. Part (a) applies this
repeatedly, from the first component upwards, to show that a nonnegative solution would vanish.
-/

namespace ProjAlpha.Problem01

open Finset Set

/-- **Theorem 2.2 (a).** Below the threshold for `v`, every solution of `A_c x = 1` has a
negative component. -/
theorem theorem22a (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht : StrictMono t)
    {G : ℝ → ℝ} (hGa : AntitoneOn G (Ici 0)) (hGpos : 0 < G 0)
    {φ : ℝ → ℝ} (hφm : MonotoneOn φ (Icc (t 0) (t N)))
    {γ c θ : ℝ} (hγ : 0 ≤ γ) (hc : 1 < c) (hθ : 0 ≤ θ)
    (hosc : (c + 1) / 2 * G 0 + 2 * θ < c * G (t 1 - t 0))
    (x : Fin (N + 1) → ℝ) (hx : ∀ k ≤ N, Aof N (colA G φ γ c θ t) x k = 1) :
    ∃ j, x j < 0 := by
  set D := (c + 1) / 2 * G 0 + 2 * θ with hDdef
  have hD : G 0 < D := by rw [hDdef]; nlinarith
  have mem : ∀ k ≤ N, t k ∈ Icc (t 0) (t N) := fun k hk =>
    ⟨ht.monotone (Nat.zero_le k), ht.monotone hk⟩
  by_contra hneg
  have hx0 : ∀ j, 0 ≤ x j := fun j => not_lt.1 (fun h => hneg ⟨j, h⟩)
  -- row r minus row 0
  have hdiff : ∀ r ≤ N,
      ∑ j : Fin (N + 1), (colA G φ γ c θ t j r - colA G φ γ c θ t j 0) * x j = 0 := by
    intro r hr
    have e : ∑ j : Fin (N + 1), (colA G φ γ c θ t j r - colA G φ γ c θ t j 0) * x j
        = Aof N (colA G φ γ c θ t) x r - Aof N (colA G φ γ c θ t) x 0 := by
      simp only [Aof, sub_mul, sum_sub_distrib]
    rw [e, hx r hr, hx 0 (Nat.zero_le _)]
    ring
  -- the coefficients of row r minus row 0, on and to the right of the diagonal
  have hcoef : ∀ r, 1 ≤ r → r ≤ N → ∀ j : Fin (N + 1), r ≤ (j : ℕ) →
      0 ≤ colA G φ γ c θ t j r - colA G φ γ c θ t j 0 ∧
      ((j : ℕ) = r → 0 < colA G φ γ c θ t j r - colA G φ γ c θ t j 0) := by
    intro r hr1 hrN j hrj
    have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.2
    have hφ : φ (t 0) ≤ φ (t r) :=
      hφm (mem 0 (Nat.zero_le N)) (mem r hrN) (ht.monotone (Nat.zero_le r))
    have hγφ := mul_le_mul_of_nonneg_left hφ hγ
    have hG0j : G (t j - t 0) ≤ G 0 :=
      hGa (mem_Ici.2 le_rfl) (mem_Ici.2 (sub_nonneg.2 (ht.monotone (Nat.zero_le j))))
        (sub_nonneg.2 (ht.monotone (Nat.zero_le j)))
    have h0 : colA G φ γ c θ t j 0 = G (t j - t 0) + γ * φ (t 0) := by
      simp only [colA, col, phicol, show (0 : ℕ) < j by omega, ↓reduceIte,
        show min (j : ℕ) 0 = 0 by omega]
    rcases eq_or_lt_of_le hrj with e | e
    · have hr : colA G φ γ c θ t j r = D + γ * φ (t j) := by
        simp only [colA, col, phicol, ← e, lt_irrefl, ↓reduceIte, min_self, hDdef]
      rw [hr, h0]
      have hφ' : φ (t 0) ≤ φ (t j) :=
        hφm (mem 0 (Nat.zero_le N)) (mem j hjN) (ht.monotone (Nat.zero_le j))
      have := mul_le_mul_of_nonneg_left hφ' hγ
      constructor
      · linarith
      · intro _; linarith
    · have hr : colA G φ γ c θ t j r = G (t j - t r) + γ * φ (t r) := by
        simp only [colA, col, phicol, e, ↓reduceIte, show min (j : ℕ) r = r by omega]
      rw [hr, h0]
      have := hGa (mem_Ici.2 (sub_nonneg.2 (ht.monotone e.le)))
        (mem_Ici.2 (sub_nonneg.2 (ht.monotone (Nat.zero_le j))))
        (by linarith [ht.monotone (Nat.zero_le r)])
      constructor
      · linarith
      · intro h; omega
  -- every component vanishes, from the first one upwards
  have hall : ∀ m : ℕ, ∀ j : Fin (N + 1), (j : ℕ) ≤ m → x j = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : (j : ℕ) = 0 := by omega
      -- row 1 minus row 0
      have hterms : ∀ k ∈ (univ : Finset (Fin (N + 1))),
          0 ≤ (colA G φ γ c θ t k 1 - colA G φ γ c θ t k 0) * x k := by
        intro k _
        apply mul_nonneg _ (hx0 k)
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
        · have : colA G φ γ c θ t k 1 - colA G φ γ c θ t k 0 = c * G (t 1 - t 0) - D := by
            simp only [colA, col, phicol, hk, ↓reduceIte, show ¬ (1 : ℕ) < 0 by omega,
              show (1 : ℕ) ≠ 0 by omega, lt_irrefl, min_self, hDdef,
              show min (0 : ℕ) 1 = 0 by omega]
            ring
          rw [this]
          linarith
        · exact (hcoef 1 le_rfl hN k hk).1
      have hz := (sum_eq_zero_iff_of_nonneg hterms).1 (hdiff 1 hN) j (mem_univ j)
      have hpos : 0 < colA G φ γ c θ t j 1 - colA G φ γ c θ t j 0 := by
        have : colA G φ γ c θ t j 1 - colA G φ γ c θ t j 0 = c * G (t 1 - t 0) - D := by
          simp only [colA, col, phicol, hj0, ↓reduceIte, show ¬ (1 : ℕ) < 0 by omega,
            show (1 : ℕ) ≠ 0 by omega, lt_irrefl, min_self, hDdef,
            show min (0 : ℕ) 1 = 0 by omega]
          ring
        rw [this]
        linarith
      exact (mul_eq_zero.1 hz).resolve_left hpos.ne'
    | succ m ih =>
      intro j hj
      rcases Nat.lt_or_ge (j : ℕ) (m + 1) with hjm | hjm
      · exact ih j (by omega)
      · have hjr : (j : ℕ) = m + 1 := by omega
        have hjN : m + 1 ≤ N := by have := j.2; omega
        have hterms : ∀ k ∈ (univ : Finset (Fin (N + 1))),
            0 ≤ (colA G φ γ c θ t k (m + 1) - colA G φ γ c θ t k 0) * x k := by
          intro k _
          rcases Nat.lt_or_ge (k : ℕ) (m + 1) with hk | hk
          · rw [ih k (by omega), mul_zero]
          · exact mul_nonneg (hcoef (m + 1) (by omega) hjN k hk).1 (hx0 k)
        have hz := (sum_eq_zero_iff_of_nonneg hterms).1 (hdiff (m + 1) hjN) j (mem_univ j)
        have hpos := (hcoef (m + 1) (by omega) hjN j hjm).2 hjr
        exact (mul_eq_zero.1 hz).resolve_left hpos.ne'
  -- but then A x = 0, not 1
  have h1 := hx 0 (Nat.zero_le N)
  simp only [Aof, hall N _ (Nat.lt_succ_iff.1 (Fin.is_lt _)), mul_zero, sum_const_zero] at h1
  norm_num at h1

/-- Backward propagation of zeros: a vanishing last component forces `x = 0`. -/
lemma downward_zero {N : ℕ} (x : Fin (N + 1) → ℝ) (c : ℕ → Fin (N + 1) → ℝ)
    (hlow : ∀ i (j : Fin (N + 1)), (j : ℕ) < i → c i j = 0)
    (hdiag : ∀ j : Fin (N + 1), c j j ≠ 0)
    (heq : ∀ i < N, ∑ j, c i j * x j = 0) (hN : x (Fin.last N) = 0) :
    ∀ j, x j = 0 := by
  have key : ∀ m, ∀ j : Fin (N + 1), N - (j : ℕ) ≤ m → x j = 0 := by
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
        have hrest : ∑ k ∈ univ.erase j, c j k * x k = 0 := by
          apply sum_eq_zero
          intro k hk
          have hkj : (k : ℕ) ≠ j := fun e => ne_of_mem_erase hk (Fin.ext e)
          rcases Nat.lt_or_gt_of_ne hkj with h1 | h1
          · rw [hlow _ _ h1, zero_mul]
          · have := k.2
            rw [ih k (by omega), mul_zero]
        rw [hrest, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (hdiag j)
  intro j
  exact key (N - j) j le_rfl

/-- **Theorem 2.2 (b).** Below the threshold for `w` (here `N = M + 1`), every solution of
`A_0 x = 1` has `x_N ≠ 0`, and `x_{N-1}` and `x_N` have strictly opposite signs. -/
theorem theorem22b (M : ℕ) (t : ℕ → ℝ) {G : ℝ → ℝ} (hGpos : 0 < G 0)
    {φ : ℝ → ℝ} {γ θ : ℝ} (hθ : 0 ≤ θ)
    (hosc : (0 + 1) / 2 * G 0 + 2 * θ + γ * (φ (t (M + 1)) - φ (t M)) < G (t (M + 1) - t M))
    (x : Fin (M + 2) → ℝ) (hx : ∀ k ≤ M + 1, Aof (M + 1) (colA G φ γ 0 θ t) x k = 1) :
    x (Fin.last (M + 1)) ≠ 0 ∧ x (Fin.last M).castSucc * x (Fin.last (M + 1)) < 0 := by
  set D := (0 + 1) / 2 * G 0 + 2 * θ with hDdef
  have hDpos : 0 < D := by rw [hDdef]; linarith
  let c : ℕ → Fin (M + 2) → ℝ := fun i j => colA G φ γ 0 θ t j i - colA G φ γ 0 θ t j (i + 1)
  have hlow : ∀ i (j : Fin (M + 2)), (j : ℕ) < i → c i j = 0 := by
    intro i j h
    simp only [c, colA, col, phicol, show ¬ i < (j : ℕ) by omega, show i ≠ (j : ℕ) by omega,
      show ¬ i + 1 < (j : ℕ) by omega, show i + 1 ≠ (j : ℕ) by omega, ↓reduceIte,
      show min (j : ℕ) i = j by omega, show min (j : ℕ) (i + 1) = j by omega]
    ring
  have hdiag : ∀ j : Fin (M + 2), c j j = D := by
    intro j
    simp only [c, colA, col, phicol, lt_irrefl, ↓reduceIte, show ¬ (j : ℕ) + 1 < j by omega,
      show (j : ℕ) + 1 ≠ j by omega, min_self, show min (j : ℕ) (j + 1) = j by omega, hDdef]
    ring
  have heq : ∀ i < M + 1, ∑ j, c i j * x j = 0 := by
    intro i hi
    have e : ∑ j, c i j * x j
        = Aof (M + 1) (colA G φ γ 0 θ t) x i - Aof (M + 1) (colA G φ γ 0 θ t) x (i + 1) := by
      simp only [c, Aof, sub_mul, sum_sub_distrib]
    rw [e, hx i hi.le, hx (i + 1) hi]
    ring
  -- the equation of row M minus row M + 1
  have hrow : D * x (Fin.last M).castSucc
      + (G (t (M + 1) - t M) - D - γ * (φ (t (M + 1)) - φ (t M))) * x (Fin.last (M + 1))
      = 0 := by
    have h := heq M (Nat.lt_succ_self M)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    have hfirst : ∑ k : Fin M, c M k.castSucc.castSucc * x k.castSucc.castSucc = 0 :=
      sum_eq_zero fun k _ => by rw [hlow M _ (by simp), zero_mul]
    have hcM : c M (Fin.last M).castSucc = D := by
      have := hdiag (Fin.last M).castSucc
      simpa using this
    have hcN : c M (Fin.last (M + 1)) = G (t (M + 1) - t M) - D - γ * (φ (t (M + 1)) - φ (t M)) := by
      simp only [c, colA, col, phicol, Fin.val_last, show M < M + 1 by omega, lt_irrefl,
        ↓reduceIte, show min (M + 1) M = M by omega, min_self, hDdef]
      ring
    rw [hfirst, zero_add, hcM, hcN] at h
    exact h
  have hκ : 0 < G (t (M + 1) - t M) - D - γ * (φ (t (M + 1)) - φ (t M)) := by
    rw [hDdef]; linarith
  have hlast : x (Fin.last (M + 1)) ≠ 0 := by
    intro h0
    have hz := downward_zero x c hlow (fun j => by rw [hdiag j]; exact hDpos.ne') heq h0
    have h1 := hx 0 (Nat.zero_le _)
    simp only [Aof, hz, mul_zero, sum_const_zero] at h1
    norm_num at h1
  refine ⟨hlast, ?_⟩
  have hsq : 0 < x (Fin.last (M + 1)) ^ 2 := by positivity
  have e := congrArg (· * x (Fin.last (M + 1))) hrow
  simp only [zero_mul] at e
  nlinarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.theorem22a
#print axioms ProjAlpha.Problem01.theorem22b
