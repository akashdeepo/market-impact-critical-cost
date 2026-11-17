import Mathlib

/-!
# Problem 01, Lemma 3.2: a Z-matrix with zero column sums has a nonnegative null vector

Paper: "Let `K` be a real square matrix with `K i j ≤ 0` for `i ≠ j` and with all column sums
equal to zero. Then there is a vector `x ≠ 0` with nonnegative components and `K x = 0`."

The proof is the one in the paper: purely algebraic, by induction on the size of the matrix,
eliminating the last variable. (An earlier draft of the paper used a limit argument instead.)
No irreducibility is assumed, and only existence of the null vector is asserted.

* If the last diagonal entry is `0`, the whole last column is `0` (its entries are `≤ 0` and
  sum to `0`), and the last unit vector works.
* Otherwise the last diagonal entry `d` is `> 0`. Eliminating the last variable (one step of
  Gaussian elimination) gives the smaller matrix
      `K' i j = K i j - K i m * K m j / d`,
  which is again a Z-matrix with zero column sums. By induction it has a nonnegative null
  vector `y`, and `x = (y, -(∑ K m j y j) / d)` is a nonnegative null vector of `K`.

LESSON 3. Induction over the size of a matrix.

* `Fin (n + 1)` is {0, ..., n}. `Fin.last (n + 1)` is the last index of `Fin (n + 2)`, and
  `j.castSucc` is index `j` of `Fin (n + 1)` seen as an index of the bigger set.
* `Fin.sum_univ_castSucc` splits a sum over `Fin (n + 2)` into the first `n + 1` terms plus
  the last one.
* `Fin.snoc y a` is the vector `y` with one more entry `a` appended at the end.
* `induction n with | zero => ... | succ n ih => ...` : prove the size-1 case, then show that
  the statement for size `n + 1` (this is `ih`) gives it for size `n + 2`.
* `field_simp` clears denominators (it needs to know they are nonzero).
-/

namespace ProjAlpha.Problem01

open Finset

/-- **Lemma 3.2.** A real square matrix with nonpositive off-diagonal entries and zero column
sums has a nonnegative null vector with positive total. -/
theorem lemmaZ : ∀ (n : ℕ) (K : Fin (n + 1) → Fin (n + 1) → ℝ),
    (∀ i j, i ≠ j → K i j ≤ 0) → (∀ j, ∑ i, K i j = 0) →
    ∃ x : Fin (n + 1) → ℝ, (∀ i, 0 ≤ x i) ∧ 0 < ∑ i, x i ∧ ∀ i, ∑ j, K i j * x j = 0 := by
  intro n
  induction n with
  | zero =>
    -- size 1: the only entry is 0, and x = (1) works
    intro K _ hcol
    refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
    intro i
    have h := hcol 0
    simp only at h ⊢
    fin_cases i
    simpa using h
  | succ n ih =>
    intro K hoff hcol
    -- diagonal entries are ≥ 0: each is minus the sum of the rest of its column
    have hdiag : ∀ j, 0 ≤ K j j := by
      intro j
      have h := hcol j
      rw [← Finset.add_sum_erase _ _ (mem_univ j)] at h
      have : ∑ i ∈ univ.erase j, K i j ≤ 0 :=
        sum_nonpos (fun i hi => hoff i j (ne_of_mem_erase hi))
      linarith
    rcases (hdiag (Fin.last (n + 1))).eq_or_lt with h0 | hpos
    · ---------------------------------------------------------- last diagonal entry is 0
      have hcolm : ∀ i, K i (Fin.last (n + 1)) = 0 := by
        have hnp : ∀ i ∈ (univ : Finset (Fin (n + 2))), K i (Fin.last (n + 1)) ≤ 0 := by
          intro i _
          by_cases hi : i = Fin.last (n + 1)
          · rw [hi, ← h0]
          · exact hoff i _ hi
        intro i
        exact (sum_eq_zero_iff_of_nonpos hnp).1 (hcol _) i (mem_univ i)
      refine ⟨fun i => if i = Fin.last (n + 1) then 1 else 0, ?_, by simp, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · intro i
        simp [hcolm]
    · ---------------------------------------------------------- last diagonal entry is > 0
      -- the eliminated matrix
      let K' : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
        K i.castSucc j.castSucc
          - K i.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc
            / K (Fin.last (n + 1)) (Fin.last (n + 1))
      have hoff' : ∀ i j, i ≠ j → K' i j ≤ 0 := by
        intro i j hij
        have h1 : K i.castSucc j.castSucc ≤ 0 :=
          hoff _ _ (fun h => hij (Fin.castSucc_injective _ h))
        have h2 : K i.castSucc (Fin.last (n + 1)) ≤ 0 := hoff _ _ (Fin.castSucc_ne_last i)
        have h3 : K (Fin.last (n + 1)) j.castSucc ≤ 0 :=
          hoff _ _ (Fin.castSucc_ne_last j).symm
        have : 0 ≤ K i.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc
            / K (Fin.last (n + 1)) (Fin.last (n + 1)) :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) hpos.le
        simp only [K']
        linarith
      have hcol' : ∀ j, ∑ i, K' i j = 0 := by
        intro j
        have hj := hcol j.castSucc
        have hm := hcol (Fin.last (n + 1))
        rw [Fin.sum_univ_castSucc] at hj hm
        simp only [K', sum_sub_distrib, ← sum_div, ← sum_mul]
        rw [show ∑ i : Fin (n + 1), K i.castSucc j.castSucc
              = -K (Fin.last (n + 1)) j.castSucc by linarith,
            show ∑ i : Fin (n + 1), K i.castSucc (Fin.last (n + 1))
              = -K (Fin.last (n + 1)) (Fin.last (n + 1)) by linarith]
        field_simp
        ring
      -- the induction hypothesis gives a null vector y of K'
      obtain ⟨y, hy0, hysum, hy⟩ := ih K' hoff' hcol'
      have hs : ∑ j, K (Fin.last (n + 1)) j.castSucc * y j ≤ 0 :=
        sum_nonpos fun j _ =>
          mul_nonpos_iff.2 (Or.inr ⟨hoff _ _ (Fin.castSucc_ne_last j).symm, hy0 j⟩)
      -- append the last entry
      refine ⟨Fin.snoc y (-(∑ j, K (Fin.last (n + 1)) j.castSucc * y j)
                / K (Fin.last (n + 1)) (Fin.last (n + 1))), ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact div_nonneg (by linarith) hpos.le
        · simp only [Fin.snoc_castSucc]
          exact hy0 j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have : 0 ≤ -(∑ j, K (Fin.last (n + 1)) j.castSucc * y j)
            / K (Fin.last (n + 1)) (Fin.last (n + 1)) := div_nonneg (by linarith) hpos.le
        linarith
      · intro i
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · -- the last row: holds by the choice of the last entry
          field_simp
          ring
        · -- the other rows: this is the equation K' y = 0
          have h := hy i'
          simp only [K', sub_mul, sum_sub_distrib] at h
          have e : ∑ j, K i'.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc
                / K (Fin.last (n + 1)) (Fin.last (n + 1)) * y j
              = K i'.castSucc (Fin.last (n + 1)) / K (Fin.last (n + 1)) (Fin.last (n + 1))
                * ∑ j, K (Fin.last (n + 1)) j.castSucc * y j := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            ring
          rw [e] at h
          have e2 : K i'.castSucc (Fin.last (n + 1))
                * (-(∑ j, K (Fin.last (n + 1)) j.castSucc * y j)
                  / K (Fin.last (n + 1)) (Fin.last (n + 1)))
              = -(K i'.castSucc (Fin.last (n + 1)) / K (Fin.last (n + 1)) (Fin.last (n + 1))
                * ∑ j, K (Fin.last (n + 1)) j.castSucc * y j) := by ring
          rw [e2]
          linarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.lemmaZ
