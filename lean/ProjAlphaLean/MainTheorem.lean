import Mathlib
import ProjAlphaLean.LemmaK
import ProjAlphaLean.LemmaZ
import ProjAlphaLean.LemmaPhi

/-!
# Problem 01, Theorem 2.1: nonnegativity at and above the critical level (any `γ ≥ 0`)

Paper: "Let `G` be convex, nonincreasing and nonconstant ... If `θ ≥ |c - 1| G(0) / 4`, then all
components of `A_c⁻¹ 1` are nonnegative, for every time grid."

What is assumed here, and why. The paper gets invertibility of `A_c` from positive
definiteness of the kernel (Lemmas A.1 and 3.1, proved by hand). We take invertibility as a
hypothesis (`hinj`: `A_c y = 0` only for `y = 0`) and prove everything else. Note that we need
only this, not positive definiteness itself: the sign of the solution comes from Lemmas 3.2
and 3.3 and from `G ≥ 0`.

The proof (the paper's, with a small change at the end):
1. `K = T A_c` has nonpositive off-diagonal entries (Lemma 3.3, file `LemmaK.lean`) and zero
   column sums (the rows of `T` telescope).
2. Lemma 3.2 (file `LemmaZ.lean`) gives `y ≥ 0` with positive total and `K y = 0`.
3. `T (A_c y) = 0`, so `A_c y` is a constant vector `λ 1`.
4. `λ ≥ 0` because the last row of `A_c` has nonnegative entries, and `λ ≠ 0` because `A_c`
   is invertible and `y ≠ 0`.
5. Hence the solution of `A_c x = 1` is `x = y / λ ≥ 0`.

LESSON 4. Assembling a theorem from lemmas.

Each step above is one `have` below, and each cites a lemma proved earlier, either in this
file or in another file (`import ProjAlphaLean.LemmaK` makes that file's results available).
`Finset.sum_range_sub'` is Mathlib's telescoping sum: `∑_{i<n} (f i - f (i+1)) = f 0 - f n`.
-/

namespace ProjAlpha.Problem01

open Finset Set

variable {G : ℝ → ℝ}

/-! ## Three facts about the difference operator `T` -/

/-- `T` is linear: `T (∑ y_j f_j) = ∑ y_j T f_j`. -/
lemma Tapp_linear (N : ℕ) (t : ℕ → ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (y : ι → ℝ) (i : ℕ) :
    Tapp N t (fun k => ∑ j ∈ s, f j k * y j) i = ∑ j ∈ s, Tapp N t (f j) i * y j := by
  by_cases h0 : i = 0
  · simp only [Tapp, h0, ↓reduceIte]
    rw [← sum_sub_distrib, ← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun j _ => by ring
  · by_cases hN : i = N
    · subst hN
      simp only [Tapp, h0, ↓reduceIte]
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun j _ => by ring
    · simp only [Tapp, h0, hN, ↓reduceIte]
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring

/-- The slope of `m` to the left of `t i`, set to `0` outside `1 ≤ i ≤ N`. -/
noncomputable def slopeL (N : ℕ) (t m : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ N + 1 ≤ i then 0 else (m i - m (i - 1)) / (t i - t (i - 1))

/-- Row `i` of `T m` is a difference of consecutive slopes. -/
lemma Tapp_eq_slope {N : ℕ} (hN : 1 ≤ N) (t m : ℕ → ℝ) {i : ℕ} (hi : i ≤ N) :
    Tapp N t m i = slopeL N t m i - slopeL N t m (i + 1) := by
  by_cases h0 : i = 0
  · subst h0
    simp only [Tapp, slopeL, ↓reduceIte, true_or, show ¬ (1 = 0 ∨ N + 1 ≤ 1) by omega,
      Nat.sub_self, zero_add]
    ring
  · by_cases hN' : i = N
    · subst hN'
      unfold Tapp slopeL
      rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_right (show ¬ (i = 0 ∨ i + 1 ≤ i) by omega),
        ite_eq_left (show (i + 1 = 0 ∨ i + 1 ≤ i + 1) by omega)]
      ring
    · unfold Tapp slopeL
      rw [ite_eq_right h0, ite_eq_right hN', ite_eq_right (show ¬ (i = 0 ∨ N + 1 ≤ i) by omega),
        ite_eq_right (show ¬ (i + 1 = 0 ∨ N + 1 ≤ i + 1) by omega), Nat.add_sub_cancel]

/-- The column sums of `T` vanish: `∑_i (T m)_i = 0`. -/
lemma Tapp_sum_zero {N : ℕ} (hN : 1 ≤ N) (t m : ℕ → ℝ) :
    ∑ i : Fin (N + 1), Tapp N t m i = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Tapp N t m i)]
  rw [sum_congr rfl fun i hi => Tapp_eq_slope hN t m (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [sum_range_sub']
  simp [slopeL]

/-- `T m = 0` only for constant `m`. -/
lemma Tapp_ker {N : ℕ} (hN : 1 ≤ N) {t : ℕ → ℝ} (ht : StrictMono t) {m : ℕ → ℝ}
    (h : ∀ i ≤ N, Tapp N t m i = 0) : ∀ k ≤ N, m k = m 0 := by
  have hs : ∀ i ≤ N + 1, slopeL N t m i = 0 := by
    intro i
    induction i with
    | zero => intro _; simp [slopeL]
    | succ i ih =>
      intro hi
      have e := Tapp_eq_slope hN t m (i := i) (by omega)
      rw [h i (by omega), ih (by omega)] at e
      linarith
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have e := hs (k + 1) (by omega)
    simp only [slopeL, show ¬ (k + 1 = 0 ∨ N + 1 ≤ k + 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel] at e
    have hd : t (k + 1) - t k ≠ 0 := (sub_pos.2 (ht (Nat.lt_succ_self k))).ne'
    rcases div_eq_zero_iff.1 e with e1 | e1
    · linarith [ih (by omega)]
    · exact absurd e1 hd

/-! ## The theorem, for any matrix whose differenced form is a Z-matrix -/

/-- `A y` at grid index `k`, for the matrix whose column `j` is `colF j`. -/
noncomputable def Aof (N : ℕ) (colF : ℕ → ℕ → ℝ) (y : Fin (N + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), colF j k * y j

/-- **The positivity argument, in general form.** Let `A` be an invertible matrix on the grid
`t 0 < ... < t N` such that `T A` has nonpositive off-diagonal entries and the last row of `A`
is nonnegative. Then the solution of `A x = 1` has no negative component. -/
theorem positivity (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht : StrictMono t)
    (colF : ℕ → ℕ → ℝ)
    (hoffF : ∀ i j, i ≤ N → j ≤ N → i ≠ j → Tapp N t (colF j) i ≤ 0)
    (hlast : ∀ j, j ≤ N → 0 ≤ colF j N)
    (hinj : ∀ y : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N colF y k = 0) → y = 0)
    (x : Fin (N + 1) → ℝ) (hx : ∀ k ≤ N, Aof N colF x k = 1) :
    ∀ j, 0 ≤ x j := by
  -- Step 1: K = T A is a Z-matrix with zero column sums
  let K : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j => Tapp N t (colF j) i
  have hoff : ∀ i j, i ≠ j → K i j ≤ 0 := fun i j hij =>
    hoffF i j (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) (fun h => hij (Fin.ext h))
  have hcol : ∀ j, ∑ i, K i j = 0 := fun j => Tapp_sum_zero hN t (colF j)
  -- Step 2: a nonnegative null vector y of K (Lemma 3.2)
  obtain ⟨y, hy0, hysum, hy⟩ := lemmaZ N K hoff hcol
  -- Step 3: A y is constant
  have hT : ∀ i ≤ N, Tapp N t (Aof N colF y) i = 0 := by
    intro i hi
    have e : Tapp N t (Aof N colF y) i = ∑ j : Fin (N + 1), Tapp N t (colF j) i * y j :=
      Tapp_linear N t univ (fun (j : Fin (N + 1)) k => colF j k) y i
    rw [e]
    exact hy ⟨i, by omega⟩
  have hconst := Tapp_ker hN ht hT
  -- Step 4: λ = (A y)_N is positive
  have hlam0 : 0 ≤ Aof N colF y N :=
    sum_nonneg fun j _ => mul_nonneg (hlast j (Nat.lt_succ_iff.1 j.2)) (hy0 j)
  have hlam : 0 < Aof N colF y N := by
    refine lt_of_le_of_ne hlam0 fun h => ?_
    have hy_zero : y = 0 := hinj y fun k hk => by
      rw [hconst k hk, ← hconst N le_rfl, ← h]
    simp [hy_zero] at hysum
  -- Step 5: x = y / λ
  have hxy : (fun j => x j - y j / Aof N colF y N) = 0 := by
    apply hinj
    intro k hk
    have e : Aof N colF (fun j => x j - y j / Aof N colF y N) k
        = Aof N colF x k - Aof N colF y k / Aof N colF y N := by
      simp only [Aof]
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, hx k hk, hconst k hk, ← hconst N le_rfl, div_self hlam.ne']
    ring
  intro j
  have e := congrFun hxy j
  simp only [Pi.zero_apply] at e
  have : x j = y j / Aof N colF y N := by linarith
  rw [this]
  exact div_nonneg (hy0 j) hlam.le

/-- The critical level: `θ ≥ |c - 1| G(0) / 4` is what makes `D_c = (c + 1) G(0) / 2 + 2θ`
satisfy both `D_c ≥ G(0)` and `D_c ≥ c G(0)`. -/
lemma critical_level {c θ g : ℝ} (hg : 0 ≤ g) (hθ : |c - 1| / 4 * g ≤ θ) :
    g ≤ (c + 1) / 2 * g + 2 * θ ∧ c * g ≤ (c + 1) / 2 * g + 2 * θ := by
  rcases le_total c 1 with h | h
  · rw [abs_of_nonpos (by linarith)] at hθ
    constructor <;> nlinarith
  · rw [abs_of_nonneg (by linarith)] at hθ
    constructor <;> nlinarith

/-- The matrix `A_c` of the paper, with risk aversion: column `j`, entry `k`. -/
noncomputable def colA (G : ℝ → ℝ) (φ : ℝ → ℝ) (γ c θ : ℝ) (t : ℕ → ℝ) (j k : ℕ) : ℝ :=
  col G c ((c + 1) / 2 * G 0 + 2 * θ) t j k + γ * phicol φ t j k

/-- **Theorem 2.1 of the paper.** Let `G ≥ 0` be convex and nonincreasing on `[0, ∞)`, let `φ`
be nonnegative, nondecreasing and convex on `[t 0, t N]`, let `γ ≥ 0`, `c ≥ 0` and
`θ ≥ |c - 1| G(0) / 4`, and let `A_c` be invertible. Then every component of `A_c⁻¹ 1` is
nonnegative. The cases `c = n` and `c = 0` are parts (a) and (b), for `v` and `w`. -/
theorem theorem21 (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) (ht : StrictMono t)
    {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici 0) G) (hGa : AntitoneOn G (Ici 0))
    (hG0 : ∀ s, 0 ≤ s → 0 ≤ G s)
    {φ : ℝ → ℝ} (hφm : MonotoneOn φ (Icc (t 0) (t N))) (hφc : ConvexOn ℝ (Icc (t 0) (t N)) φ)
    (hφ0 : ∀ s ∈ Icc (t 0) (t N), 0 ≤ φ s)
    {γ c θ : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hθ : |c - 1| / 4 * G 0 ≤ θ)
    (hinj : ∀ y : Fin (N + 1) → ℝ, (∀ k ≤ N, Aof N (colA G φ γ c θ t) y k = 0) → y = 0)
    (x : Fin (N + 1) → ℝ) (hx : ∀ k ≤ N, Aof N (colA G φ γ c θ t) x k = 1) :
    ∀ j, 0 ≤ x j := by
  obtain ⟨hD1, hDc⟩ := critical_level (hG0 0 le_rfl) hθ
  refine positivity N hN t ht (colA G φ γ c θ t) ?_ ?_ hinj x hx
  · -- T A_c = T (G part) + γ T (φ part): both have nonpositive off-diagonal entries
    intro i j hi hj hij
    have split : Tapp N t (colA G φ γ c θ t j) i
        = Tapp N t (col G c ((c + 1) / 2 * G 0 + 2 * θ) t j) i
          + γ * Tapp N t (phicol φ t j) i := by
      have e := Tapp_linear N t (univ : Finset (Fin 2))
        (fun b k => if b = 0 then col G c ((c + 1) / 2 * G 0 + 2 * θ) t j k
                    else phicol φ t j k)
        (fun b => if b = 0 then 1 else γ) i
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one,
        show ((1 : Fin 2) = 0) = False by decide] at e
      rw [show colA G φ γ c θ t j = fun k => col G c ((c + 1) / 2 * G 0 + 2 * θ) t j k
            + phicol φ t j k * γ by funext k; simp only [colA]; ring, e]
      ring
    rw [split]
    have h1 := lemmaK N hN t ht hG hGa hc hD1 hDc hi hj hij
    have h2 := lemmaPhi N hN t ht hφm hφc hi hj hij
    nlinarith
  · -- the last row of A_c is nonnegative
    intro j hj
    have hmem : t j ∈ Icc (t 0) (t N) := ⟨ht.monotone (Nat.zero_le j), ht.monotone hj⟩
    have hphi : 0 ≤ γ * phicol φ t j N := by
      simp only [phicol, show min j N = j by omega]
      exact mul_nonneg hγ (hφ0 _ hmem)
    have hcol : 0 ≤ col G c ((c + 1) / 2 * G 0 + 2 * θ) t j N := by
      unfold col
      split_ifs with h1 h2
      · omega
      · exact (hG0 0 le_rfl).trans hD1
      · exact mul_nonneg hc (hG0 _ (sub_nonneg.2 (ht.monotone hj)))
    simp only [colA]
    linarith

end ProjAlpha.Problem01

#print axioms ProjAlpha.Problem01.theorem21
