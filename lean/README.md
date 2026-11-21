# Lean 4 formalisation

Machine-checked versions of results of the paper *The critical transaction cost in market
impact games* (problem 01). Result numbers refer to the manuscript submitted with release v1.0.0 (21 November 2026).
Specified components of the results are formalised, under the hypotheses listed below; the
limits of the coverage are stated at the end.

## Versions and build

| | |
|---|---|
| Lean | `leanprover/lean4:v4.36.0-rc2` (file `lean-toolchain`) |
| Mathlib | tag `v4.36.0-rc2`, commit `9d581dfff2e41de989072ea63abf3daf69311520` (file `lake-manifest.json`) |
| Size | 11 files, 1,788 lines |

Install Lean through [elan](https://github.com/leanprover/elan). Then, in this folder:

    lake exe cache get      # downloads Mathlib's prebuilt files (a few GB, once)
    lake build

`bash clean_build.sh` does the same from a clean project state (it records the hash of every source
file, deletes this project's build output, fetches Mathlib's prebuilt files, and rebuilds every
module) and writes the complete log to `BUILD_LOG.txt`. Do not use `lake clean` for this: it also deletes Mathlib's prebuilt files, and
the next `lake build` then recompiles Mathlib from source, which takes hours.

A correct build ends with `Build completed successfully` and prints, for each theorem in the
table below, the line

    '<name>' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. If `sorryAx` appeared in such a line,
a proof would be unfinished; it does not, and the sources contain no `sorry`, `admit` or `axiom`.
Last build from a clean project state: 21 November 2026, 19 theorems, all with exactly these
three axioms; the complete log is in `BUILD_LOG.txt`. The log is tied to the sources: it lists the
SHA-256 hash of every Lean source file and of the three files that pin the toolchain and the
dependencies (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), computed immediately before
the build, and these are the hashes of the same files in `MANIFEST.sha256` at the top of this
repository. (An earlier build of 16 November 2026 covered the same Lean sources; the build was
repeated for the release so that the log carries the hashes.) "Clean" refers to the state from which
every module was rebuilt: the log contains style and linter warnings and no errors. The build was run on the first author's machine. It has not
been re-run independently.

## What a formal proof does and does not certify

Lean certifies that each formal statement follows from its hypotheses. It does not certify that
the formal statement says what the paper says. That has to be checked by reading the
definitions below against Section 2.1 of the paper, and the hypotheses in the table against the
statements of the paper. The definitions are short.

**How existence and invertibility are expressed.** No inverse matrix is constructed.
"`A_c` is invertible" is the injectivity statement `A_c y = 0 → y = 0`, and the conclusions are
about every solution `x` of `A_c x = 1`. That such a solution exists (an injective square matrix
is surjective) is finite-dimensional linear algebra; the paper uses it, and it is not part of
the formal development. Where a theorem below says "invertibility is proved", injectivity is
what is proved.

## The definitions to compare with the paper

All grids are sequences `t : ℕ → ℝ` with `StrictMono t`; only `t 0 < t 1 < ... < t N` is used.
Vectors are functions `Fin (N + 1) → ℝ`, so `N` is the number of steps and `N + 1` the number of
trading dates.

| Lean | Paper | Definition |
|---|---|---|
| `col G c D t j k` (`LemmaK.lean`) | entry `k` of column `j` of `A_c` for `γ = 0`, display (6) | `G (t j - t k)` if `k < j`; `D` if `k = j`; `c * G (t k - t j)` if `k > j` |
| `phicol φ t j k` (`LemmaPhi.lean`) | `Φ_{kj} = φ(t_k ∧ t_j)` | `φ (t (min j k))` |
| `colA G φ γ c θ t j k` (`MainTheorem.lean`) | entry `(k, j)` of `A_c`, display (3) | `col G c ((c + 1) / 2 * G 0 + 2 * θ) t j k + γ * phicol φ t j k` |
| `Aof N colF y k` (`MainTheorem.lean`) | `(A y)_k` | `∑ j, colF j k * y j` |
| `Tapp N t m i` (`LemmaK.lean`) | `(T m)_i`, display (5) | used only inside proofs and in `lemmaK`, `lemmaPhi` |
| `eqGrid T N k` (`LuoSchied.lean`) | equidistant grid `kT/N` | `T / N * k` |
| `gameMatrix G c D t` (`Counterexamples.lean`) | `A_c` for `γ = 0`, over the rationals | used for the exact examples |

"`x` solves `A_c x = 1`" is written `∀ k ≤ N, Aof N (colA G φ γ c θ t) x k = 1`, and "`A_c` is
invertible" is written `∀ y, (∀ k ≤ N, Aof N (colA G φ γ c θ t) y k = 0) → y = 0`. The vectors
`v` and `w` of the paper are `x / ∑ x` for `c = n` and `c = 0`; since the theorems are about the
signs of the components of `x`, and `∑ x > 0` when `x ≥ 0` and `x ≠ 0`, they are stated for `x`.

## From the paper to the formal statements

| Paper | Lean theorem (file) | Hypotheses of the formal statement | Not covered |
|---|---|---|---|
| **Theorem 2.1**, nonnegativity | `theorem21` (`MainTheorem.lean`) | `1 ≤ N`; `G` convex and antitone on `[0, ∞)`, `G ≥ 0`; `φ` monotone, convex, `≥ 0` on `[t 0, t N]`; `γ ≥ 0`, `c ≥ 0`, `|c - 1| / 4 * G 0 ≤ θ`; **`A_c` invertible (hypothesis `hinj`)**; `x` solves `A_c x = 1`. Conclusion: `∀ j, 0 ≤ x j`. | Invertibility (Lemmas A.1 and 3.1, by hand). The strict-positivity statement. |
| general form of the argument | `positivity` (`MainTheorem.lean`) | any matrix whose differenced form has nonpositive off-diagonal entries and whose last row is nonnegative, and which is invertible | |
| **Theorem 2.2 (a)** | `theorem22a` (`Theorem22.lean`) | `1 ≤ N`; `G` antitone on `[0, ∞)`, `0 < G 0`; `φ` monotone; `γ ≥ 0`, **`1 < c`** (real), `θ ≥ 0`; `(c + 1) / 2 * G 0 + 2 * θ < c * G (t 1 - t 0)`; `x` is **any** solution of `A_c x = 1`. Conclusion: `∃ j, x j < 0`. | Nothing: no invertibility or positive definiteness is assumed. |
| **Theorem 2.2 (b)** | `theorem22b` (`Theorem22.lean`) | grid with `M + 2` points; `0 < G 0`, `θ ≥ 0`; `G 0 / 2 + 2 θ + γ (φ(t_{M+1}) - φ(t_M)) < G (t_{M+1} - t_M)`; `x` is any solution of `A_0 x = 1`. Conclusion: `x_{M+1} ≠ 0` and `x_M * x_{M+1} < 0`. | Nothing. No monotonicity is used. |
| **Corollary 2.3** (Schied–Zhang) | `schied_zhang` (`SchiedZhang.lean`) | `G` convex, antitone, `≥ 0`, `0 < G 0`, right-continuous at `0`; `θ ≥ 0`; `γ = 0` (`φ = 0`). (i) If `G 0 / 4 ≤ θ`: on every grid the solution for `c = 0` is `≥ 0`, and the solution for `c = 2` is `≥ 0` **if `A_2` is invertible**. (ii) If `θ < G 0 / 4`: there is a grid (two points) on which every solution for `c = 2` and every solution for `c = 0` has a negative component. | Invertibility for `c = 2`. |
| **Corollary 2.4** (Luo–Schied), `v` | `luo_schied_v` (`LuoSchied.lean`) | `G` convex, antitone, `≥ 0`, `0 < G 0`, right-continuous at `0`; `φ` monotone, convex, `≥ 0` on `[0, T]`; `γ ≥ 0`, `1 < c`, `θ ≥ 0`. (i) If `(c - 1) / 4 * G 0 ≤ θ`: on every equidistant grid the solution is `≥ 0` **if `A_c` is invertible**. (ii) If `θ <` that level: `∃ N0, ∀ N ≥ N0`, every solution on the grid with `N` steps has a negative component. | Invertibility in (i). The displayed two-sided bounds. |
| **Corollary 2.4** (Luo–Schied), `w` | `luo_schied_w` (`LuoSchied.lean`) | `G` antitone, `0 < G 0`, right-continuous at `0`; `φ` monotone, `≥ 0` on `[0, T]`, left-continuous at `T`; `γ ≥ 0`, `θ ≥ 0`. (i) If `G 0 / 4 ≤ θ`: the solution is `≥ 0` on every equidistant grid. (ii) If `θ < G 0 / 4`: negative component on all sufficiently fine equidistant grids. | The displayed two-sided bounds. No convexity is needed. |
| **Theorem 2.5**, step condition | `theorem25_sharp` (`Theorem25.lean`) | `G` antitone on `[0, ∞)`, `0 < G 0`; `φ` monotone, `≥ 0`; `γ ≥ 0`, `θ ≥ 0`; `∀ i < N, G (t (i+1) - t i) ≤ G 0 / 2 + 2 θ + γ (φ (t (i+1)) - φ (t i))`. Conclusion: **`A_0` is invertible**, and the solution of `A_0 x = 1` is `≥ 0`. | The strict-positivity statement. |
| **Theorem 2.5**, `θ ≥ G(0)/4` | `theorem25` (`Theorem25.lean`) | as above with `G 0 / 4 ≤ θ` in place of the step condition | |
| **Proposition 2.6**, values | `counterexample_w`, `counterexample_w_exact`, `rebound_values`, `counterexample_v`, `counterexample_v_value` (`Counterexamples.lean`) | every solution of the stated rational system; the kernel values of `G_1` at `0, 1, 2, 3` are derived over the reals from the formula with the cosine | Strict positive definiteness of `G_1` and `G_2` (by hand). The value for `N = 8`, `T = 1` (double precision in the paper). |
| **Proposition 2.7** | `exact_threshold_w` (`ExactThreshold.lean`) | hypotheses of `theorem25_sharp`, and the last step binding: `∀ i < M + 1, G(h_i) - γ Δ_i ≤ G(h_M) - γ Δ_M`. (a) If `G(h_M) ≤ d + γ Δ_M`: invertible and solution `≥ 0`. (b) If `d + γ Δ_M < G(h_M)`: every solution has `x_M * x_{M+1} < 0`. | The closed formula for the level, which is a restatement of (a) and (b). |
| **Proposition 2.8**, the equivalence | `inventory_condition` (`InventoryTheta.lean`) | real numbers `X̄, X, v, w`. Conclusion: `0 ≤ X̄ v + (X - X̄) w ↔ X̄ (w - v) ≤ X w`. | The statements about `ρ` (elementary). |
| **Example 2.9**, at `θ = 1/4` | `inventory_example` (`Counterexamples.lean`) | every pair of solutions of the two rational systems. Conclusion: `v = (3/5, 2/5)`, `w = (1/3, 2/3)`, `5 v - 4 w = (5/3, -2/3)`. | The first-order conditions (checked in `code/symbolic_checks.py`). |
| **Example 2.9**, every `θ ≥ 0` | `inventory_example_theta`, `inventory_buyback_iff` (`InventoryTheta.lean`) | rational `θ ≥ 0`; every pair of solutions of the two systems with diagonals `3/2 + 2θ` and `1/2 + 2θ`. Conclusions: `5 v₁ - 4 w₁ = (1/2 + 2θ)(4θ - 7/2) / ((3/2 + 4θ)(1/2 + 4θ))`, and this is `< 0` if and only if `θ < 7/8`. | The formulas for `v`, `w` and `ρ` separately (checked in exact arithmetic). |
| **Lemma 3.1** | not formalised | | By hand. |
| **Lemma 3.2** | `lemmaZ` (`LemmaZ.lean`) | real square matrix of size `n + 1`, off-diagonal entries `≤ 0`, column sums `0`. Conclusion: a vector `x ≥ 0` with `∑ x > 0` and `K x = 0`. | |
| **Lemma 3.3** | `lemmaK` (`LemmaK.lean`) for the kernel part, `lemmaPhi` (`LemmaPhi.lean`) for the `φ` part | `lemmaK`: `1 ≤ N`; `G` convex and antitone on `[0, ∞)`; `c ≥ 0`, `G 0 ≤ D`, `c * G 0 ≤ D`; `i, j ≤ N`, `i ≠ j`. Conclusion: `Tapp N t (col G c D t j) i ≤ 0`. `lemmaPhi`: `φ` monotone and convex on `[t 0, t N]`. | `G ≥ 0` is not needed here. |
| **Lemma A.1** | not formalised | | By hand. |

## Summary of what is assumed and what is proved

- **Proved in Lean with no analytic input:** Theorems 2.2 and 2.5, Proposition 2.7, the `w`
  parts of Corollaries 2.3 and 2.4, Lemmas 3.2 and 3.3, the equivalence in Proposition 2.8, the
  exact values in Proposition 2.6, and Example 2.9 for every `θ ≥ 0`.
- **Proved in Lean assuming that `A_c` is invertible:** Theorem 2.1 (nonnegativity) and the `v`
  parts of Corollaries 2.3 and 2.4 at and above the level. In the paper, invertibility follows
  from Lemma A.1 and Lemma 3.1, which are proved by hand.
- **Not formalised:** Lemma A.1, Lemma 3.1, positive definiteness of the two kernels in
  Proposition 2.6, the strict-positivity statements of Theorems 2.1 and 2.5, the two-sided
  bounds in Corollary 2.4, and the statements about `ρ` in Proposition 2.8.

## Files

| File | Contents |
|---|---|
| `ProjAlphaLean/LemmaK.lean`, `LemmaPhi.lean` | Lemma 3.3 |
| `ProjAlphaLean/LemmaZ.lean` | Lemma 3.2 |
| `ProjAlphaLean/MainTheorem.lean` | Theorem 2.1 |
| `ProjAlphaLean/Theorem25.lean` | Theorem 2.5 |
| `ProjAlphaLean/Theorem22.lean` | Theorem 2.2 |
| `ProjAlphaLean/ExactThreshold.lean` | Proposition 2.7 |
| `ProjAlphaLean/SchiedZhang.lean` | Corollary 2.3 |
| `ProjAlphaLean/LuoSchied.lean` | Corollary 2.4 |
| `ProjAlphaLean/Counterexamples.lean` | Proposition 2.6 and Example 2.9 at `θ = 1/4` |
| `ProjAlphaLean/InventoryTheta.lean` | Proposition 2.8 (equivalence) and Example 2.9 for every `θ` |
| `clean_build.sh`, `BUILD_LOG.txt` | script for a clean build, and its complete log |

Each file opens with a short "lesson" comment that explains the Lean used in it, for readers
who are new to Lean.
