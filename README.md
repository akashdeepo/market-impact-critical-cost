# The critical transaction cost in market impact games

**When traders sell into the same market, their equilibrium strategies can zig-zag: sell, buy back, sell again. A cost on each trade damps this. Schied and Zhang, and later Luo and Schied, conjectured the exact cost level at which the two building blocks of the equilibrium stop changing sign. This repository proves the conjectures for convex price-impact decay, shows by exact counterexamples that they fail in general, and formalises specified parts of the results in Lean 4.**

*Akash Deep and Svetlozar T. Rachev (Texas Tech University)*

This is the companion repository of the paper *The critical transaction cost in market impact games: a proof for convex decay kernels, and counterexamples*. It holds the verification code, the Lean proofs and the figures. The paper itself is not stored here; a link to the preprint will be added when it is posted.

**Release v1.0.0 (21 November 2026)** is the version cited in the paper. [`MANIFEST.sha256`](MANIFEST.sha256) lists the SHA-256 hash of every file of the release.

![Lean 4](https://img.shields.io/badge/Lean_4-specified_parts_formalised-2a78d6)
![exact arithmetic](https://img.shields.io/badge/counterexamples-exact_rational_arithmetic-1baf7a)
![status](https://img.shields.io/badge/status-revised_draft,_not_yet_peer_reviewed-eb6834)

<p align="center">
  <img src="figures/oscillations.gif" alt="Animation: equilibrium trades on 21 trading dates for two traders, in the two basic cases: equal inventories and opposite inventories. At zero transaction cost, half the trades go against the planned direction (orange). As the cost rises the orange trades shrink, and they are gone by theta star = G(0)/4; on this schedule a little earlier." width="820">
</p>

<p align="center"><sub>Two traders, 21 trading dates, in the two basic cases: equal inventories (left) and opposite inventories (right). Orange bars are trades against the planned direction. In both cases they are gone by the critical transaction cost θ* = G(0)/4, the level that works for <i>every</i> trading schedule. On this particular 20-step schedule they disappear a little earlier: at about 0.86 θ* on the left (computed), and at exactly 19/21 of θ* on the right (Proposition 2.7).</sub></p>

---

## The story

Imagine you must sell a large block of shares by the end of the day. Every sale pushes the price down a little, and the push fades only gradually. A sensible seller spreads the sales out.

Now imagine a second trader in the same stock at the same time, and each of you knows the other is there. Your sales depress the price the other one gets, and theirs depress yours. In 2008 Torsten Schöneborn noticed that the equilibrium of this game can be bizarre: each trader sells, buys back, sells again, in a rapid zig-zag. That is the animation at zero cost.

Alexander Schied and Tao Zhang studied this "hot-potato game". They showed that every trader's equilibrium strategy is a combination of just two patterns:

- **v**, the pattern every trader follows when all start with the **same** position;
- **w**, the pattern that carries the **differences** between positions, and the whole strategy when the positions sum to zero.

They added a cost θ·(trade size)² on each trade, the kind of cost that slippage or a transaction tax creates, and proved for the simplest model of fading impact (exponential decay) that both patterns are free of sign changes on every evenly spaced trading schedule exactly when θ is at least **one quarter of the immediate price impact**, θ* = G(0)/4. (Schied and Zhang note that this cost can also be read as temporary price impact; we follow Luo and Schied and treat it as a separate cost.) They **conjectured that this holds for every reasonable decay**. Luo and Schied later conjectured the corresponding levels for any number of risk-averse traders.

**What this repository shows:**

1. **The conjectures are true whenever the impact fades in a convex way**, that is, quickly at first and then more slowly. That covers the models people actually use, such as exponential and power-law decay. It holds on every schedule of trading dates and for any number of traders; with risk aversion it also assumes that the variance of the unaffected price is a convex function of time, as it is for Brownian motion.
2. **They are false in general.** A decay that rebounds, and even the smooth, decreasing decay 1/(1+t²), produce sign changes at the conjectured level. Both counterexamples are checked in exact fractions, with no rounding anywhere.
3. **The levels are exact, as levels that work on every schedule.** Just below them, a sign change appears whenever the first trading interval (for **v**) or the last one (for **w**) is short enough. On one fixed schedule a lower cost can be enough.
4. **What it means for individual traders depends on their positions.** If all traders start equal, or if their positions sum to zero, then above the level nobody trades against their own direction. If positions are unequal, that is not automatic: a trader holding much less than the average can still buy back at the critical cost and above it. The paper gives the exact condition, and an example with positions 1 and 9 in which the smaller trader buys back for every cost up to 3.5 times the critical one. On that example's two-date schedule, no cost level removes buy-backs for all positive positions.

## What is proved

The main result, Theorem 1.1 of the paper, in one table. "≥ 0" means that all components of the pattern are nonnegative on every time grid, at and above the level shown.

| Assumption on how impact decays | **w** at θ ≥ G(0)/4 | **v** at θ ≥ (n−1)G(0)/4 |
|---|---|---|
| positive definite (the original setting) | can fail (counterexample) | can fail (counterexample) |
| decreasing | ≥ 0 | can fail (counterexample) |
| **convex and decreasing** | **≥ 0** | **≥ 0** |

Below the levels, negative components appear on grids whose first step (for **v**) or last step (for **w**) is short enough, for every strictly positive definite kernel that is continuous at zero (and nonincreasing, in the case of **v**), and for each fixed risk aversion. The counterexamples show that the two broader classes are not enough; they do not show that convexity is necessary for each individual kernel. For **v** with risk aversion, the theorem also needs the variance function to be convex.

<p align="center">
  <img src="figures/equilibrium.png" alt="Figure 1 of the paper: the vectors v and w at theta = 0, theta star / 2 and theta star." width="760">
</p>
<p align="center"><sub>Figure 1 of the paper, in exact arithmetic. At half the critical cost the only negative components left are at the start for <b>v</b> and at the end for <b>w</b>, which is where the proof says to look.</sub></p>

Beyond the main theorem, the paper contains:

- **the exact critical level of a single grid for w** (Proposition 2.7), for example (N−1)/(N+1) of θ* on an evenly spaced grid with N steps for the kernel 1/(1+t), and an exact example showing that on other grids the set of costs with a negative component need not be an interval;
- **a backward recursion that computes w** in O(N²) arithmetic operations, where N is the number of steps of the trading grid, without forming a matrix (Algorithm 1);
- **bounds and convergence rates** for the grid levels of both patterns (Corollary 2.4);
- **strict positivity** above the levels (Theorem 2.1);
- **the condition on positions** under which every trader's strategy is one-directional (Proposition 2.8), and the example where it fails, at the critical level and up to 3.5 times above it (Example 2.9, below).

<p align="center">
  <img src="figures/inventory.png" alt="Figure 3 of the paper. Left: the smallest inventory ratio for which a trader does not buy back, as a function of the transaction cost. Right: the second trade of the trader with inventory 1 against 9, negative for costs below 7/8." width="760">
</p>
<p align="center"><sub>Figure 3 of the paper (a model illustration from exact formulas, not market data). On a two-date schedule, a trader holding the fraction X<sub>i</sub>/X̄ of the average position buys back below the curve. With positions 1 and 9 the smaller trader buys back for every cost below 7/8, although both basis patterns are nonnegative from cost 0 on.</sub></p>

## For mathematicians: the idea in three steps

The vectors **v** and **w** are normalised solutions of a linear system A<sub>c</sub>x = **1**, where A<sub>c</sub> is built from the decay kernel G and is **not symmetric** unless c = 1 (a single trader).

1. **Difference the system.** Multiply by the second-difference operator T of the time grid, the weighted Laplacian of a path. Since T**1** = 0, the right-hand side disappears: K x = 0 with K = T A<sub>c</sub>. Since **1**ᵀT = 0, every column of K sums to zero.
2. **Read off signs.** If the off-diagonal entries of K are ≤ 0, then −Kᵀ is the generator of a continuous-time Markov chain on the grid and K has a nonnegative null vector; since A<sub>c</sub> is invertible, x is a multiple of it. Convexity of G makes every off-diagonal entry ≤ 0 *except possibly those next to the diagonal*, and our bounds show that those are ≤ 0 as soon as D<sub>c</sub> ≥ max(1, c)·G(0), that is, **θ ≥ |c − 1|·G(0)/4**. That is where the critical level comes from. On one fixed grid this condition is sufficient, not necessary; it cannot be weakened uniformly over all grids.
3. **Sharpness from the boundary rows.** Below the level, the corner entry of K has the wrong sign once the first (or last) grid step is short, and that forces a negative component.

<p align="center">
  <img src="figures/matrix_signs.gif" alt="Animation: the 8 by 8 matrix K = T A_c for v and for w. Off-diagonal entries with the wrong sign (orange) lie next to the diagonal and are gone by theta star." width="720">
</p>
<p align="center"><sub>The sign pattern of K on an 8-point grid as θ rises. The wrong-sign entries (orange) sit next to the diagonal, below it for <b>v</b> and above it for <b>w</b>. They are gone by θ*; on this fixed grid the last one disappears at about 0.89 θ* for <b>v</b> and 0.94 θ* for <b>w</b> (computed in double precision).</sub></p>

For a single trader this repackages the convexity inequality of Alfonsi, Schied and Slynko (2012). Their argument uses the symmetry of the matrix, which is lost for two or more traders; the entries next to the diagonal, which produce the critical level, are the new ingredient. For the linear kernel G(t) = a − t, the product T Γ is the Laplacian-times-distance-matrix identity of Bapat, Kirkland and Neumann (2005); the key lemma extends it, in one direction, from linear to convex kernels.

<p align="center">
  <img src="figures/threshold.png" alt="Figure 2 of the paper: the critical level of the grid with N steps, for v (computed) and for w (exact), between the lower bound and theta star." width="760">
</p>
<p align="center"><sub>Figure 2 of the paper. The critical level of a single grid lies below θ* and tends to it as the grid is refined. For <b>w</b> it is known exactly.</sub></p>

## How do we know it is right?

| Check | What it rules out | Where |
|---|---|---|
| **Exact rational arithmetic** (Python `fractions`, and SymPy) | Rounding errors and wrong signs in the examples: the counterexamples are exact fractions, e.g. v₁ = −52421434170942304 / 94908984524711400105. For the theorems it checks finitely many random instances, which supports the proofs and does not replace them. | [`code/verify.py`](code/verify.py), [`code/symbolic_checks.py`](code/symbolic_checks.py) |
| **Lean 4 with Mathlib**, a proof assistant | Gaps in the logic of the formalised statements: a proof is accepted only if every step follows from the axioms | [`lean/`](lean/) |

Specified components of the results are formalised in Lean, under stated hypotheses (the full table is in [`lean/README.md`](lean/README.md)):

- **With no analytic input:** the oscillation theorem (2.2), the monotone-kernel theorem (2.5), the exact grid level (Proposition 2.7), the **w** parts of both corollaries, the two matrix lemmas (3.2, 3.3), the equivalence in Proposition 2.8, the exact values in the counterexamples, and Example 2.9 for every cost level.
- **Assuming that the matrix A<sub>c</sub> is invertible:** nonnegativity in the main theorem (2.1) and the **v** parts of the corollaries. Invertibility follows from positive definiteness of convex kernels, which the paper proves by hand (Lemma A.1).
- **Not formalised:** positive definiteness (Lemma A.1 and the two counterexample kernels), the strict-positivity statements, and the two-sided bounds in Corollary 2.4.
- **How existence is handled:** the formal statements express invertibility as injectivity and speak about every solution of the linear system; they do not construct an inverse. That a solution exists is finite-dimensional linear algebra, used in the paper and not part of the formal development.

The formal development has 1,788 lines, no `sorry`, and every theorem depends only on Lean's three standard axioms. The complete log of a build from a clean project state, with the versions of Lean and Mathlib and the axioms reported for each theorem, is in [`lean/BUILD_LOG.txt`](lean/BUILD_LOG.txt); the log contains style and linter warnings and no errors. The log also lists the SHA-256 hash of every Lean source file that the build checked, and these agree with `MANIFEST.sha256`, so the log is tied to the sources of this release. The build was run by the first author with Claude Code; it has not been re-run independently by a second party. A formal proof certifies the formal statement; that the formal definitions match the paper has to be checked by reading them, and `lean/README.md` lists them.

## What this does not show

- Nonnegative **v** and **w** do not by themselves make every trader's strategy one-directional when positions are unequal, at the critical level or above it (Proposition 2.8, Example 2.9).
- The figures and animations use one kernel, 1/(1+t), two traders and no risk aversion. They illustrate the theorems; they are not evidence for them. The animations are computed in double precision.
- The equilibrium is the one of Luo and Schied: mean-variance optimisation over deterministic strategies. We do not extend their existence result.
- It does not say what happens for kernels that are decreasing with zero slope at the origin, such as 1/(1+t²). Numerically, **v** seems to have **no** critical level at all for them (Remark 4.2, Question 4.3); this is evidence, not proof.
- The results are statements about a stylised model of price impact, not about any real market.
- The paper is a draft and has not yet been peer reviewed. The comparison with the source papers was made against the versions posted by their authors: the last arXiv versions of the two conjecture papers and the preprint of August 2011 of Alfonsi, Schied and Slynko. The typeset journal versions are behind paywalls and were not accessed. The paper says where this matters, and its novelty claims are qualified accordingly.

## Repository contents

```
code/                  verify.py          exact checks: the theorems on finitely many random instances,
                                          and every explicit example
                       symbolic_checks.py symbolic (SymPy) re-derivation of the examples
                       explore_float.py   the numerical scan of Table 3 (double precision)
                       numerical_reliability.py  residuals, condition numbers and exact spot checks
                                          for the double-precision computations
                       make_figures.py    Figures 1 to 3 of the paper, and their PNG copies in figures/
                       make_animations.py the animations in this README
                       requirements.txt, EXPECTED_OUTPUT.txt   versions used and recorded output
LICENSE                MIT licence
CITATION.cff           how to cite, with the release version
MANIFEST.sha256        SHA-256 hash of every file of the release
lean/                  Lean 4 project, with a table from each result to its formal statement
figures/               images and animations used in this README
```

## Reproduce

**Exact checks** (`verify.py` needs only the Python 3 standard library and takes about ten seconds; `symbolic_checks.py` needs SymPy):

```bash
python code/verify.py
python code/symbolic_checks.py
```

The recorded output of all scripts is in [`code/EXPECTED_OUTPUT.txt`](code/EXPECTED_OUTPUT.txt). It was produced with Python 3.13.3, NumPy 2.2.6, Matplotlib 3.10.3 and SymPy 1.14.0 ([`code/requirements.txt`](code/requirements.txt)).

**Numerical diagnostics** (NumPy; about five minutes). The script solves again every linear system behind Table 3 and Figure 2(a) of the paper and prints the largest backward residual and condition number for each set of systems. These are diagnostics of double-precision computations, not proofs:

```bash
cd code && python numerical_reliability.py
```

**Figures and animations** (NumPy, Matplotlib, and Pillow for the GIFs; the figure script rewrites the images shown above and also writes the PDF versions used in the paper to a folder `paper/`, which is not tracked here):

```bash
cd code && python make_figures.py && python make_animations.py
```

**Lean proofs** (Lean 4.36.0-rc2 through [elan](https://github.com/leanprover/elan); the first build downloads Mathlib's prebuilt cache, a few GB):

```bash
cd lean
lake exe cache get
lake build
```

`bash clean_build.sh` does the same from a clean project state and writes the complete log, with the hash of every source file, to `BUILD_LOG.txt`. Do not run `lake clean`: it also deletes Mathlib's prebuilt files, and the next build then recompiles Mathlib from source.

A successful build prints, for each theorem, that it depends only on `[propext, Classical.choice, Quot.sound]`.

## Checking a download

In an unpacked copy of the release archive:

```bash
sha256sum -c MANIFEST.sha256
```

The hashes are those of the files as stored in the repository, with LF line endings. A Git checkout on Windows that converts line endings will not match; the file `.gitattributes` of this repository prevents that conversion.

## Licence

The code and the Lean files are released under the [MIT licence](LICENSE).

## Use of AI

Claude Code (Anthropic) was used under the authors' direction to assist with the literature search, with developing and writing the mathematical proofs, with preparing the verification code and the Lean 4 formalisation, and with revising the exposition. ChatGPT and OpenAI Codex (OpenAI) provided additional assistance with examining the mathematical arguments, identifying corrections and possible extensions, and developing independent numerical checks. The authors critically reviewed all incorporated AI-assisted material and take full responsibility for the accuracy, originality and conclusions of the work.

## Citation

```bibtex
@misc{deep2026critical,
  author = {Akash Deep and Svetlozar T. Rachev},
  title  = {The critical transaction cost in market impact games: a proof for convex decay kernels, and counterexamples},
  year   = {2026},
  note   = {Draft},
  url    = {https://github.com/akashdeepo/market-impact-critical-cost}
}
```

## References

- A. Schied and T. Zhang, *A market impact game under transient price impact*, Math. Oper. Res. 44 (2019). [arXiv:1305.4013](https://arxiv.org/abs/1305.4013)
- X. Luo and A. Schied, *Nash equilibrium for risk-averse investors in a market impact game with transient price impact*, Market Microstructure and Liquidity 5 (2019). [arXiv:1807.03813](https://arxiv.org/abs/1807.03813)
- A. Alfonsi, A. Schied and A. Slynko, *Order book resilience, price manipulation, and the positive portfolio problem*, SIAM J. Financial Math. 3 (2012).
- R. B. Bapat, S. J. Kirkland and M. Neumann, *On distance matrices and Laplacians*, Linear Algebra Appl. 401 (2005).
- T. Schöneborn, *Trade execution in illiquid markets*, doctoral dissertation, TU Berlin (2008).
