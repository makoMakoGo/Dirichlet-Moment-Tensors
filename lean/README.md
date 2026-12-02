# Lean 4 Formalization of *Dirichlet Moment Tensors*

This directory contains a complete, self-contained **Lean 4 + Mathlib (`v4.36.0`)** formalization of the main theorem chain of:

> *On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors*

Every main lemma, proposition, theorem, corollary, and counterexample identity in Sections 2–4 of the paper is machine-checked with **zero `sorry`** and **zero custom axioms** (depending solely on standard Lean foundations `propext`, `Classical.choice`, and `Quot.sound`).

---

## Module Structure

| File | Paper Scope | Core Formalized Contents |
| :--- | :--- | :--- |
| `DirichletMomentTensors/Model.lean` | Sec. 2.1–2.3, Cor. 3.3 | `SimplexWeights`, `DirichletParams`, weighted inner product $\langle \cdot, \cdot \rangle_p$, spherical manifold $\mathcal{M}_p$, tangent space $T_t\mathcal{M}_p$, **Lemma 2.1** (`WeightedSimplexBasis` isometry & left/right inverses), rising factorials $(a)_k$, all-order moment recurrence `rawMomentSeq` (`(2.11)`), exact sphere identities $M_1,\dots,M_6$ (`(2.12)`–`(2.15)`), two-level vectors $t^S$ (`(3.6)`), count $2^n - 2$, and third-moment eigenvalue $\lambda_3(S)$ (`(3.11)`). |
| `DirichletMomentTensors/Thresholds.lean` | Sec. 2.4 | Elementary symmetric polynomials $e_k$, power sums $s_k$, all-order Newton's identities (`newton_identity`), sphere reductions $e_2,\dots,e_6$ on $\mathcal{S}_n$, **Proposition 2.3** identities (`(2.16)`–`(2.17)`) and sharp iff dimension thresholds ($n \in \{3,4\}$ at $m=5$; $n \in \{3,4,5\}$ at $m=6$), exact rational counterexample ratios $1/315$ vs. $101/32130$, and $m=7, n=4$ non-proportionality. |
| `DirichletMomentTensors/OddOrder.lean` | Sec. 3.1–3.5, Sec. 4.1 | Binomial convolution & cumulant-recurrence uniqueness, Chu–Vandermonde identity, **Corollary 3.3 (`(3.10)`)**, **Lemma 3.1** (partial derivative $\partial_i F_m(t) = p_i g_t(t_i)$ and Euler KKT multiplier $\ell = m F_m(t)$), strict convexity $g_t''(s) > 0$ (`(3.8)`) and $g_t'''(s) > 0$ via `Real.Gamma_eq_integral`, **Theorem 3.2** (exhaustive $2^n - 2$ odd-order classification), **Lemma 3.4** (within-block directional derivative and constrained Hessian `(3.12)`), **Theorem 3.5** ($d_- < 0 < d_+$ and complete Morse inertia), **Corollary 3.6**, **Corollary 3.7**, and **Theorem 4.1** (even-order $\{2,3\}$-level bound). |
| `DirichletMomentTensors/EvenOrder.lean` | Sec. 4.2–4.5 | Normalized quartic objective $J(t)$, depressed cubic Vieta structure, **Theorem 4.2** (two-level, non-uniform three-block $(Q-R, R-P, P-Q)$ pairs, and $P=Q=R=1/3$ critical circles), **Corollary 4.3** (generic line count $(3^{n-1}-1)/2$), **Theorem 4.4** (exact two-level eigenvalues `(4.7)` and three-level curvature dichotomy `(4.9)`–`(4.10)`), **Corollary 4.5** ($(n-k)+\binom{k}{2}$ strict local maxima), **Example 4.6** ($p=(2/5,2/5,1/5)$ nonvertex maximum), and **Proposition 4.7** (sixth-order singleton curvature $D_6(P,A)$ `(4.13)` and sign transition at $P=19/50, A_*=1180/589$). |

---

## Paper-to-Lean Theorem Crosswalk

| Paper Statement | Lean Declaration | Module |
| :--- | :--- | :--- |
| **Lemma 2.1** (Weighted simplex basis & spherical isometry) | `WeightedSimplexBasis.isometry_weightedInner`, `left_inv_BD`, `right_inv_BD`, `unit_sphere_iff_weightedSphere` | `Model.lean` |
| **Eqs. (2.12)–(2.15)** (Population moments $M_1,\dots,M_6$ on $\mathcal{M}_p$) | `rawMoment_formulas_on_sphere` | `Model.lean` |
| **Proposition 2.3, Eqs. (2.16)–(2.17)** (Symmetric $m=5,6$ decomposition) | `symMoment_five_six_identities` | `Thresholds.lean` |
| **Proposition 2.3(a)** ($m=5$ proportionality $\iff n \in \{3,4\}$) | `prop_2_3_fifth_iff`, `exact_fifth_moment_ratios_alpha_one` | `Thresholds.lean` |
| **Proposition 2.3(b)** ($m=6$ affine power-sum form $\iff n \in \{3,4,5\}$) | `prop_2_3_sixth_iff` | `Thresholds.lean` |
| **Lemma 3.1** (Size-bias derivative & KKT multiplier $\ell = m F_m(t)$) | `lemma_3_1_partial_deriv`, `lemma_3_1_multiplier_eq` | `OddOrder.lean` |
| **Eq. (3.8)** ($g_t''(s) > 0$ on $\mathbb{R}$ for odd $m \ge 3, t \in \mathcal{M}_p$) | `sizeBiasPoly_deriv2_pos` | `OddOrder.lean` |
| **Theorem 3.2** (Odd-order Z-eigenpair classification, all odd $m \ge 3$) | `odd_order_stationary_iff_twoLevel` | `OddOrder.lean` |
| **Corollary 3.3** ($2^n - 2$ count, Beta formula `(3.10)`, and $\lambda_3(S)$ `(3.11)`) | `card_properNonempty_finsets`, `twoLevel_rawMoment_beta_formula`, `lambda3_twoLevel_formula` | `Model.lean`, `OddOrder.lean` |
| **Lemma 3.4** (Within-block invariance & gradient variation `(3.12)`) | `hasDerivAt_withinBlock_rawMoment`, `lemma_3_4_withinBlock_gradient_deriv` | `OddOrder.lean` |
| **Theorem 3.5** ($d_- < 0 < d_+$ & exact Morse maxima/minima/saddles) | `odd_order_hessian_spectrum_and_inertia` | `OddOrder.lean` |
| **Corollary 3.6** (Critical-set equivalence with weighted odd power sums) | `odd_powerSum_stationary_iff_momentStationary` | `OddOrder.lean` |
| **Corollary 3.7** (Barycentric recovery & heavy-vertex $\lambda_3(\{i\}) < 0$) | `singleton_frame_and_heavy_asymmetry` | `OddOrder.lean` |
| **Theorem 4.1** (Even-order $g_t'''(s) > 0$ & $\{2,3\}$-level bound, all even $m \ge 4$) | `sizeBiasPoly_deriv3_pos`, `even_order_at_most_three_levels` | `OddOrder.lean` |
| **Theorem 4.2** (Exhaustive fourth-order partition representation) | `twoLevel_isQuarticStationary`, `threeBlock_zero_sum_isQuarticStationary`, `quartic_three_level_structure` | `EvenOrder.lean` |
| **Corollary 4.3** (Generic fourth-order eigenline count $(3^{n-1}-1)/2$) | `generic_fourth_order_count` | `EvenOrder.lean` |
| **Theorem 4.4** (Generic fourth-order two-level & three-level Hessian signs) | `quartic_twoLevel_hessian_coeffs`, `quartic_twoLevel_hessian_decomp`, `quartic_threeLevel_hessian_signs` | `EvenOrder.lean` |
| **Corollary 4.5** ($(n-k)+\binom{k}{2}$ strict fourth-order maxima count) | `fourth_order_maxima_count` | `EvenOrder.lean` |
| **Example 4.6** (Nonvertex fourth-order local maximum at $p=(2/5,2/5,1/5)$) | `example_4_6_bifurcation` | `EvenOrder.lean` |
| **Proposition 4.7** (Sixth-order singleton curvature $D_6(P,A)$ & $A_* = 1180/589$) | `prop_4_7_sixth_singleton_hessian`, `prop_4_7_sign_transition` | `EvenOrder.lean` |

---

## Reproducing the Build

Toolchain: `leanprover/lean4:v4.36.0` (with Mathlib `v4.36.0`).

```powershell
$env:ELAN_HOME = 'C:\Roooots\elan'
$env:PATH = "C:\Roooots\elan\bin;$env:PATH"
Set-Location 'D:\My PHD\tensor\Dirichlet_Moment_Tensors\lean'
lake exe cache get   # Only needed once if .lake/packages/mathlib cache is absent
lake build
```
