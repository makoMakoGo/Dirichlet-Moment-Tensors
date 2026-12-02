<div align="center">

# On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors

**English** | **[简体中文](README_zh.md)**

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-2563EB?logo=lean&logoColor=white)](lean/) [![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-0D9488)](lean/lakefile.toml) [![Proof Status](https://img.shields.io/badge/Formal_Proofs-0_sorry-16A34A)](lean/README.md) [![Verification](https://img.shields.io/badge/Python_Checks-Deterministic-F59E0B)](scripts/verify.py)

<br/>

<img src="assets/banner.png" alt="Geometric duality between simplex Morse structure at odd orders and heavy-vertex bifurcation at even orders" width="92%"/>

*Conceptual illustration: universal simplex-locked Morse structure at odd orders (left) versus heavy-vertex basin inversion and nonvertex ridge bifurcation at even orders (right).*

</div>

---

## Overview

This repository contains the LaTeX manuscript, deterministic symbolic/numerical verification suite, and complete **Lean 4 + Mathlib (`v4.36.0`)** formalization for *On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors*.

We determine the real Z-eigenstructure and global spherical Morse landscape of unmodified population central moment tensors $`\mathcal{D}_m = \mathbb{E}[X^{\otimes m}]`$ of centered, whitened affine Dirichlet distributions $`\operatorname{Dir}(\alpha)`$ for **arbitrary asymmetric parameters** $`\alpha \in \mathbb{R}_{>0}^n`$ and **all orders** $`m \ge 3`$. This unifies and extends third-order uniform-simplex recovery (Anderson, Goyal & Rademacher, COLT 2013) and equal-weight regular simplex tensor theory (Müller, Robeva & Usevich, SIMAX 2022; Czapliński, Raasch & Steinberg, AAM 2023; Wang, 2026), resolving Conjecture 1 and the higher-order and asymmetric open problems of Wang & Zhang (2025) as consequences.

---

## Visual Summary: The Parity Dichotomy

![Spherical Moment Landscapes on S^2](assets/3d_spherical_landscapes.png)

> **Figure 1 — True 3D spherical landscapes $`f_m(v) = \mathbb{E}[(v^\top X)^m]`$ on $`S^2`$ ($`n = 4`$, $`\alpha = (4, 4, 1.5, 1.5)`$).**
> - **(a)** At odd order $`m = 3`$, the critical set consists of $`2^4 - 2 = 14`$ nondegenerate bipartition points ($`4`$ vertex strict local maxima, $`6`$ strict saddles, $`4`$ antipodal strict local minima).
> - **(b)** At even order $`m = 4`$, the two heavy vertices ($`p_1 = p_2 = 4/11 > 1/3`$) invert into strict local minima while a nonvertex three-level strict local maximum bifurcates between them ($`26`$ oriented critical points / $`13`$ eigenlines).
> - **(c)** At odd order $`m = 5`$, cross-moments enter $`f_5`$, yet the critical set and Morse indices snap back identically to the $`14`$ bipartition directions of $`m = 3`$.

![Even-Order Phase Diagrams and Landscape Transitions](assets/phase_diagrams.png)

> **Figure 2 — Weight- and concentration-driven phase transitions at even orders.**
> - **(a)** Exact $`m = 4`$ strict local-maximum count $`N_{\max}^{(4)} = n - k + \binom{k}{2}`$ ($`k = \lvert\{i : p_i > 1/3\}\rvert`$) across the $`n = 4`$ simplex slice $`p_3 = p_4 = (1 - p_1 - p_2)/2`$, partitioned by the critical hyperplanes $`p_i = 1/3`$.
> - **(b)** Profiles along a weighted great circle for $`p = (2/5, 2/5, 1/5)`$: odd orders $`m \in \{3, 5\}`$ share the vertex extrema, whereas $`m = 4`$ splits the heavy vertices and creates nonvertex maxima at $`\theta = \pi/2, 3\pi/2`$.
> - **(c)** Order-six singleton curvature phase diagram $`D_6(P, A) = 0`$: at fixed relative weight $`P = 19/50`$, increasing total concentration $`A = \sum_i \alpha_i`$ across $`A_* = 1180/589`$ converts vertex $`v_{\{i\}}`$ from a strict local minimum into a strict local maximum.

---

## Summary of Main Results

| Regime | Order & Parameters | Critical Set / Eigenpair Count | Optimization Landscape & Key Phenomena |
| :--- | :--- | :--- | :--- |
| **Symmetric Power-Sum Reduction** | $`m \in \{5, 6\}`$, $`\alpha_i = \alpha > 0`$ | Functional reduction holds **iff $`n < m`$** | Elementary symmetric terms $`e_5, e_6`$ vanish for $`n < m`$ and break power-sum proportionality/affinity for $`n \ge m`$ (Prop. 2.3). |
| **All Odd Orders** | Odd $`m \ge 3`$, any $`\alpha \in \mathbb{R}_{>0}^n`$ | Exactly $`2^n - 2`$ oriented points ($`2^{n-1} - 1`$ lines) | Globally Morse with inertia $`(\lvert S \rvert - 1, n - \lvert S \rvert - 1, 0)`$; $`n`$ strict local maxima always recover barycentric coordinates; heavy $`p_i > 1/2`$ flips $`\lambda_3(\{i\}) < 0`$ (Thms. 3.2, 3.5; Cors. 3.3, 3.6, 3.7). |
| **General Even Orders** | Even $`m \ge 4`$, any $`\alpha \in \mathbb{R}_{>0}^n`$ | Stationary points have **$`2`$ or $`3`$** coordinate levels | $`g_t'''(s) > 0`$ rules out $`\ge 4`$ levels; every two-level vector $`t^S`$ remains stationary at all even orders (Thm. 4.1). |
| **Fourth Order** | $`m = 4`$, generic $`\sum_{i\in S} p_i \neq 1/3`$ | $`(3^{n-1} - 1)/2`$ lines ($`3^{n-1} - 1`$ unit vectors) | Exhaustive $`2`$- and $`3`$-block classification; critical circles on $`P = Q = R = 1/3`$; exactly $`n - k + \binom{k}{2}`$ strict local-maximum lines (Thms. 4.2, 4.4; Cors. 4.3, 4.5). |
| **Sixth Order** | $`m = 6`$, any $`\alpha \in \mathbb{R}_{>0}^n`$ | Jointly governed by $`(p, A)`$ | Explicit vertex curvature $`D_6(P, A)`$ changes sign with $`A`$ alone at fixed $`p`$ (e.g., $`P = 19/50`$, $`A_* = 1180/589`$; Prop. 4.7). |

---

## Formal Verification in Lean 4 (`0 sorry`)

All main algebraic, variational, and spectral theorems in Sections 2–4 are machine-checked in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)** under [`lean/`](lean/). Every theorem compiles with **zero `sorry`** and depends solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Lean Module | Paper Coverage | Highlighted Verified Theorems |
| :--- | :--- | :--- |
| [`Model.lean`](lean/DirichletMomentTensors/Model.lean) | Sec. 2.1–2.3, Cor. 3.3 | Isometric weighted-simplex basis (`Lemma 2.1`), all-order cumulant-moment recurrence, sphere identities $`M_1,\dots,M_6`$, $`\lambda_3(S)`$ formula |
| [`Thresholds.lean`](lean/DirichletMomentTensors/Thresholds.lean) | Sec. 2.4 | All-order Newton identities, sharp iff dimension thresholds at $`m=5`$ ($`n \in \{3,4\}`$) and $`m=6`$ ($`n \in \{3,4,5\}`$), exact rational ratios $`1/315`$ vs. $`101/32130`$ |
| [`OddOrder.lean`](lean/DirichletMomentTensors/OddOrder.lean) | Sec. 3.1–3.5, Sec. 4.1 | Size-bias partial derivative (`Lemma 3.1`), Gamma-integral positivity $`g_t'' > 0`$ & $`g_t''' > 0`$, odd-order classification (`Thm. 3.2`), exact Hessian inertia (`Thm. 3.5`), even-order $`\{2,3\}`$-level bound (`Thm. 4.1`) |
| [`EvenOrder.lean`](lean/DirichletMomentTensors/EvenOrder.lean) | Sec. 4.2–4.5 | Exhaustive $`m=4`$ representation (`Thm. 4.2`), $`(3^{n-1}-1)/2`$ line count (`Cor. 4.3`), $`m=4`$ inertia & maxima count $`n - k + \binom{k}{2}`$ (`Thm. 4.4`, `Cor. 4.5`), $`m=6`$ vertex transition (`Prop. 4.7`) |

See [**`lean/README.md`**](lean/README.md) for the complete statement-by-statement crosswalk between manuscript labels and Lean 4 declarations.

---

## Repository Structure

```text
Dirichlet_Moment_Tensors/
├── README.md                        # English overview & reproduction guide
├── README_zh.md                     # Chinese overview & reproduction guide (简体中文)
├── assets/                          # Hero banner & 300-DPI visual summary figures
│   ├── banner.png
│   ├── 3d_spherical_landscapes.png
│   └── phase_diagrams.png
├── latex/
│   ├── main.tex                     # Self-contained LaTeX manuscript (inline bibliography)
│   └── figures/
│       └── landscapes.pdf           # Vector figure included in the manuscript
├── lean/                            # Lean 4 + Mathlib (v4.36.0) formalization (0 sorry)
│   ├── README.md                    # Theorem-to-Lean declaration crosswalk
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── lake-manifest.json
│   ├── DirichletMomentTensors.lean
│   └── DirichletMomentTensors/
│       ├── Model.lean
│       ├── Thresholds.lean
│       ├── OddOrder.lean
│       └── EvenOrder.lean
├── scripts/
│   ├── verify.py                    # Independent multinomial numerical/symbolic checks & paper plot
│   └── make_readme_figures.py       # Reproducible generator for assets/*.png
└── docs/
    └── README.original.txt          # Provenance & pre-submission checklist
```

---

## Quick Start & Reproducibility

### 1. Build the Lean 4 Formalization
Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
cd lean
lake exe cache get   # Download precompiled Mathlib .olean cache (first run only)
lake build
```

### 2. Run Numerical & Symbolic Verification
Requires Python 3 with `numpy`, `scipy`, `sympy`, `mpmath`, and `matplotlib`:

```bash
python scripts/verify.py
python scripts/make_readme_figures.py
```

`scripts/verify.py` evaluates population moments directly from their multinomial expansion—independently of Lemmas 3.1 and 3.4—checking all 344 oriented odd-order critical points, 114 generic fourth-order eigenlines, the degenerate uniform circle, symbolic fifth/sixth-order Newton reductions, and the sixth-order concentration threshold $`A_* = 1180/589`$.

### 3. Compile the Manuscript PDF
`latex/main.tex` is self-contained and compiles cleanly with `pdflatex` (no BibTeX required):

```bash
cd latex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
