import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Whitened Dirichlet Geometry and All-Order Moment Identities (Section 2.1–2.3 & Corollary 3.3)

This module formalizes:
* Positive Dirichlet parameters `DirichletParams n`, relative weights `SimplexWeights n`,
  weighted inner product `⟨u, v⟩_p`, and weighted sphere `ℳ_p` (`WeightedSphere`);
* **Lemma 2.1 (`WeightedSimplexFrame`)**: `Bp = 0`, `B D Bᵀ = I_d`, `Bᵀ B = D⁻¹ - 11ᵀ`, and the
  isometric isomorphism between Euclidean `ℝ^d` and the weighted mean-zero hyperplane;
* Rising factorials `(a)_k` and the all-order moment sequence
  `M_m(t) = (A)_m E[(tᵀ C)^m] = E[W_t^m]` extracted from the MGF `(2.11)`;
* Exact closed-form expressions `(2.12)–(2.15)` for `M_3, M_4, M_5, M_6` on `ℳ_p`;
* Two-level bipartition vectors `t^S ∈ ℳ_p` (`(3.6)`), distinctness across all `2^n - 2`
  nonempty proper subsets `S ⊂ [n]`, and **Corollary 3.3** (`(3.11)` third-moment eigenvalues).
-/

open scoped BigOperators Matrix

namespace DirichletMomentTensors

/-- Strictly positive simplex weights `p ∈ ℝ_{>0}^n` summing to `1`. -/
structure SimplexWeights (n : ℕ) where
  p : Fin n → ℝ
  hp : ∀ i, 0 < p i
  hsum : ∑ i, p i = 1

/-- Strictly positive Dirichlet concentration vector `α ∈ ℝ_{>0}^n`. -/
structure DirichletParams (n : ℕ) where
  α : Fin n → ℝ
  hα : ∀ i, 0 < α i

namespace DirichletParams

/-- Total concentration `A = ∑_{i=1}^n α_i`. -/
def A {n : ℕ} (d : DirichletParams n) : ℝ :=
  ∑ i, d.α i

lemma A_pos {n : ℕ} [NeZero n] (d : DirichletParams n) : 0 < d.A := by
  unfold A
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  exact Finset.sum_pos (fun i _ => d.hα i) ⟨i0, Finset.mem_univ i0⟩

/-- Relative weight vector `p_i = α_i / A` induced by `α`. -/
noncomputable def toWeights {n : ℕ} [NeZero n] (d : DirichletParams n) : SimplexWeights n where
  p := fun i => d.α i / d.A
  hp := fun i => div_pos (d.hα i) d.A_pos
  hsum := by
    simp only [← Finset.sum_div]
    exact div_self d.A_pos.ne'

lemma α_eq_A_mul_p {n : ℕ} [NeZero n] (d : DirichletParams n) (i : Fin n) :
    d.α i = d.A * d.toWeights.p i := by
  simp [toWeights, mul_div_cancel₀ _ d.A_pos.ne']

end DirichletParams

/-- Weighted inner product `⟨u, v⟩_p = ∑_{i=1}^n p_i u_i v_i`. -/
def weightedInner {n : ℕ} (w : SimplexWeights n) (u v : Fin n → ℝ) : ℝ :=
  ∑ i, w.p i * u i * v i

/-- Squared weighted norm `‖u‖_p^2 = ⟨u, u⟩_p`. -/
def weightedNormSq {n : ℕ} (w : SimplexWeights n) (u : Fin n → ℝ) : ℝ :=
  weightedInner w u u

/-- Weighted `k`-th power sum `μ_k(t) = ∑_{i=1}^n p_i t_i^k`. -/
def weightedMu {n : ℕ} (w : SimplexWeights n) (k : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ i, w.p i * (t i) ^ k

/-- The weighted unit sphere `ℳ_p = {t ∈ ℝ^n : ⟨t, 1⟩_p = 0, ‖t‖_p^2 = 1}` (`Equation (2.8)`). -/
def WeightedSphere {n : ℕ} (w : SimplexWeights n) : Set (Fin n → ℝ) :=
  {t | weightedInner w t (fun _ => 1) = 0 ∧ weightedNormSq w t = 1}

/-- Tangent space `T_t ℳ_p = {h ∈ ℝ^n : ⟨h, 1⟩_p = 0, ⟨h, t⟩_p = 0}`. -/
def TangentSpaceMp {n : ℕ} (w : SimplexWeights n) (t : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {h | weightedInner w h (fun _ => 1) = 0 ∧ weightedInner w h t = 0}

lemma weightedInner_comm {n : ℕ} (w : SimplexWeights n) (u v : Fin n → ℝ) :
    weightedInner w u v = weightedInner w v u := by
  unfold weightedInner
  apply Finset.sum_congr rfl
  intro i _; ring

lemma weightedNormSq_nonneg {n : ℕ} (w : SimplexWeights n) (u : Fin n → ℝ) :
    0 ≤ weightedNormSq w u := by
  unfold weightedNormSq weightedInner
  apply Finset.sum_nonneg
  intro i _
  have := (w.hp i).le
  nlinarith [sq_nonneg (u i)]

lemma weightedNormSq_eq_zero_iff {n : ℕ} (w : SimplexWeights n) (u : Fin n → ℝ) :
    weightedNormSq w u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold weightedNormSq weightedInner at h
    have hall : ∀ i ∈ Finset.univ, w.p i * u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
        have := (w.hp i).le; nlinarith [sq_nonneg (u i)])).mp h
    ext i
    have hi := hall i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hpu | hu0
    · exact (mul_eq_zero.mp hpu).resolve_left (w.hp i).ne'
    · exact hu0
  · rintro rfl
    simp [weightedNormSq, weightedInner]

lemma weightedMu_on_sphere {n : ℕ} (w : SimplexWeights n) {t : Fin n → ℝ}
    (ht : t ∈ WeightedSphere w) :
    weightedMu w 0 t = 1 ∧ weightedMu w 1 t = 0 ∧ weightedMu w 2 t = 1 := by
  rcases ht with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [weightedMu, w.hsum]
  · simpa [weightedMu, weightedInner] using h1
  · unfold weightedMu
    unfold weightedNormSq weightedInner at h2
    convert h2 using 2 with i
    ring

/-- No point on `ℳ_p` can have all coordinates equal. -/
lemma not_const_of_mem_weightedSphere {n : ℕ} (w : SimplexWeights n) {t : Fin n → ℝ}
    (ht : t ∈ WeightedSphere w) (c : ℝ) : ¬ ∀ i, t i = c := by
  intro hconst
  rcases ht with ⟨h1, h2⟩
  have hc0 : c = 0 := by
    unfold weightedInner at h1
    have : (∑ i, w.p i * c * 1) = 0 := by simpa [hconst] using h1
    have hsum : (∑ i, w.p i) * c = 0 := by
      calc (∑ i, w.p i) * c = ∑ i, w.p i * c * 1 := by rw [Finset.sum_mul]; simp
      _ = 0 := this
    rw [w.hsum, one_mul] at hsum
    exact hsum
  unfold weightedNormSq weightedInner at h2
  simp [hconst, hc0] at h2

/-! ### Subsection 2.1: Lemma 2.1 (Weighted simplex frame and isometric isomorphism) -/

/-- Square-root weight vector `r = (√p_1, ..., √p_n)ᵀ`. -/
noncomputable def sqrtWeightVec {n : ℕ} (w : SimplexWeights n) : Fin n → ℝ :=
  fun i => Real.sqrt (w.p i)

/-- Orthonormal basis `Q ∈ ℝ^{d × n}` spanning `r^⊥` (`d = n - 1`). -/
structure WeightedSimplexBasis (d n : ℕ) (w : SimplexWeights n) where
  Q : Matrix (Fin d) (Fin n) ℝ
  Q_ortho_r : Q *ᵥ sqrtWeightVec w = 0
  Q_row_ortho : Q * Qᵀ = 1
  Q_proj_compl : Qᵀ * Q = 1 - Matrix.vecMulVec (sqrtWeightVec w) (sqrtWeightVec w)

namespace WeightedSimplexBasis

/-- Weighted simplex frame matrix `B = Q D^{-1/2}` (`Equation (2.3)`). -/
noncomputable def B {d n : ℕ} {w : SimplexWeights n} (F : WeightedSimplexBasis d n w) :
    Matrix (Fin d) (Fin n) ℝ :=
  F.Q * Matrix.diagonal (fun i => (Real.sqrt (w.p i))⁻¹)

/-- **Lemma 2.1 (`Bp = 0`)**: Weighted barycenter of the frame columns vanishes. -/
theorem B_mulVec_p {d n : ℕ} {w : SimplexWeights n} (F : WeightedSimplexBasis d n w) :
    F.B *ᵥ w.p = 0 := by
  unfold B
  rw [← Matrix.mulVec_mulVec]
  suffices Matrix.diagonal (fun i => (Real.sqrt (w.p i))⁻¹) *ᵥ w.p = sqrtWeightVec w by
    rw [this, F.Q_ortho_r]
  ext i
  simp only [Matrix.mulVec_diagonal, sqrtWeightVec]
  have hp_pos : 0 < w.p i := w.hp i
  have hsq : Real.sqrt (w.p i) * Real.sqrt (w.p i) = w.p i := Real.mul_self_sqrt hp_pos.le
  have hs_ne : Real.sqrt (w.p i) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  field_simp [hs_ne]
  linarith

/-- **Lemma 2.1 (`B D Bᵀ = I_d`)**: Whitened covariance identity. -/
theorem B_gram_weighted {d n : ℕ} {w : SimplexWeights n} (F : WeightedSimplexBasis d n w) :
    F.B * Matrix.diagonal w.p * F.Bᵀ = 1 := by
  unfold B
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (Real.sqrt (w.p i))⁻¹)
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hdiag : S * Matrix.diagonal w.p * S = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [S, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hp_pos : 0 < w.p i := w.hp i
      have hsq : Real.sqrt (w.p i) * Real.sqrt (w.p i) = w.p i := Real.mul_self_sqrt hp_pos.le
      have hs_ne : Real.sqrt (w.p i) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      field_simp [hs_ne]
      linarith
    · simp [S, Matrix.diagonal_mul_diagonal, hij]
  have hassoc : F.Q * S * Matrix.diagonal w.p * (S * F.Qᵀ) =
      F.Q * (S * Matrix.diagonal w.p * S) * F.Qᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hdiag, Matrix.mul_one, F.Q_row_ortho]

/-- **Lemma 2.1 (`Bᵀ B = D⁻¹ - 11ᵀ` & Equation `(2.5)`)**: Pairwise frame inner products. -/
theorem B_transpose_mul_B {d n : ℕ} {w : SimplexWeights n} (F : WeightedSimplexBasis d n w)
    (i j : Fin n) :
    (F.Bᵀ * F.B) i j = (if i = j then (w.p i)⁻¹ else 0) - 1 := by
  unfold B
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hmid :
      Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹) * F.Qᵀ *
        (F.Q * Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹)) =
      Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹) * (F.Qᵀ * F.Q) *
        Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹) := by
    simp [Matrix.mul_assoc]
  rw [hmid, F.Q_proj_compl]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, Matrix.sub_apply]
  have hvec :
      (Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹) *
        Matrix.vecMulVec (sqrtWeightVec w) (sqrtWeightVec w) *
        Matrix.diagonal (fun k => (Real.sqrt (w.p k))⁻¹)) i j = 1 := by
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply, sqrtWeightVec]
    have hi_ne : Real.sqrt (w.p i) ≠ 0 := (Real.sqrt_pos.mpr (w.hp i)).ne'
    have hj_ne : Real.sqrt (w.p j) ≠ 0 := (Real.sqrt_pos.mpr (w.hp j)).ne'
    field_simp [hi_ne, hj_ne]
  rw [hvec]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    have hp_pos : 0 < w.p i := w.hp i
    have hsq : Real.sqrt (w.p i) * Real.sqrt (w.p i) = w.p i := Real.mul_self_sqrt hp_pos.le
    have hs_ne : Real.sqrt (w.p i) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    field_simp [hs_ne]
    linarith
  · simp [hij]

/-- **Lemma 2.1 (Isometry)**: `v ↦ Bᵀ v` preserves inner products from `ℝ^d` to `(ℝ^n, ⟨·, ·⟩_p)`. -/
theorem isometry_weightedInner {d n : ℕ} {w : SimplexWeights n}
    (F : WeightedSimplexBasis d n w) (u v : Fin d → ℝ) :
    weightedInner w (F.Bᵀ *ᵥ u) (F.Bᵀ *ᵥ v) = dotProduct u v := by
  have h1 : weightedInner w (F.Bᵀ *ᵥ u) (F.Bᵀ *ᵥ v) =
      dotProduct u ((F.B * Matrix.diagonal w.p * F.Bᵀ) *ᵥ v) := by
    unfold weightedInner
    have hrhs : (F.B * Matrix.diagonal w.p * F.Bᵀ) =
        Matrix.of (fun a b => ∑ i : Fin n, F.B a i * w.p i * F.B b i) := by
      ext a b
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hrhs]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply]
    calc
      ∑ i : Fin n, w.p i * (∑ a : Fin d, F.B a i * u a) * (∑ b : Fin d, F.B b i * v b)
          = ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, u a * (F.B a i * w.p i * F.B b i * v b) := by
            apply Finset.sum_congr rfl
            intro i _
            have hleft : w.p i * (∑ a : Fin d, F.B a i * u a) =
                ∑ a : Fin d, w.p i * (F.B a i * u a) := Finset.mul_sum _ _ _
            rw [hleft, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _; ring
      _ = ∑ a : Fin d, u a * ∑ b : Fin d, (∑ i : Fin n, F.B a i * w.p i * F.B b i) * v b := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, F.B_gram_weighted, Matrix.one_mulVec]

/-- **Lemma 2.1**: Image of `v ↦ Bᵀ v` lies in the weighted mean-zero hyperplane `⟨t, 1⟩_p = 0`. -/
theorem image_mean_zero {d n : ℕ} {w : SimplexWeights n}
    (F : WeightedSimplexBasis d n w) (v : Fin d → ℝ) :
    weightedInner w (F.Bᵀ *ᵥ v) (fun _ => 1) = 0 := by
  unfold weightedInner
  have h : ∑ i : Fin n, w.p i * (F.Bᵀ *ᵥ v) i * 1 = dotProduct v (F.B *ᵥ w.p) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_one]
    calc
      ∑ i : Fin n, w.p i * ∑ a : Fin d, F.B a i * v a
          = ∑ i : Fin n, ∑ a : Fin d, v a * (F.B a i * w.p i) := by
            apply Finset.sum_congr rfl
            intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = ∑ a : Fin d, v a * ∑ i : Fin n, F.B a i * w.p i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _; rw [← Finset.mul_sum]
  rw [h, F.B_mulVec_p, dotProduct_zero]

/-- **Lemma 2.1 (Left inverse)**: `(B D) (Bᵀ v) = v`. -/
theorem left_inv_BD {d n : ℕ} {w : SimplexWeights n}
    (F : WeightedSimplexBasis d n w) (v : Fin d → ℝ) :
    (F.B * Matrix.diagonal w.p) *ᵥ (F.Bᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, F.B_gram_weighted, Matrix.one_mulVec]

/-- **Lemma 2.1 (Right inverse on `{t : ⟨t, 1⟩_p = 0}`)**: `Bᵀ (B D t) = t`. -/
theorem right_inv_BD {d n : ℕ} {w : SimplexWeights n}
    (F : WeightedSimplexBasis d n w) {t : Fin n → ℝ}
    (ht : weightedInner w t (fun _ => 1) = 0) :
    F.Bᵀ *ᵥ ((F.B * Matrix.diagonal w.p) *ᵥ t) = t := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  set M := F.Bᵀ * F.B
  ext i
  have hmul : ((M * Matrix.diagonal w.p) *ᵥ t) i = ∑ j : Fin n, M i j * w.p j * t j := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  rw [hmul]
  have hbtb : ∀ j, M i j * w.p j = (if i = j then 1 else 0) - w.p j := by
    intro j
    dsimp only [M]
    rw [F.B_transpose_mul_B i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [(w.hp i).ne']
    · simp [hij]
  calc
    ∑ j : Fin n, M i j * w.p j * t j
        = ∑ j : Fin n, ((if i = j then 1 else 0) * t j - w.p j * t j * 1) := by
          apply Finset.sum_congr rfl
          intro j _; rw [hbtb j]; ring
    _ = (∑ j : Fin n, (if i = j then 1 else 0) * t j) - weightedInner w t (fun _ => 1) := by
          rw [Finset.sum_sub_distrib]; rfl
    _ = t i := by simp [ht]

/-- **Lemma 2.1 (Spherical isometry)**: `v ∈ S^{d-1} ↔ Bᵀ v ∈ ℳ_p`. -/
theorem unit_sphere_iff_weightedSphere {d n : ℕ} {w : SimplexWeights n}
    (F : WeightedSimplexBasis d n w) (v : Fin d → ℝ) :
    dotProduct v v = 1 ↔ (F.Bᵀ *ᵥ v) ∈ WeightedSphere w := by
  constructor
  · intro hv
    exact ⟨F.image_mean_zero v, by unfold weightedNormSq; rw [F.isometry_weightedInner, hv]⟩
  · rintro ⟨_, hnorm⟩
    unfold weightedNormSq at hnorm
    rwa [F.isometry_weightedInner] at hnorm

end WeightedSimplexBasis

/-! ### Subsection 2.3: Rising factorials and all-order moment generating recurrence -/

/-- Rising factorial `(a)_k = a (a + 1) ⋯ (a + k - 1)`. -/
def risingFact (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => risingFact a k * (a + k)

@[simp] lemma risingFact_zero (a : ℝ) : risingFact a 0 = 1 := rfl
lemma risingFact_succ (a : ℝ) (k : ℕ) : risingFact a (k + 1) = risingFact a k * (a + k) := rfl

lemma risingFact_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < risingFact a k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [risingFact_succ]
    exact mul_pos ih (by positivity)

lemma risingFact_one_eq_factorial (k : ℕ) : risingFact 1 k = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [risingFact_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Gamma size-bias shift on rising factorials: `(a)_{k+1} = a * (a + 1)_k`. -/
lemma risingFact_succ_left (a : ℝ) (k : ℕ) :
    risingFact a (k + 1) = a * risingFact (a + 1) k := by
  induction k with
  | zero => simp [risingFact]
  | succ k ih =>
    rw [risingFact_succ a (k + 1), ih, risingFact_succ (a + 1) k]
    push_cast
    ring

/-- All-order moment sequence `M_m(t) = (A)_m E[(tᵀ C)^m] = E[W_t^m]` generated by `(2.11)`. -/
def rawMomentSeq {n : ℕ} (α t : Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
        (∑ i, α i * (t i) ^ (k + 1)) * rawMomentSeq α t (m - k)

lemma sum_α_pow_eq_A_mul_mu {n : ℕ} [NeZero n] (d : DirichletParams n)
    (k : ℕ) (t : Fin n → ℝ) :
    (∑ i, d.α i * (t i) ^ k) = d.A * weightedMu d.toWeights k t := by
  unfold weightedMu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.α_eq_A_mul_p i]
  ring

/-- **Equations (2.12)–(2.15)** (plus `M_1, M_2`): Exact population moment identities on `ℳ_p`
for arbitrary positive Dirichlet parameters `α ∈ ℝ_{>0}^n`. -/
theorem rawMoment_formulas_on_sphere {n : ℕ} [NeZero n] (d : DirichletParams n)
    {t : Fin n → ℝ} (ht : t ∈ WeightedSphere d.toWeights) :
    let w := d.toWeights
    let A := d.A
    rawMomentSeq d.α t 1 = 0 ∧
    rawMomentSeq d.α t 2 = A ∧
    rawMomentSeq d.α t 3 = 2 * A * weightedMu w 3 t ∧
    rawMomentSeq d.α t 4 = 6 * A * weightedMu w 4 t + 3 * A ^ 2 ∧
    rawMomentSeq d.α t 5 = 24 * A * weightedMu w 5 t + 20 * A ^ 2 * weightedMu w 3 t ∧
    rawMomentSeq d.α t 6 =
      120 * A * weightedMu w 6 t + 90 * A ^ 2 * weightedMu w 4 t +
        40 * A ^ 2 * (weightedMu w 3 t) ^ 2 + 15 * A ^ 3 := by
  obtain ⟨_, hmu1, hmu2⟩ := weightedMu_on_sphere d.toWeights ht
  have hk : ∀ k, (∑ i, d.α i * (t i) ^ k) = d.A * weightedMu d.toWeights k t :=
    fun k => sum_α_pow_eq_A_mul_mu d k t
  have m1 : rawMomentSeq d.α t 1 = 0 := by
    simp [rawMomentSeq, hk, hmu1]
  have m2 : rawMomentSeq d.α t 2 = d.A := by
    simp [rawMomentSeq, Finset.sum_range_succ, hk, hmu1, hmu2, m1]
  have m3 : rawMomentSeq d.α t 3 = 2 * d.A * weightedMu d.toWeights 3 t := by
    simp [rawMomentSeq, Finset.sum_range_succ, hk, hmu1, hmu2, m1, m2]
    ring
  have m4 : rawMomentSeq d.α t 4 =
      6 * d.A * weightedMu d.toWeights 4 t + 3 * d.A ^ 2 := by
    simp [rawMomentSeq, Finset.sum_range_succ, hk, hmu1, hmu2, m1, m2, m3]
    norm_num; ring
  have m5 : rawMomentSeq d.α t 5 =
      24 * d.A * weightedMu d.toWeights 5 t + 20 * d.A ^ 2 * weightedMu d.toWeights 3 t := by
    simp [rawMomentSeq, Finset.sum_range_succ, Nat.choose, Nat.factorial, hk, hmu1, hmu2,
      m1, m2, m3, m4]
    ring
  have m6 : rawMomentSeq d.α t 6 =
      120 * d.A * weightedMu d.toWeights 6 t + 90 * d.A ^ 2 * weightedMu d.toWeights 4 t +
        40 * d.A ^ 2 * (weightedMu d.toWeights 3 t) ^ 2 + 15 * d.A ^ 3 := by
    simp [rawMomentSeq, Finset.sum_range_succ, Nat.choose, Nat.factorial, hk, hmu1, hmu2,
      m1, m2, m3, m4, m5]
    ring
  exact ⟨m1, m2, m3, m4, m5, m6⟩

/-! ### Subsection 3.2–3.3: Two-level vectors and Beta-moment eigenvalue formula -/

/-- Aggregate weight `P_S = ∑_{i ∈ S} p_i` of a subset `S ⊆ [n]`. -/
def subsetMass {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, w.p i

/-- Predicate for a nonempty proper subset `∅ ⊂ S ⊂ [n]`. -/
def IsProperNonempty {n : ℕ} (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

lemma subsetMass_Compl {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) :
    subsetMass w S + subsetMass w Sᶜ = 1 := by
  unfold subsetMass
  rw [Finset.sum_add_sum_compl, w.hsum]

lemma subsetMass_bounds {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) :
    0 < subsetMass w S ∧ subsetMass w S < 1 := by
  rcases hS with ⟨hne, hne_univ⟩
  have hcompl_ne : Sᶜ.Nonempty := by
    by_contra hemp
    apply hne_univ
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hemp ⟨i, Finset.mem_compl.mpr hi⟩
  have hposS : 0 < subsetMass w S :=
    Finset.sum_pos (fun i _ => w.hp i) hne
  have hposC : 0 < subsetMass w Sᶜ :=
    Finset.sum_pos (fun i _ => w.hp i) hcompl_ne
  have hsum := subsetMass_Compl w S
  exact ⟨hposS, by linarith⟩

/-- Upper and lower coordinate levels `τ_+^S = √((1 - P_S) / P_S)` and
`τ_-^S = -√(P_S / (1 - P_S))` (`Equation (3.6)`). -/
noncomputable def tauPlus {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) : ℝ :=
  Real.sqrt ((1 - subsetMass w S) / subsetMass w S)

noncomputable def tauMinus {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) : ℝ :=
  -Real.sqrt (subsetMass w S / (1 - subsetMass w S))

/-- Two-level bipartition vector `t^S` (`Equation (3.6)`). -/
noncomputable def twoLevelVec {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) :
    Fin n → ℝ :=
  fun i => if i ∈ S then tauPlus w S else tauMinus w S

lemma tauPlus_pos_tauMinus_neg {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) :
    0 < tauPlus w S ∧ tauMinus w S < 0 ∧ tauMinus w S < tauPlus w S := by
  obtain ⟨h0, h1⟩ := subsetMass_bounds w hS
  have hp : 0 < tauPlus w S := Real.sqrt_pos.mpr (div_pos (by linarith) h0)
  have hm : tauMinus w S < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos h0 (by linarith)))
  exact ⟨hp, hm, by linarith⟩

/-- Every nonempty proper subset `S` yields `t^S ∈ ℳ_p`. -/
theorem twoLevelVec_mem_weightedSphere {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) :
    twoLevelVec w S ∈ WeightedSphere w := by
  obtain ⟨h0, h1⟩ := subsetMass_bounds w hS
  have h1m : 0 < 1 - subsetMass w S := by linarith
  have hCompl : subsetMass w Sᶜ = 1 - subsetMass w S := by
    linarith [subsetMass_Compl w S]
  constructor
  · unfold weightedInner twoLevelVec
    simp only [mul_one, mul_ite]
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, if i ∈ S then w.p i * tauPlus w S else w.p i * tauMinus w S) =
        subsetMass w S * tauPlus w S := by
      calc
        (∑ i ∈ S, if i ∈ S then w.p i * tauPlus w S else w.p i * tauMinus w S)
            = ∑ i ∈ S, w.p i * tauPlus w S := Finset.sum_congr rfl (fun i hi => by simp [hi])
        _ = subsetMass w S * tauPlus w S := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, if i ∈ S then w.p i * tauPlus w S else w.p i * tauMinus w S) =
        (1 - subsetMass w S) * tauMinus w S := by
      calc
        (∑ i ∈ Sᶜ, if i ∈ S then w.p i * tauPlus w S else w.p i * tauMinus w S)
            = ∑ i ∈ Sᶜ, w.p i * tauMinus w S :=
              Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
        _ = (1 - subsetMass w S) * tauMinus w S := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
    rw [hs1, hs2]
    unfold tauPlus tauMinus
    have hsq1 : Real.sqrt ((1 - subsetMass w S) / subsetMass w S) ^ 2 =
        (1 - subsetMass w S) / subsetMass w S := Real.sq_sqrt (div_pos h1m h0).le
    have hsq2 : Real.sqrt (subsetMass w S / (1 - subsetMass w S)) ^ 2 =
        subsetMass w S / (1 - subsetMass w S) := Real.sq_sqrt (div_pos h0 h1m).le
    have ha_pos : 0 < subsetMass w S * Real.sqrt ((1 - subsetMass w S) / subsetMass w S) :=
      mul_pos h0 (Real.sqrt_pos.mpr (div_pos h1m h0))
    have hb_pos : 0 < (1 - subsetMass w S) * Real.sqrt (subsetMass w S / (1 - subsetMass w S)) :=
      mul_pos h1m (Real.sqrt_pos.mpr (div_pos h0 h1m))
    have hsq_eq :
        (subsetMass w S * Real.sqrt ((1 - subsetMass w S) / subsetMass w S)) ^ 2 =
        ((1 - subsetMass w S) * Real.sqrt (subsetMass w S / (1 - subsetMass w S))) ^ 2 := by
      calc
        (subsetMass w S * Real.sqrt ((1 - subsetMass w S) / subsetMass w S)) ^ 2
            = subsetMass w S ^ 2 * ((1 - subsetMass w S) / subsetMass w S) := by rw [mul_pow, hsq1]
        _ = subsetMass w S * (1 - subsetMass w S) := by field_simp [h0.ne']
        _ = (1 - subsetMass w S) ^ 2 * (subsetMass w S / (1 - subsetMass w S)) := by
              field_simp [h1m.ne']
        _ = ((1 - subsetMass w S) * Real.sqrt (subsetMass w S / (1 - subsetMass w S))) ^ 2 := by
              rw [mul_pow, hsq2]
    have hab : subsetMass w S * Real.sqrt ((1 - subsetMass w S) / subsetMass w S) =
        (1 - subsetMass w S) * Real.sqrt (subsetMass w S / (1 - subsetMass w S)) := by
      nlinarith
    linarith
  · unfold weightedNormSq weightedInner twoLevelVec
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) *
          (if i ∈ S then tauPlus w S else tauMinus w S)) =
        subsetMass w S * (tauPlus w S) ^ 2 := by
      calc
        (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) *
            (if i ∈ S then tauPlus w S else tauMinus w S))
            = ∑ i ∈ S, w.p i * (tauPlus w S) ^ 2 :=
              Finset.sum_congr rfl (fun i hi => by simp [hi]; ring)
        _ = subsetMass w S * (tauPlus w S) ^ 2 := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) *
          (if i ∈ S then tauPlus w S else tauMinus w S)) =
        (1 - subsetMass w S) * (tauMinus w S) ^ 2 := by
      calc
        (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) *
            (if i ∈ S then tauPlus w S else tauMinus w S))
            = ∑ i ∈ Sᶜ, w.p i * (tauMinus w S) ^ 2 :=
              Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi]; ring)
        _ = (1 - subsetMass w S) * (tauMinus w S) ^ 2 := by
              rw [← Finset.sum_mul, ← subsetMass, hCompl]
    rw [hs1, hs2]
    unfold tauPlus tauMinus
    rw [neg_sq, Real.sq_sqrt (div_pos h1m h0).le, Real.sq_sqrt (div_pos h0 h1m).le]
    field_simp [h0.ne', h1m.ne']
    ring

/-- Recovering `S` uniquely from `t^S` via `{i : t^S_i > 0} = S`. -/
theorem twoLevelVec_pos_set {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) (i : Fin n) :
    0 < twoLevelVec w S i ↔ i ∈ S := by
  obtain ⟨hp, hm, _⟩ := tauPlus_pos_tauMinus_neg w hS
  unfold twoLevelVec
  by_cases hi : i ∈ S <;> simp [hi, hp, hm.not_gt]

/-- Injectivity of `S ↦ t^S` across all nonempty proper subsets. -/
theorem twoLevelVec_injective {n : ℕ} (w : SimplexWeights n)
    {S T : Finset (Fin n)} (hS : IsProperNonempty S) (hT : IsProperNonempty T)
    (heq : twoLevelVec w S = twoLevelVec w T) : S = T := by
  ext i
  rw [← twoLevelVec_pos_set w hS i, ← twoLevelVec_pos_set w hT i, heq]

/-- Antipodal symmetry `t^{S^c} = -t^S`. -/
theorem twoLevelVec_compl {n : ℕ} (w : SimplexWeights n) (S : Finset (Fin n)) :
    twoLevelVec w Sᶜ = -twoLevelVec w S := by
  have hCompl : subsetMass w Sᶜ = 1 - subsetMass w S := by linarith [subsetMass_Compl w S]
  ext i
  unfold twoLevelVec tauPlus tauMinus
  by_cases hi : i ∈ S
  · simp [hi, hCompl]
  · simp [hi, hCompl]

/-- Cardinality of the oriented two-level set `{S ⊂ [n] : ∅ ⊂ S ⊂ [n]}` is `2^n - 2` for `n ≥ 1`. -/
theorem card_properNonempty_finsets {n : ℕ} (hn : 1 ≤ n) :
    open Classical in
    ((Finset.univ : Finset (Finset (Fin n))).filter IsProperNonempty).card = 2 ^ n - 2 := by
  classical
  have hsub : (Finset.univ.filter (IsProperNonempty (n := n))) =
      (Finset.univ \ ({∅, Finset.univ} : Finset (Finset (Fin n)))) := by
    ext S
    simp [IsProperNonempty, Finset.nonempty_iff_ne_empty]
  rw [hsub, Finset.card_sdiff]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hcard := congr_arg Finset.card h
    simp at hcard
    omega
  simp [hne]

/-- **Corollary 3.3, Equation (3.11)**: Explicit third-moment Z-eigenvalue formula at `v_S`:
`λ_3(S) = (2 √(A + 1) / (A + 2)) * (1 - 2 P_S) / √(P_S (1 - P_S))`. -/
theorem lambda3_twoLevel_formula {n : ℕ} [NeZero n] (d : DirichletParams n)
    {S : Finset (Fin n)} (hS : IsProperNonempty S) :
    let w := d.toWeights
    let P := subsetMass w S
    ((d.A + 1) * Real.sqrt (d.A + 1) / risingFact d.A 3) *
      rawMomentSeq d.α (twoLevelVec w S) 3 =
    (2 * Real.sqrt (d.A + 1) / (d.A + 2)) * ((1 - 2 * P) / Real.sqrt (P * (1 - P))) := by
  intro w P
  have htS : twoLevelVec w S ∈ WeightedSphere w := twoLevelVec_mem_weightedSphere w hS
  obtain ⟨_, _, hm3, _, _, _⟩ := rawMoment_formulas_on_sphere d htS
  obtain ⟨hP0, hP1⟩ := subsetMass_bounds w hS
  have h1mP : 0 < 1 - P := by linarith
  have hCompl : subsetMass w Sᶜ = 1 - P := by linarith [subsetMass_Compl w S]
  have hmu3 : weightedMu w 3 (twoLevelVec w S) = (1 - 2 * P) / Real.sqrt (P * (1 - P)) := by
    unfold weightedMu twoLevelVec
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 3) =
        P * (tauPlus w S) ^ 3 := by
      calc
        (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 3)
            = ∑ i ∈ S, w.p i * (tauPlus w S) ^ 3 :=
              Finset.sum_congr rfl (fun i hi => by simp [hi])
        _ = P * (tauPlus w S) ^ 3 := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 3) =
        (1 - P) * (tauMinus w S) ^ 3 := by
      calc
        (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 3)
            = ∑ i ∈ Sᶜ, w.p i * (tauMinus w S) ^ 3 :=
              Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
        _ = (1 - P) * (tauMinus w S) ^ 3 := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
    rw [hs1, hs2]
    unfold tauPlus tauMinus
    change P * Real.sqrt ((1 - P) / P) ^ 3 + (1 - P) * (-Real.sqrt (P / (1 - P))) ^ 3 =
      (1 - 2 * P) / Real.sqrt (P * (1 - P))
    have hsq1 : Real.sqrt ((1 - P) / P) ^ 2 = (1 - P) / P := Real.sq_sqrt (div_pos h1mP hP0).le
    have hsq2 : Real.sqrt (P / (1 - P)) ^ 2 = P / (1 - P) := Real.sq_sqrt (div_pos hP0 h1mP).le
    have hprod1 : Real.sqrt ((1 - P) / P) * Real.sqrt (P * (1 - P)) = 1 - P := by
      rw [← Real.sqrt_mul (div_pos h1mP hP0).le]
      have : (1 - P) / P * (P * (1 - P)) = (1 - P) ^ 2 := by
        have hne : P ≠ 0 := hP0.ne'
        calc (1 - P) / P * (P * (1 - P)) = (1 - P) * (1 - P) * (P / P) := by ring
          _ = (1 - P) ^ 2 := by rw [div_self hne]; ring
      rw [this, Real.sqrt_sq h1mP.le]
    have hprod2 : Real.sqrt (P / (1 - P)) * Real.sqrt (P * (1 - P)) = P := by
      rw [← Real.sqrt_mul (div_pos hP0 h1mP).le]
      have : P / (1 - P) * (P * (1 - P)) = P ^ 2 := by
        have hne : 1 - P ≠ 0 := h1mP.ne'
        calc P / (1 - P) * (P * (1 - P)) = P * P * ((1 - P) / (1 - P)) := by ring
          _ = P ^ 2 := by rw [div_self hne]; ring
      rw [this, Real.sqrt_sq hP0.le]
    have hsqrt_ne : Real.sqrt (P * (1 - P)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hP0 h1mP)).ne'
    apply mul_right_cancel₀ hsqrt_ne
    rw [div_mul_cancel₀ _ hsqrt_ne]
    calc
      (P * Real.sqrt ((1 - P) / P) ^ 3 + (1 - P) * (-Real.sqrt (P / (1 - P))) ^ 3) *
          Real.sqrt (P * (1 - P))
          = P * Real.sqrt ((1 - P) / P) ^ 2 * (Real.sqrt ((1 - P) / P) * Real.sqrt (P * (1 - P))) -
            (1 - P) * Real.sqrt (P / (1 - P)) ^ 2 *
              (Real.sqrt (P / (1 - P)) * Real.sqrt (P * (1 - P))) := by ring
      _ = P * ((1 - P) / P) * (1 - P) - (1 - P) * (P / (1 - P)) * P := by
            rw [hsq1, hsq2, hprod1, hprod2]
      _ = (1 - P) * (1 - P) - P * P := by
            rw [mul_div_cancel₀ _ hP0.ne', mul_div_cancel₀ _ h1mP.ne']
      _ = 1 - 2 * P := by ring
  rw [hm3, hmu3]
  have hA_pos : 0 < d.A := d.A_pos
  have hr3 : risingFact d.A 3 = d.A * (d.A + 1) * (d.A + 2) := by
    simp [risingFact]
  rw [hr3]
  have hA1 : d.A + 1 ≠ 0 := by linarith
  have hA2 : d.A + 2 ≠ 0 := by linarith
  field_simp [hA_pos.ne', hA1, hA2]

end DirichletMomentTensors
