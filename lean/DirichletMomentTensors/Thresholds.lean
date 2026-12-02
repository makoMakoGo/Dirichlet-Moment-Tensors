import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Real.Sqrt

/-!
# Sharp Dimension Thresholds for Power-Sum Equivalence (Section 2.4, Proposition 2.3)

This module formalizes Subsection 2.4 of *On the Real Eigenstructure and Optimization Landscape
of Dirichlet Moment Tensors*, including:
* Elementary symmetric polynomials `elemSym` and unweighted power sums `powerSum` on `Fin n → ℝ`;
* Vanishing of `elemSym k u` when `n < k`;
* All-order Newton's identities `k * e_k = ∑_{j=1}^k (-1)^{j-1} e_{k-j} s_j` proved by induction on `n`;
* Exact fifth- and sixth-order symmetric Dirichlet moment identities `(2.16)–(2.17)` on
  `𝒮_n = {u ∈ ℝ^n : ∑ u_i = 0, ∑ u_i^2 = 1}`;
* Sharp dimension thresholds `n ∈ {3, 4}` at order 5 and `n ∈ {3, 4, 5}` at order 6
  (`Proposition 2.3(a)–(b)`), together with the exact rational counterexample ratios
  `1 / 315` vs `101 / 32130` at `α = 1, n = 5`, and the order-7 counterexample at `n = 4 < 7`.
-/

open scoped BigOperators
open Polynomial

namespace DirichletMomentTensors

/-- Unweighted power sum `s_k(u) = ∑_{i=1}^n u_i^k`. -/
def powerSum {n : ℕ} (k : ℕ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i) ^ k

/-- Generating polynomial `∏_{i=1}^n (1 + u_i X)` for elementary symmetric polynomials. -/
noncomputable def elemSymPoly {n : ℕ} (u : Fin n → ℝ) : ℝ[X] :=
  ∏ i : Fin n, (1 + C (u i) * X)

/-- `k`-th elementary symmetric polynomial `e_k(u) = [X^k] ∏_{i=1}^n (1 + u_i X)`. -/
noncomputable def elemSym {n : ℕ} (k : ℕ) (u : Fin n → ℝ) : ℝ :=
  (elemSymPoly u).coeff k

/-- The standardized unweighted sphere `𝒮_n = {u ∈ ℝ^n : ∑ u_i = 0, ∑ u_i^2 = 1}`. -/
def UnweightedSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {u | powerSum 1 u = 0 ∧ powerSum 2 u = 1}

@[simp]
lemma elemSym_zero {n : ℕ} (u : Fin n → ℝ) : elemSym 0 u = 1 := by
  induction n with
  | zero =>
    simp [elemSym, elemSymPoly]
  | succ n ih =>
    unfold elemSym elemSymPoly
    rw [Fin.prod_univ_castSucc]
    have h : (∏ i : Fin n, (1 + C (u (Fin.castSucc i)) * X)).coeff 0 = 1 := ih (u ∘ Fin.castSucc)
    rw [mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero, add_zero]
    exact h

lemma elemSym_succ_snoc {n : ℕ} (k : ℕ) (u : Fin (n + 1) → ℝ) :
    elemSym (k + 1) u =
      elemSym (k + 1) (u ∘ Fin.castSucc) + u (Fin.last n) * elemSym k (u ∘ Fin.castSucc) := by
  unfold elemSym elemSymPoly
  rw [Fin.prod_univ_castSucc]
  set P : ℝ[X] := ∏ i : Fin n, (1 + C (u (Fin.castSucc i)) * X)
  calc
    (P * (1 + C (u (Fin.last n)) * X)).coeff (k + 1)
        = (P + P * C (u (Fin.last n)) * X).coeff (k + 1) := by ring_nf
    _ = P.coeff (k + 1) + (P * C (u (Fin.last n)) * X).coeff (k + 1) := coeff_add _ _ _
    _ = P.coeff (k + 1) + (P * C (u (Fin.last n))).coeff k := by rw [coeff_mul_X]
    _ = P.coeff (k + 1) + u (Fin.last n) * P.coeff k := by
          rw [coeff_mul_C, mul_comm]

lemma powerSum_snoc {n : ℕ} (k : ℕ) (u : Fin (n + 1) → ℝ) :
    powerSum k u = powerSum k (u ∘ Fin.castSucc) + (u (Fin.last n)) ^ k := by
  unfold powerSum
  exact Fin.sum_univ_castSucc _

lemma natDegree_elemSymPoly_le {n : ℕ} (u : Fin n → ℝ) :
    (elemSymPoly u).natDegree ≤ n := by
  induction n with
  | zero =>
    simp [elemSymPoly]
  | succ n ih =>
    unfold elemSymPoly
    rw [Fin.prod_univ_castSucc]
    have h1 : (1 + C (u (Fin.last n)) * X).natDegree ≤ 1 := by
      compute_degree!
    exact (natDegree_mul_le).trans (Nat.add_le_add (ih (u ∘ Fin.castSucc)) h1)

/-- Elementary symmetric polynomials vanish identically when ambient dimension `n < k`. -/
theorem elemSym_eq_zero_of_lt {n k : ℕ} (h : n < k) (u : Fin n → ℝ) :
    elemSym k u = 0 := by
  unfold elemSym
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_elemSymPoly_le u).trans_lt h)

/-- All-order Newton's identity: `k * e_k(u) = ∑_{j=1}^k (-1)^{j-1} e_{k-j}(u) s_j(u)` for `k ≥ 1`. -/
theorem newton_identity {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (u : Fin n → ℝ) :
    (k : ℝ) * elemSym k u =
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * elemSym (k - j) u * powerSum j u := by
  induction n generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [elemSym_eq_zero_of_lt (Nat.zero_lt_succ m)]
    simp [powerSum]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    set u₀ : Fin n → ℝ := u ∘ Fin.castSucc
    set x : ℝ := u (Fin.last n)
    rw [elemSym_succ_snoc]
    cases m with
    | zero =>
      have ih1 := ih 1 (by decide) u₀
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc1] at ih1 ⊢
      simp only [Finset.sum_singleton, Nat.sub_self, pow_zero, elemSym_zero, one_mul,
        powerSum_snoc, pow_one] at ih1 ⊢
      dsimp only [u₀, x] at ih1 ⊢
      norm_num at ih1 ⊢
      linarith
    | succ m =>
      have ih1 := ih (m + 2) (by omega) u₀
      have ih2 := ih (m + 1) (by omega) u₀
      have hIcc : Finset.Icc 1 (m + 2) = Insert.insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext j; simp; omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      simp only [Nat.sub_self, elemSym_zero, mul_one, powerSum_snoc]
      have hsum_split :
          (∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u * (powerSum j u₀ + x ^ j)) =
          (∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * powerSum j u₀) +
          x * (∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * powerSum j u₀) +
          (∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * x ^ j) +
          (∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * x ^ (j + 1)) := by
        calc
          (∑ j ∈ Finset.Icc 1 (m + 1),
              (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u * (powerSum j u₀ + x ^ j))
              = ∑ j ∈ Finset.Icc 1 (m + 1),
                  ((-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * powerSum j u₀ +
                   x * ((-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * powerSum j u₀) +
                   (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * x ^ j +
                   (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * x ^ (j + 1)) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
                have hidx : m + 2 - j = (m + 1 - j) + 1 := by omega
                rw [hidx, elemSym_succ_snoc]
                dsimp only [u₀, x]
                ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_split]
      have h_ih1_split :
          (∑ j ∈ Finset.Icc 1 (m + 2), (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * powerSum j u₀) =
          (-1 : ℝ) ^ (m + 1) * powerSum (m + 2) u₀ +
          ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * powerSum j u₀ := by
        rw [hIcc, Finset.sum_insert hnotmem]
        simp [elemSym_zero]
      have htelescope :
          (-1 : ℝ) ^ (m + 1) * x ^ (m + 2) +
          (∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * x ^ j) +
          (∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * x ^ (j + 1)) =
          x * elemSym (m + 1) u₀ := by
        have hIcc_left : Finset.Icc 1 (m + 1) = Insert.insert 1 (Finset.Icc 2 (m + 1)) := by
          ext j; simp; omega
        have hIcc_right : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp; omega
        have hfirst :
            (∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ (j - 1) * elemSym (m + 2 - j) u₀ * x ^ j) =
            elemSym (m + 1) u₀ * x +
            ∑ r ∈ Finset.Icc 1 m, -((-1 : ℝ) ^ (r - 1) * elemSym (m + 1 - r) u₀ * x ^ (r + 1)) := by
          rw [hIcc_left, Finset.sum_insert (by simp)]
          congr 1
          · simp
          · apply Finset.sum_nbij' (fun j => j - 1) (fun r => r + 1)
            · intro j hj; simp at hj ⊢; omega
            · intro r hr; simp at hr ⊢; omega
            · intro j hj; simp at hj; omega
            · intro r hr; simp at hr; omega
            · intro j hj
              simp at hj
              obtain ⟨r, _, rfl⟩ : ∃ r, 1 ≤ r ∧ j = r + 1 := ⟨j - 1, by omega, by omega⟩
              have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
                ring
              have hsub1 : m + 2 - (r + 1) = m + 1 - r := by omega
              simp only [Nat.add_sub_cancel, hsub1, hpow]
              ring
        have hsecond :
            (∑ j ∈ Finset.Icc 1 (m + 1),
              (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * x ^ (j + 1)) =
            (-1 : ℝ) ^ m * x ^ (m + 2) +
            ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (r - 1) * elemSym (m + 1 - r) u₀ * x ^ (r + 1) := by
          rw [hIcc_right, Finset.sum_insert (by simp)]
          simp [elemSym_zero]
        rw [hfirst, hsecond, Finset.sum_neg_distrib]
        have hpow_m : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
          rw [pow_succ]; ring
        rw [hpow_m]
        ring
      have hx_ih2 : x * ((m + 1 : ℕ) * elemSym (m + 1) u₀) =
          x * ∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * elemSym (m + 1 - j) u₀ * powerSum j u₀ :=
        congr_arg (x * ·) ih2
      dsimp only [u₀, x] at ih1 hx_ih2 h_ih1_split htelescope ⊢
      push_cast at ih1 hx_ih2 ⊢
      linarith [ih1, hx_ih2, h_ih1_split, htelescope]

/-- Newton reductions on `𝒮_n`: `e_2 = -1/2`, `e_3 = s_3 / 3`, `e_4 = (1 - 2 s_4) / 8`,
`5 e_5 = s_5 - (5/6) s_3`, and `6 e_6 = (3/4) s_4 + (1/3) s_3^2 - 1/8 - s_6`. -/
theorem newton_on_unweightedSphere {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ UnweightedSphere n) :
    elemSym 2 u = -1 / 2 ∧
    elemSym 3 u = powerSum 3 u / 3 ∧
    elemSym 4 u = (1 - 2 * powerSum 4 u) / 8 ∧
    5 * elemSym 5 u = powerSum 5 u - 5 / 6 * powerSum 3 u ∧
    6 * elemSym 6 u =
      3 / 4 * powerSum 4 u + 1 / 3 * (powerSum 3 u) ^ 2 - 1 / 8 - powerSum 6 u := by
  rcases hu with ⟨hs1, hs2⟩
  have expand_Icc : ∀ k (f : ℕ → ℝ),
      ∑ j ∈ Finset.Icc 1 (k + 1), f j = (∑ j ∈ Finset.Icc 1 k, f j) + f (k + 1) := by
    intro k f
    have h : Finset.Icc 1 (k + 1) = Insert.insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp; omega
    rw [h, Finset.sum_insert (by simp), add_comm]
  have base_Icc : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 0, f j = 0 := by
    intro f; simp
  have h1 := newton_identity 1 (by decide) u
  have h2 := newton_identity 2 (by decide) u
  have h3 := newton_identity 3 (by decide) u
  have h4 := newton_identity 4 (by decide) u
  have h5 := newton_identity 5 (by decide) u
  have h6 := newton_identity 6 (by decide) u
  simp only [expand_Icc, base_Icc, zero_add] at h1 h2 h3 h4 h5 h6
  norm_num [elemSym_zero, hs1, hs2] at h1 h2 h3 h4 h5 h6
  have e1 : elemSym 1 u = 0 := by linarith
  simp only [e1] at h2 h3 h4 h5 h6
  have e2 : elemSym 2 u = -1 / 2 := by linarith
  simp only [e2] at h3 h4 h5 h6
  have e3 : elemSym 3 u = powerSum 3 u / 3 := by linarith
  simp only [e3] at h4 h5 h6
  have e4 : elemSym 4 u = (1 - 2 * powerSum 4 u) / 8 := by linarith
  simp only [e4] at h5 h6
  refine ⟨e2, e3, e4, by linarith, by ring_nf at h6 ⊢; linarith⟩

/-- Symmetric fifth-order unnormalized moment `24 α s_5(u) + 20 α^2 s_3(u)` on `𝒮_n`. -/
def symFifthMoment {n : ℕ} (α : ℝ) (u : Fin n → ℝ) : ℝ :=
  24 * α * powerSum 5 u + 20 * α ^ 2 * powerSum 3 u

/-- Symmetric sixth-order unnormalized moment
`120 α s_6(u) + 90 α^2 s_4(u) + 40 α^2 s_3(u)^2 + 15 α^3` on `𝒮_n`. -/
def symSixthMoment {n : ℕ} (α : ℝ) (u : Fin n → ℝ) : ℝ :=
  120 * α * powerSum 6 u + 90 * α ^ 2 * powerSum 4 u +
    40 * α ^ 2 * (powerSum 3 u) ^ 2 + 15 * α ^ 3

/-- **Proposition 2.3, Equations (2.16)–(2.17)**: Exact symmetric fifth- and sixth-order
elementary symmetric polynomial identities on `𝒮_n`. -/
theorem symMoment_five_six_identities {n : ℕ} (α : ℝ) {u : Fin n → ℝ}
    (hu : u ∈ UnweightedSphere n) :
    symFifthMoment α u = 24 * α * (α + 1) * powerSum 5 u - 120 * α ^ 2 * elemSym 5 u ∧
    symSixthMoment α u =
      120 * α * (α + 1) * powerSum 6 u + 720 * α ^ 2 * elemSym 6 u + 15 * α ^ 2 * (α + 1) := by
  obtain ⟨_, _, _, h5, h6⟩ := newton_on_unweightedSphere hu
  have he5 : elemSym 5 u = (powerSum 5 u - 5 / 6 * powerSum 3 u) / 5 := by linarith
  have he6 : elemSym 6 u =
      (3 / 4 * powerSum 4 u + 1 / 3 * (powerSum 3 u) ^ 2 - 1 / 8 - powerSum 6 u) / 6 := by
    linarith
  unfold symFifthMoment symSixthMoment
  rw [he5, he6]
  constructor <;> ring

/-- Zero-padding from `Fin m → ℝ` into `Fin n → ℝ` for `m ≤ n`. -/
def padZero {m n : ℕ} (_hm : m ≤ n) (v : Fin m → ℝ) : Fin n → ℝ :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0

lemma padZero_snoc {m n : ℕ} (hm : m ≤ n) (v : Fin m → ℝ) :
    (padZero (Nat.le_succ_of_le hm) v) ∘ Fin.castSucc = padZero hm v ∧
    padZero (Nat.le_succ_of_le hm) v (Fin.last n) = 0 := by
  constructor
  · ext i; simp [padZero]
  · simp [padZero, Nat.not_lt.mpr hm]

lemma powerSum_padZero {m n : ℕ} (hm : m ≤ n) {k : ℕ} (hk : 1 ≤ k) (v : Fin m → ℝ) :
    powerSum k (padZero hm v) = powerSum k v := by
  induction hm with
  | refl =>
    unfold padZero
    congr 1; ext i; simp [i.isLt]
  | @step n hm ih =>
    obtain ⟨hcast, hlast⟩ := padZero_snoc hm v
    rw [powerSum_snoc, hcast, hlast, zero_pow (by omega), add_zero, ih]

lemma elemSym_padZero {m n : ℕ} (hm : m ≤ n) (k : ℕ) (v : Fin m → ℝ) :
    elemSym k (padZero hm v) = elemSym k v := by
  induction hm generalizing k with
  | refl =>
    have heq : padZero (le_refl m) v = v := by ext i; simp [padZero, i.isLt]
    rw [heq]
  | @step n hm ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨hcast, hlast⟩ := padZero_snoc hm v
      rw [elemSym_succ_snoc, hcast, hlast, zero_mul, add_zero, ih]

lemma padZero_mem_unweightedSphere {m n : ℕ} (hm : m ≤ n) {v : Fin m → ℝ}
    (hv : v ∈ UnweightedSphere m) : padZero hm v ∈ UnweightedSphere n := by
  rcases hv with ⟨h1, h2⟩
  exact ⟨by rw [powerSum_padZero hm (by decide), h1],
         by rw [powerSum_padZero hm (by decide), h2]⟩

/-- Base 5-dimensional vector `u₅ = (2, -1, -1, 0, 0) / √6`. -/
noncomputable def vec5U : Fin 5 → ℝ :=
  ![2 / Real.sqrt 6, -1 / Real.sqrt 6, -1 / Real.sqrt 6, 0, 0]

/-- Base 5-dimensional vector `w₅ = (4, -1, -1, -1, -1) / √20`. -/
noncomputable def vec5W : Fin 5 → ℝ :=
  ![4 / Real.sqrt 20, -1 / Real.sqrt 20, -1 / Real.sqrt 20, -1 / Real.sqrt 20, -1 / Real.sqrt 20]

lemma vec5U_props :
    vec5U ∈ UnweightedSphere 5 ∧
    powerSum 3 vec5U = 1 / Real.sqrt 6 ∧
    powerSum 5 vec5U = 5 / (6 * Real.sqrt 6) := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  · simp [vec5U, powerSum, Fin.sum_univ_five]
    field_simp [hs6_ne]
    nlinarith [hs6]

lemma vec5W_props :
    vec5W ∈ UnweightedSphere 5 ∧
    powerSum 3 vec5W = 3 / Real.sqrt 20 ∧
    powerSum 5 vec5W = 51 / (20 * Real.sqrt 20) := by
  have hs20 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  have hs20_ne : Real.sqrt 20 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  · simp [vec5W, powerSum, Fin.sum_univ_five]
    field_simp [hs20_ne]
    nlinarith [hs20]

/-- Exact rational fifth-moment counterexample ratios at `α = 1, n = 5`:
`E[(u^T C)^5] / s_5(u) = 1 / 315` vs `E[(w^T C)^5] / s_5(w) = 101 / 32130`. -/
theorem exact_fifth_moment_ratios_alpha_one :
    let risingA5 : ℝ := 5 * 6 * 7 * 8 * 9
    (symFifthMoment 1 vec5U / risingA5) / powerSum 5 vec5U = 1 / 315 ∧
    (symFifthMoment 1 vec5W / risingA5) / powerSum 5 vec5W = 101 / 32130 := by
  obtain ⟨_, hu3, hu5⟩ := vec5U_props
  obtain ⟨_, hw3, hw5⟩ := vec5W_props
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs20_ne : Real.sqrt 20 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  unfold symFifthMoment
  rw [hu3, hu5, hw3, hw5]
  constructor <;>
  · field_simp [hs6_ne, hs20_ne]
    norm_num

/-- **Proposition 2.3(a)**: For `n ≥ 3` and `α > 0`, the symmetric fifth moment on `𝒮_n` is
proportional to `s_5` if and only if `n ∈ {3, 4}`. -/
theorem prop_2_3_fifth_iff {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) :
    (∃ c : ℝ, ∀ u ∈ UnweightedSphere n, symFifthMoment α u = c * powerSum 5 u) ↔
    (n = 3 ∨ n = 4) := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hnot
    have hn5 : 5 ≤ n := by omega
    set u := padZero hn5 vec5U
    set w := padZero hn5 vec5W
    obtain ⟨huS, hu3, hu5⟩ := vec5U_props
    obtain ⟨hwS, hw3, hw5⟩ := vec5W_props
    have hu_mem : u ∈ UnweightedSphere n := padZero_mem_unweightedSphere hn5 huS
    have hw_mem : w ∈ UnweightedSphere n := padZero_mem_unweightedSphere hn5 hwS
    have eq_u := hc u hu_mem
    have eq_w := hc w hw_mem
    unfold symFifthMoment at eq_u eq_w
    rw [powerSum_padZero hn5 (by decide), powerSum_padZero hn5 (by decide), hu3, hu5] at eq_u
    rw [powerSum_padZero hn5 (by decide), powerSum_padZero hn5 (by decide), hw3, hw5] at eq_w
    have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hs20_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
    have hcu : 5 * c = 120 * α + 120 * α ^ 2 := by
      have := congr_arg (fun z => z * (6 * Real.sqrt 6)) eq_u
      field_simp [hs6_pos.ne'] at this
      ring_nf at this
      linarith
    have hcw : 51 * c = 1224 * α + 1200 * α ^ 2 := by
      have := congr_arg (fun z => z * (20 * Real.sqrt 20)) eq_w
      field_simp [hs20_pos.ne'] at this
      ring_nf at this
      linarith
    have hα2 : α ^ 2 = 0 := by linarith
    nlinarith [sq_pos_of_pos hα]
  · rintro (rfl | rfl)
    · refine ⟨24 * α * (α + 1), fun u hu => ?_⟩
      rw [(symMoment_five_six_identities α hu).1, elemSym_eq_zero_of_lt (by decide)]
      ring
    · refine ⟨24 * α * (α + 1), fun u hu => ?_⟩
      rw [(symMoment_five_six_identities α hu).1, elemSym_eq_zero_of_lt (by decide)]
      ring

/-- Base 6-dimensional paired vectors for `k = 1, 2, 3`. -/
noncomputable def vec6K1 : Fin 6 → ℝ := ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0, 0, 0, 0]
noncomputable def vec6K2 : Fin 6 → ℝ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2, 0, 0]
noncomputable def vec6K3 : Fin 6 → ℝ :=
  ![1 / Real.sqrt 6, -1 / Real.sqrt 6, 1 / Real.sqrt 6, -1 / Real.sqrt 6,
    1 / Real.sqrt 6, -1 / Real.sqrt 6]

lemma vec6_props :
    (vec6K1 ∈ UnweightedSphere 6 ∧ powerSum 3 vec6K1 = 0 ∧
      powerSum 4 vec6K1 = 1 / 2 ∧ powerSum 6 vec6K1 = 1 / 4) ∧
    (vec6K2 ∈ UnweightedSphere 6 ∧ powerSum 3 vec6K2 = 0 ∧
      powerSum 4 vec6K2 = 1 / 4 ∧ powerSum 6 vec6K2 = 1 / 16) ∧
    (vec6K3 ∈ UnweightedSphere 6 ∧ powerSum 3 vec6K3 = 0 ∧
      powerSum 4 vec6K3 = 1 / 6 ∧ powerSum 6 vec6K3 = 1 / 36) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hs2]
  have hs2_6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hs2, hs2_4]
  have hs6_4 : Real.sqrt 6 ^ 4 = 36 := by nlinarith [hs6]
  have hs6_6 : Real.sqrt 6 ^ 6 = 216 := by nlinarith [hs6, hs6_4]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · simp [vec6K1, powerSum, Fin.sum_univ_six]; ring
  · simp [vec6K1, powerSum, Fin.sum_univ_six]; field_simp [hs2_ne]; nlinarith [hs2]
  · simp [vec6K1, powerSum, Fin.sum_univ_six]; ring
  · simp [vec6K1, powerSum, Fin.sum_univ_six]; field_simp [hs2_ne]; nlinarith [hs2_4]
  · simp [vec6K1, powerSum, Fin.sum_univ_six]; field_simp [hs2_ne]; nlinarith [hs2_6]
  · simp [vec6K2, powerSum, Fin.sum_univ_six]; norm_num
  · simp [vec6K2, powerSum, Fin.sum_univ_six]; norm_num
  · simp [vec6K2, powerSum, Fin.sum_univ_six]; norm_num
  · simp [vec6K2, powerSum, Fin.sum_univ_six]; norm_num
  · simp [vec6K2, powerSum, Fin.sum_univ_six]; norm_num
  · simp [vec6K3, powerSum, Fin.sum_univ_six]; ring
  · simp [vec6K3, powerSum, Fin.sum_univ_six]; field_simp [hs6_ne]; nlinarith [hs6]
  · simp [vec6K3, powerSum, Fin.sum_univ_six]; ring
  · simp [vec6K3, powerSum, Fin.sum_univ_six]; field_simp [hs6_ne]; nlinarith [hs6_4]
  · simp [vec6K3, powerSum, Fin.sum_univ_six]; field_simp [hs6_ne]; nlinarith [hs6_6]

/-- **Proposition 2.3(b)**: For `n ≥ 3` and `α > 0`, the symmetric sixth moment on `𝒮_n` is an
affine function of `s_6` if and only if `n ∈ {3, 4, 5}`. -/
theorem prop_2_3_sixth_iff {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) :
    (∃ a b : ℝ, ∀ u ∈ UnweightedSphere n, symSixthMoment α u = a * powerSum 6 u + b) ↔
    (n = 3 ∨ n = 4 ∨ n = 5) := by
  constructor
  · rintro ⟨a, b, hab⟩
    by_contra hnot
    have hn6 : 6 ≤ n := by omega
    obtain ⟨⟨hk1S, hk1_3, hk1_4, hk1_6⟩,
            ⟨hk2S, hk2_3, hk2_4, hk2_6⟩,
            ⟨hk3S, hk3_3, hk3_4, hk3_6⟩⟩ := vec6_props
    have e1 := hab (padZero hn6 vec6K1) (padZero_mem_unweightedSphere hn6 hk1S)
    have e2 := hab (padZero hn6 vec6K2) (padZero_mem_unweightedSphere hn6 hk2S)
    have e3 := hab (padZero hn6 vec6K3) (padZero_mem_unweightedSphere hn6 hk3S)
    unfold symSixthMoment at e1 e2 e3
    rw [powerSum_padZero hn6 (by decide), powerSum_padZero hn6 (by decide),
        powerSum_padZero hn6 (by decide), hk1_3, hk1_4, hk1_6] at e1
    rw [powerSum_padZero hn6 (by decide), powerSum_padZero hn6 (by decide),
        powerSum_padZero hn6 (by decide), hk2_3, hk2_4, hk2_6] at e2
    rw [powerSum_padZero hn6 (by decide), powerSum_padZero hn6 (by decide),
        powerSum_padZero hn6 (by decide), hk3_3, hk3_4, hk3_6] at e3
    have hα2 : α ^ 2 = 0 := by linarith
    nlinarith [sq_pos_of_pos hα]
  · rintro (rfl | rfl | rfl) <;>
    · refine ⟨120 * α * (α + 1), 15 * α ^ 2 * (α + 1), fun u hu => ?_⟩
      rw [(symMoment_five_six_identities α hu).2, elemSym_eq_zero_of_lt (by decide)]
      ring

/-- Symmetric seventh-order unnormalized moment
`720 α s_7 + 504 α^2 s_5 + 420 α^2 s_3 s_4 + 210 α^3 s_3` on `𝒮_n`. -/
def symSeventhMoment {n : ℕ} (α : ℝ) (u : Fin n → ℝ) : ℝ :=
  720 * α * powerSum 7 u + 504 * α ^ 2 * powerSum 5 u +
    420 * α ^ 2 * powerSum 3 u * powerSum 4 u + 210 * α ^ 3 * powerSum 3 u

/-- Bonus machine-verified check: at order `m = 7`, proportionality to `s_7` ALREADY FAILS at
`n = 4 < 7` for every `α > 0` (at `α = 1`, the two ratios on `𝒮_4` are `2160` and `27360 / 13`). -/
theorem symSeventhMoment_not_proportional_at_n_eq_four {α : ℝ} (hα : 0 < α) :
    ¬ ∃ c : ℝ, ∀ u ∈ UnweightedSphere 4, symSeventhMoment α u = c * powerSum 7 u := by
  rintro ⟨c, hc⟩
  set u : Fin 4 → ℝ := ![2 / Real.sqrt 6, -1 / Real.sqrt 6, -1 / Real.sqrt 6, 0]
  set w : Fin 4 → ℝ := ![3 / Real.sqrt 12, -1 / Real.sqrt 12, -1 / Real.sqrt 12, -1 / Real.sqrt 12]
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6_4 : Real.sqrt 6 ^ 4 = 36 := by nlinarith [hs6]
  have hs6_6 : Real.sqrt 6 ^ 6 = 216 := by nlinarith [hs6, hs6_4]
  have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs12_ne : Real.sqrt 12 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs12_4 : Real.sqrt 12 ^ 4 = 144 := by nlinarith [hs12]
  have hs12_6 : Real.sqrt 12 ^ 6 = 1728 := by nlinarith [hs12, hs12_4]
  have huS : u ∈ UnweightedSphere 4 := by
    constructor <;> · simp [u, powerSum, Fin.sum_univ_four]; field_simp [hs6_ne]; nlinarith [hs6]
  have hwS : w ∈ UnweightedSphere 4 := by
    constructor <;> · simp [w, powerSum, Fin.sum_univ_four]; field_simp [hs12_ne]; nlinarith [hs12]
  have eu := hc u huS
  have ew := hc w hwS
  unfold symSeventhMoment at eu ew
  have hu3 : powerSum 3 u = 1 / Real.sqrt 6 := by
    simp [u, powerSum, Fin.sum_univ_four]; field_simp [hs6_ne]; nlinarith [hs6]
  have hu4 : powerSum 4 u = 1 / 2 := by
    simp [u, powerSum, Fin.sum_univ_four]; field_simp [hs6_ne]; nlinarith [hs6, hs6_4]
  have hu5 : powerSum 5 u = 5 / (6 * Real.sqrt 6) := by
    simp [u, powerSum, Fin.sum_univ_four]; field_simp [hs6_ne]; nlinarith [hs6, hs6_4]
  have hu7 : powerSum 7 u = 7 / (12 * Real.sqrt 6) := by
    simp [u, powerSum, Fin.sum_univ_four]; field_simp [hs6_ne]; nlinarith [hs6, hs6_4, hs6_6]
  have hw3 : powerSum 3 w = 2 / Real.sqrt 12 := by
    simp [w, powerSum, Fin.sum_univ_four]; field_simp [hs12_ne]; nlinarith [hs12]
  have hw4 : powerSum 4 w = 7 / 12 := by
    simp [w, powerSum, Fin.sum_univ_four]; field_simp [hs12_ne]; nlinarith [hs12, hs12_4]
  have hw5 : powerSum 5 w = 5 / (3 * Real.sqrt 12) := by
    simp [w, powerSum, Fin.sum_univ_four]; field_simp [hs12_ne]; nlinarith [hs12, hs12_4]
  have hw7 : powerSum 7 w = 91 / (72 * Real.sqrt 12) := by
    simp [w, powerSum, Fin.sum_univ_four]; field_simp [hs12_ne]; nlinarith [hs12, hs12_4, hs12_6]
  rw [hu3, hu4, hu5, hu7] at eu
  rw [hw3, hw4, hw5, hw7] at ew
  have eu' : 7 * c = 5040 * α + 7560 * α ^ 2 + 2520 * α ^ 3 := by
    have := congr_arg (fun z => z * (12 * Real.sqrt 6)) eu
    field_simp [hs6_ne] at this
    ring_nf at this
    linarith
  have ew' : 91 * c = 65520 * α + 95760 * α ^ 2 + 30240 * α ^ 3 := by
    have := congr_arg (fun z => z * (72 * Real.sqrt 12)) ew
    field_simp [hs12_ne] at this
    ring_nf at this
    linarith
  have hcontra : 2520 * α ^ 2 + 2520 * α ^ 3 = 0 := by linarith
  have hpos : 0 < 2520 * α ^ 2 + 2520 * α ^ 3 := by positivity
  linarith

end DirichletMomentTensors
