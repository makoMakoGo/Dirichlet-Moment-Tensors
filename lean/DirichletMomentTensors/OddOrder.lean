import DirichletMomentTensors.Model
import DirichletMomentTensors.EvenOrder
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Odd-Order Complete Classification, Morse Inertia, and General Even-Order Bound (Section 3 & 4.1)

This module formalizes Section 3 and Subsection 4.1 of *On the Real Eigenstructure and
Optimization Landscape of Dirichlet Moment Tensors*:
* Binomial convolution, cumulant-moment recurrence uniqueness, Chu–Vandermonde identity, and
  **Corollary 3.3, Equation (3.10)** (exact all-order Beta-moment formula at `t^S`);
* **Lemma 3.1 (`Gamma size-bias identity and KKT equations`)**: coordinate derivative
  `∂_i F_m(t) = p_i g_t(t_i)` (`(3.4)`), KKT system `g_t(t_i) - ℓ t_i - β = 0`, and Euler
  identity `ℓ = m F_m(t)` (`(3.5)`);
* Positivity of `g_t''(s) > 0` for all odd `m ≥ 3` (`(3.8)`) and `g_t'''(s) > 0` for all even
  `m ≥ 4` on `ℳ_p` via Euler's Gamma integral (`Real.Gamma_eq_integral`) and moment positivity
  under binomial convolution;
* **Theorem 3.2 (`Odd-order Z-eigenpair classification`)**: for every odd `m ≥ 3` and every
  `α ∈ ℝ_{>0}^n`, the stationary points on `ℳ_p` are **precisely** the `2^n - 2` two-level
  vectors `t^S` (`∅ ⊂ S ⊂ [n]`);
* **Lemma 3.4 & Theorem 3.5 (`Exact odd-order Hessian spectrum and Morse inertia`)**: genuine
  calculus directional derivative of the gradient along `T_{t^S} ℳ_p`, quadratic form `(3.12)`,
  strict inequalities `d_- < 0 < d_+`, and full characterization of strict local maxima
  (`|S| = 1`), strict local minima (`|S| = n - 1`), and strict saddles (`2 ≤ |S| ≤ n - 2`);
* **Corollary 3.6 & Corollary 3.7**: critical-point/inertia equivalence with weighted power sums,
  unit-norm simplex frame inner products, barycentric recovery, and `λ_3({i}) ≤ 0` when `p_i ≥ 1/2`;
* **Theorem 4.1 (`Even-order at-most-three-level theorem`)**: for every even `m ≥ 4`, all
  stationary points on `ℳ_p` take `2` or `3` distinct coordinate values, and every `t^S` is
  stationary.
-/

open scoped BigOperators

namespace DirichletMomentTensors

noncomputable section

/-! ### Part 1: Binomial convolution and cumulant-moment recurrence engine -/

/-- Binomial convolution `(u ⋆ v)_m = ∑_{r=0}^m C(m, r) u_r v_{m - r}`. -/
def binomConv (u v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * u r * v (m - r)

@[simp]
lemma binomConv_zero (u v : ℕ → ℝ) : binomConv u v 0 = u 0 * v 0 := by
  simp [binomConv]

lemma binomConv_comm (u v : ℕ → ℝ) (m : ℕ) : binomConv u v m = binomConv v u m := by
  unfold binomConv
  apply Finset.sum_nbij' (fun r => m - r) (fun r => m - r)
  · intro r hr; simp at hr ⊢
  · intro r hr; simp at hr ⊢
  · intro r hr; simp at hr; omega
  · intro r hr; simp at hr; omega
  · intro r hr
    simp at hr
    have hsymm : Nat.choose m (m - r) = Nat.choose m r := Nat.choose_symm (by omega)
    have hsub : m - (m - r) = r := by omega
    rw [hsymm, hsub]
    ring

lemma binomConv_add_left (u₁ u₂ v : ℕ → ℝ) (m : ℕ) :
    binomConv (fun r => u₁ r + u₂ r) v m = binomConv u₁ v m + binomConv u₂ v m := by
  unfold binomConv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _; ring

lemma sum_range_succ_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), f r = f 0 + ∑ q ∈ Finset.range m, f (q + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma choose_mul_choose_identity {m j q : ℕ} (hjq : j + q ≤ m) :
    Nat.choose m (j + q) * Nat.choose (j + q) j =
      Nat.choose m j * Nat.choose (m - j) q := by
  have hpos : 0 < Nat.factorial j * Nat.factorial q * Nat.factorial (m - j - q) :=
    mul_pos (mul_pos (Nat.factorial_pos j) (Nat.factorial_pos q)) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hjq
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j q)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : q ≤ m - j)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
  have hsub1 : m - (j + q) = m - j - q := by omega
  have hsub2 : j + q - j = q := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  calc
    Nat.choose m (j + q) * Nat.choose (j + q) j *
        (Nat.factorial j * Nat.factorial q * Nat.factorial (m - j - q))
        = Nat.choose m (j + q) * (Nat.choose (j + q) j * Nat.factorial j * Nat.factorial q) *
            Nat.factorial (m - j - q) := by ring
    _ = Nat.choose m (j + q) * Nat.factorial (j + q) * Nat.factorial (m - j - q) := by rw [h2]
    _ = Nat.factorial m := h1
    _ = Nat.choose m j * Nat.factorial j * Nat.factorial (m - j) := h4.symm
    _ = Nat.choose m j * Nat.factorial j *
          (Nat.choose (m - j) q * Nat.factorial q * Nat.factorial (m - j - q)) := by rw [h3]
    _ = Nat.choose m j * Nat.choose (m - j) q *
          (Nat.factorial j * Nat.factorial q * Nat.factorial (m - j - q)) := by ring

lemma sum_range_le_extend {deg m : ℕ} (hm : m ≤ deg) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (m + 1), f r =
      ∑ r ∈ Finset.range (deg + 1), if r ≤ m then f r else 0 := by
  have hflt : (Finset.range (deg + 1)).filter (fun r => r ≤ m) = Finset.range (m + 1) := by
    ext r; simp; omega
  rw [← Finset.sum_filter, hflt]

lemma binomConv_assoc (u v w : ℕ → ℝ) (m : ℕ) :
    binomConv (binomConv u v) w m = binomConv u (binomConv v w) m := by
  unfold binomConv
  have hL :
      (∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : ℝ) *
          (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * u j * v (r - j)) * w (m - r)) =
      ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        if j ≤ r then (Nat.choose m r : ℝ) * (Nat.choose r j : ℝ) * u j * v (r - j) * w (m - r)
        else 0 := by
    calc
      (∑ r ∈ Finset.range (m + 1),
          (Nat.choose m r : ℝ) *
            (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * u j * v (r - j)) * w (m - r))
          = ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
              if j ≤ r then
                (Nat.choose m r : ℝ) * (Nat.choose r j : ℝ) * u j * v (r - j) * w (m - r)
              else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            have hrm : r ≤ m := by simp at hr; omega
            have hleft : (Nat.choose m r : ℝ) *
                (∑ j ∈ Finset.range (m + 1),
                  if j ≤ r then (Nat.choose r j : ℝ) * u j * v (r - j) else 0) =
                ∑ j ∈ Finset.range (m + 1),
                  (Nat.choose m r : ℝ) *
                    (if j ≤ r then (Nat.choose r j : ℝ) * u j * v (r - j) else 0) :=
              Finset.mul_sum _ _ _
            rw [sum_range_le_extend hrm, hleft, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hjr : j ≤ r
            · simp only [hjr, ↓reduceIte]; ring
            · simp [hjr]
      _ = _ := Finset.sum_comm
  rw [hL]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by simp at hj; omega
  rw [Finset.mul_sum]
  have hflt :
      (∑ r ∈ Finset.range (m + 1),
        if j ≤ r then (Nat.choose m r : ℝ) * (Nat.choose r j : ℝ) * u j * v (r - j) * w (m - r)
        else 0) =
      ∑ r ∈ (Finset.range (m + 1)).filter (fun r => j ≤ r),
        (Nat.choose m r : ℝ) * (Nat.choose r j : ℝ) * u j * v (r - j) * w (m - r) := by
    rw [Finset.sum_filter]
  rw [hflt]
  apply Finset.sum_nbij' (fun r => r - j) (fun q => j + q)
  · intro r hr; simp at hr ⊢; omega
  · intro q hq; simp at hq ⊢; omega
  · intro r hr; simp at hr; omega
  · intro q hq; simp at hq; omega
  · intro r hr
    simp at hr
    set q := r - j
    have hr_eq : r = j + q := by omega
    have hjq : j + q ≤ m := by omega
    have hch : (Nat.choose m (j + q) : ℝ) * (Nat.choose (j + q) j : ℝ) =
        (Nat.choose m j : ℝ) * (Nat.choose (m - j) q : ℝ) := by
      exact_mod_cast choose_mul_choose_identity hjq
    have hsub : m - (j + q) = m - j - q := by omega
    rw [hr_eq, hsub]
    calc
      (Nat.choose m (j + q) : ℝ) * (Nat.choose (j + q) j : ℝ) * u j * v q * w (m - j - q)
          = ((Nat.choose m j : ℝ) * (Nat.choose (m - j) q : ℝ)) * u j * v q * w (m - j - q) := by
            rw [hch]
      _ = (Nat.choose m j : ℝ) * u j * ((Nat.choose (m - j) q : ℝ) * v q * w (m - j - q)) := by
            ring

/-- Discrete Leibniz rule for binomial convolution:
`(u ⋆ v)_{m+1} = (S u ⋆ v)_m + (u ⋆ S v)_m` where `(S u)_r = u_{r+1}`. -/
lemma binomConv_succ (u v : ℕ → ℝ) (m : ℕ) :
    binomConv u v (m + 1) =
      binomConv (fun r => u (r + 1)) v m + binomConv u (fun r => v (r + 1)) m := by
  unfold binomConv
  rw [Finset.sum_range_succ _ (m + 1), sum_range_succ_shift _ m]
  rw [Finset.sum_range_succ _ m, sum_range_succ_shift (fun r => (Nat.choose m r : ℝ) * u r * _) m]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one,
    one_mul]
  have hmid :
      (∑ q ∈ Finset.range m,
        (Nat.choose (m + 1) (q + 1) : ℝ) * u (q + 1) * v (m + 1 - (q + 1))) =
      (∑ q ∈ Finset.range m, (Nat.choose m q : ℝ) * u (q + 1) * v (m - q)) +
      (∑ q ∈ Finset.range m, (Nat.choose m (q + 1) : ℝ) * u (q + 1) * v (m - (q + 1) + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hqm : q < m := Finset.mem_range.mp hq
    have hsub1 : m + 1 - (q + 1) = m - q := by omega
    have hsub2 : m - (q + 1) + 1 = m - q := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ m q]
    push_cast
    ring
  rw [hmid]
  ring

/-- Cumulant-to-moment recurrence predicate `(2.11)`. -/
def SatisfiesCumulantRec (κ u : ℕ → ℝ) : Prop :=
  u 0 = 1 ∧ ∀ m : ℕ, u (m + 1) = binomConv (fun k => (Nat.factorial k : ℝ) * κ (k + 1)) u m

lemma satisfiesCumulantRec_rawMomentSeq {n : ℕ} (α t : Fin n → ℝ) :
    SatisfiesCumulantRec (fun r => ∑ i : Fin n, α i * (t i) ^ r) (rawMomentSeq α t) := by
  refine ⟨by simp [rawMomentSeq], fun m => ?_⟩
  unfold rawMomentSeq binomConv
  apply Finset.sum_congr rfl
  intro k _; ring

lemma satisfiesCumulantRec_unique {κ₁ κ₂ u v : ℕ → ℝ}
    (hκ : ∀ r : ℕ, 1 ≤ r → κ₁ r = κ₂ r)
    (hu : SatisfiesCumulantRec κ₁ u) (hv : SatisfiesCumulantRec κ₂ v) :
    ∀ m : ℕ, u m = v m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [hu.1, hv.1]
    | succ m =>
      rw [hu.2 m, hv.2 m]
      unfold binomConv
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by simp at hk; omega
      dsimp only
      rw [hκ (k + 1) (by omega), ih (m - k) (by omega)]

lemma satisfiesCumulantRec_binomConv {κ₁ κ₂ u v : ℕ → ℝ}
    (hu : SatisfiesCumulantRec κ₁ u) (hv : SatisfiesCumulantRec κ₂ v) :
    SatisfiesCumulantRec (fun r => κ₁ r + κ₂ r) (binomConv u v) := by
  refine ⟨by rw [binomConv_zero, hu.1, hv.1, mul_one], fun m => ?_⟩
  set K₁ : ℕ → ℝ := fun k => (Nat.factorial k : ℝ) * κ₁ (k + 1)
  set K₂ : ℕ → ℝ := fun k => (Nat.factorial k : ℝ) * κ₂ (k + 1)
  have hK : (fun k => (Nat.factorial k : ℝ) * (κ₁ (k + 1) + κ₂ (k + 1))) =
      fun k => K₁ k + K₂ k := by ext k; dsimp [K₁, K₂]; ring
  rw [binomConv_succ, hK, binomConv_add_left]
  have hu' : (fun r => u (r + 1)) = binomConv K₁ u := funext hu.2
  have hv' : (fun r => v (r + 1)) = binomConv K₂ v := funext hv.2
  rw [hu', hv', binomConv_assoc K₁ u v]
  congr 1
  calc
    binomConv u (binomConv K₂ v) m
        = binomConv (binomConv K₂ v) u m := binomConv_comm _ _ _
    _ = binomConv K₂ (binomConv v u) m := binomConv_assoc K₂ v u m
    _ = binomConv K₂ (binomConv u v) m := by
          have huv : binomConv v u = binomConv u v := funext (binomConv_comm v u)
          rw [huv]

/-- Single-component Gamma moment sequence `gammaSeq a s k = (a)_k * s^k`. -/
def gammaSeq (a s : ℝ) (k : ℕ) : ℝ :=
  risingFact a k * s ^ k

lemma choose_succ_mul_fact (m q : ℕ) :
    (Nat.choose (m + 1) (q + 1) : ℝ) * (Nat.factorial (q + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m q : ℝ) * (Nat.factorial q : ℝ) := by
  have h1 : (Nat.choose (m + 1) (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m q : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m q).symm
  have h2 : (Nat.factorial (q + 1) : ℝ) = ((q + 1 : ℕ) : ℝ) * (Nat.factorial q : ℝ) := by
    exact_mod_cast Nat.factorial_succ q
  rw [h2, ← mul_assoc, h1]

lemma risingFact_cumulant_rec (a : ℝ) (m : ℕ) :
    risingFact a (m + 1) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * a * risingFact a (m - k) := by
  induction m with
  | zero => simp [risingFact]
  | succ m ih =>
    rw [sum_range_succ_shift _ (m + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, one_mul, Nat.sub_zero]
    have htail :
        (∑ q ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (q + 1) : ℝ) * (Nat.factorial (q + 1) : ℝ) * a *
            risingFact a (m + 1 - (q + 1))) =
        ((m + 1 : ℕ) : ℝ) * risingFact a (m + 1) := by
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      have hcf := choose_succ_mul_fact m q
      have hsub : m + 1 - (q + 1) = m - q := by omega
      rw [hsub, hcf]
      ring
    rw [htail, risingFact_succ a (m + 1)]
    push_cast
    ring

lemma satisfiesCumulantRec_gammaSeq (a s : ℝ) :
    SatisfiesCumulantRec (fun r => a * s ^ r) (gammaSeq a s) := by
  refine ⟨by simp [gammaSeq], fun m => ?_⟩
  unfold gammaSeq binomConv
  rw [risingFact_cumulant_rec a m, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by simp at hk; omega
  have hpow : s ^ (m + 1) = s ^ (k + 1) * s ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  ring

/-- Chu–Vandermonde identity via cumulant-recurrence uniqueness:
`gammaSeq (a + b) s m = (gammaSeq a s ⋆ gammaSeq b s)_m`. -/
theorem gammaSeq_add (a b s : ℝ) (m : ℕ) :
    gammaSeq (a + b) s m = binomConv (gammaSeq a s) (gammaSeq b s) m := by
  apply satisfiesCumulantRec_unique (fun r _ => by ring)
    (satisfiesCumulantRec_gammaSeq (a + b) s)
    (satisfiesCumulantRec_binomConv (satisfiesCumulantRec_gammaSeq a s)
      (satisfiesCumulantRec_gammaSeq b s))

lemma exists_subset_momentSeq {n : ℕ} (S : Finset (Fin n)) (α t : Fin n → ℝ) :
    ∃ U : ℕ → ℝ, SatisfiesCumulantRec (fun r => ∑ j ∈ S, α j * (t j) ^ r) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun k => if k = 0 then 1 else 0, ⟨by simp, fun m => ?_⟩⟩
    simp [binomConv]
  | @insert j S hj ih =>
    rcases ih with ⟨U, hU⟩
    refine ⟨binomConv (gammaSeq (α j) (t j)) U, ?_⟩
    have hcomb := satisfiesCumulantRec_binomConv (satisfiesCumulantRec_gammaSeq (α j) (t j)) hU
    have heq_κ : (fun r => α j * (t j) ^ r + ∑ i ∈ S, α i * (t i) ^ r) =
        fun r => ∑ i ∈ insert j S, α i * (t i) ^ r := by
      ext r; rw [Finset.sum_insert hj]
    rwa [heq_κ] at hcomb

/-- **Corollary 3.3, Equation (3.10)**: For every order `m : ℕ` and every nonempty proper subset
`S ⊂ [n]`, `M_m(t^S)` depends on `(α_1, ..., α_n)` and `S` solely through `(A, P_S)` via the
exact two-component Gamma/Beta expansion
`∑_{r=0}^m C(m, r) (A P_S)_r (A (1 - P_S))_{m - r} (τ_+^S)^r (τ_-^S)^{m - r}`. -/
theorem twoLevel_rawMoment_beta_formula {n : ℕ} [NeZero n] (d : DirichletParams n)
    {S : Finset (Fin n)} (_hS : IsProperNonempty S) (m : ℕ) :
    let w := d.toWeights
    let P := subsetMass w S
    rawMomentSeq d.α (twoLevelVec w S) m =
      ∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : ℝ) * risingFact (d.A * P) r * risingFact (d.A * (1 - P)) (m - r) *
          (tauPlus w S) ^ r * (tauMinus w S) ^ (m - r) := by
  intro w P
  have hCompl : subsetMass w Sᶜ = 1 - P := by linarith [subsetMass_Compl w S]
  have hcum : ∀ r : ℕ, 1 ≤ r →
      (∑ i : Fin n, d.α i * (twoLevelVec w S i) ^ r) =
      (d.A * P) * (tauPlus w S) ^ r + (d.A * (1 - P)) * (tauMinus w S) ^ r := by
    intro r _
    rw [sum_α_pow_eq_A_mul_mu]
    unfold weightedMu twoLevelVec
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ r) =
        P * (tauPlus w S) ^ r := by
      calc
        (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ r)
            = ∑ i ∈ S, w.p i * (tauPlus w S) ^ r :=
              Finset.sum_congr rfl (fun i hi => by simp [hi])
        _ = P * (tauPlus w S) ^ r := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ r) =
        (1 - P) * (tauMinus w S) ^ r := by
      calc
        (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ r)
            = ∑ i ∈ Sᶜ, w.p i * (tauMinus w S) ^ r :=
              Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
        _ = (1 - P) * (tauMinus w S) ^ r := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
    rw [hs1, hs2]; ring
  have heq := satisfiesCumulantRec_unique hcum
    (satisfiesCumulantRec_rawMomentSeq d.α (twoLevelVec w S))
    (satisfiesCumulantRec_binomConv
      (satisfiesCumulantRec_gammaSeq (d.A * P) (tauPlus w S))
      (satisfiesCumulantRec_gammaSeq (d.A * (1 - P)) (tauMinus w S))) m
  rw [heq]
  unfold binomConv gammaSeq
  apply Finset.sum_congr rfl
  intro r _; ring

/-! ### Part 2: Master derivative identity, Lemma 3.1, and iterated derivatives of `g_t(s)` -/

/-- Master derivative identity for `(U ⋆ gammaSeq a s)_{m+1}`:
`(d/ds) (U ⋆ gammaSeq a s)_{m+1} = (m + 1) * a * (U ⋆ gammaSeq (a + 1) s)_m`. -/
lemma hasDerivAt_binomConv_gammaSeq (U : ℕ → ℝ) (a : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun s => binomConv U (gammaSeq a s) (m + 1))
      (((m + 1 : ℕ) : ℝ) * a * binomConv U (gammaSeq (a + 1) x) m) x := by
  have hcomm : (fun s => binomConv U (gammaSeq a s) (m + 1)) =
      fun s => ∑ r ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) r : ℝ) * risingFact a r * U (m + 1 - r) * s ^ r := by
    ext s
    rw [binomConv_comm]
    unfold binomConv gammaSeq
    apply Finset.sum_congr rfl
    intro r _; ring
  rw [hcomm]
  have hsum : HasDerivAt
      (fun s => ∑ r ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) r : ℝ) * risingFact a r * U (m + 1 - r) * s ^ r)
      (∑ r ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) r : ℝ) * risingFact a r * U (m + 1 - r) *
          ((r : ℝ) * x ^ (r - 1) * 1)) x := by
    apply HasDerivAt.fun_sum
    intro r _
    exact ((hasDerivAt_id x).fun_pow r).const_mul _
  convert hsum using 1
  rw [sum_range_succ_shift _ (m + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, mul_one]
  rw [binomConv_comm, binomConv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hchoose : (Nat.choose (m + 1) (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m q : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m q).symm
  have hsub : m + 1 - (q + 1) = m - q := by omega
  rw [hsub, Nat.add_sub_cancel, risingFact_succ_left a q]
  unfold gammaSeq
  calc
    ((m + 1 : ℕ) : ℝ) * a * ((Nat.choose m q : ℝ) * (risingFact (a + 1) q * x ^ q) * U (m - q))
        = (((m + 1 : ℕ) : ℝ) * (Nat.choose m q : ℝ)) * (a * risingFact (a + 1) q) *
            U (m - q) * x ^ q := by ring
    _ = ((Nat.choose (m + 1) (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ)) *
          (a * risingFact (a + 1) q) * U (m - q) * x ^ q := by rw [← hchoose]
    _ = (Nat.choose (m + 1) (q + 1) : ℝ) * (a * risingFact (a + 1) q) * U (m - q) *
          (↑(q + 1) * x ^ q) := by push_cast; ring

/-- Rescaled moment objective `F_m(t) = (1 / m) E[(tᵀ C)^m] = M_m(t) / (m * (A)_m)`. -/
def rescaledMoment {n : ℕ} (d : DirichletParams n) (m : ℕ) (t : Fin n → ℝ) : ℝ :=
  (1 / ((m : ℝ) * risingFact d.A m)) * rawMomentSeq d.α t m

/-- Size-biased polynomial `g_t(s) = E[(tᵀ C^(i))^{m-1}|_{t_i = s}]` (`Lemma 3.1`), defined for
`m ≥ 1` via `(M(t) ⋆ gammaSeq 1 s)_{m - 1} / (A + 1)_{m - 1}`. -/
def sizeBiasPoly {n : ℕ} (d : DirichletParams n) (m : ℕ) (t : Fin n → ℝ) (s : ℝ) : ℝ :=
  (1 / risingFact (d.A + 1) (m - 1)) * binomConv (rawMomentSeq d.α t) (gammaSeq 1 s) (m - 1)

/-- **Lemma 3.1, Equation (3.4)**: Coordinate partial derivative
`∂_{t_i} F_{k+1}(t) = p_i * g_t(t_i)` for all `k : ℕ`, `α ∈ ℝ_{>0}^n`, and `t ∈ ℝ^n`. -/
theorem lemma_3_1_partial_deriv {n : ℕ} [NeZero n] (d : DirichletParams n)
    (k : ℕ) (t : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun x => rescaledMoment d (k + 1) (Function.update t i x))
      (d.toWeights.p i * sizeBiasPoly d (k + 1) t (t i)) (t i) := by
  classical
  obtain ⟨U, hU⟩ := exists_subset_momentSeq (Finset.univ.erase i) d.α t
  have hsplit_univ : ∀ f : Fin n → ℝ,
      (∑ j : Fin n, f j) = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  have hdecomp : ∀ x : ℝ,
      rawMomentSeq d.α (Function.update t i x) (k + 1) =
        binomConv U (gammaSeq (d.α i) x) (k + 1) := by
    intro x
    apply satisfiesCumulantRec_unique _
      (satisfiesCumulantRec_rawMomentSeq d.α (Function.update t i x))
      (satisfiesCumulantRec_binomConv hU (satisfiesCumulantRec_gammaSeq (d.α i) x))
    intro r _
    rw [hsplit_univ]
    simp only [Function.update_self]
    have hrest : (∑ j ∈ Finset.univ.erase i, d.α j * (Function.update t i x j) ^ r) =
        ∑ j ∈ Finset.univ.erase i, d.α j * (t j) ^ r := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
    rw [hrest, add_comm]
  have hraw : HasDerivAt (fun x => rawMomentSeq d.α (Function.update t i x) (k + 1))
      (((k + 1 : ℕ) : ℝ) * d.α i * binomConv U (gammaSeq (d.α i + 1) (t i)) k) (t i) := by
    simp_rw [hdecomp]
    exact hasDerivAt_binomConv_gammaSeq U (d.α i) k (t i)
  have hchu : binomConv U (gammaSeq (d.α i + 1) (t i)) k =
      binomConv (rawMomentSeq d.α t) (gammaSeq 1 (t i)) k := by
    have h1 : gammaSeq (d.α i + 1) (t i) =
        binomConv (gammaSeq (d.α i) (t i)) (gammaSeq 1 (t i)) :=
      funext (gammaSeq_add (d.α i) 1 (t i))
    have h2 : rawMomentSeq d.α t = binomConv U (gammaSeq (d.α i) (t i)) := by
      ext m
      exact satisfiesCumulantRec_unique (fun r _ => by rw [hsplit_univ, add_comm])
        (satisfiesCumulantRec_rawMomentSeq d.α t)
        (satisfiesCumulantRec_binomConv hU (satisfiesCumulantRec_gammaSeq (d.α i) (t i))) m
    rw [h1, ← binomConv_assoc, ← h2]
  unfold rescaledMoment sizeBiasPoly
  simp only [Nat.add_sub_cancel]
  have hscaled := hraw.const_mul (1 / (((k + 1 : ℕ) : ℝ) * risingFact d.A (k + 1)))
  convert hscaled using 1
  rw [hchu, risingFact_succ_left d.A k, d.α_eq_A_mul_p i]
  have hA_ne : d.A ≠ 0 := d.A_pos.ne'
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hr_ne : risingFact (d.A + 1) k ≠ 0 :=
    (risingFact_pos (by linarith [d.A_pos]) k).ne'
  push_cast
  field_simp [hA_ne, hk_ne, hr_ne]

/-- Stationarity of `t ∈ ℳ_p` for `F_m|_{ℳ_p}` (`Equation (3.5)`). -/
def IsMomentStationary {n : ℕ} [NeZero n] (d : DirichletParams n) (m : ℕ) (t : Fin n → ℝ) : Prop :=
  t ∈ WeightedSphere d.toWeights ∧
    ∃ ℓ β : ℝ, ∀ i : Fin n, sizeBiasPoly d m t (t i) - ℓ * t i - β = 0

/-- Euler homogeneity identity `∑_i p_i t_i g_t(t_i) = m F_m(t)` (`Lemma 3.1`). -/
lemma euler_sum_sizeBiasPoly {n : ℕ} [NeZero n] (d : DirichletParams n)
    (k : ℕ) (t : Fin n → ℝ) :
    (∑ i : Fin n, d.toWeights.p i * t i * sizeBiasPoly d (k + 1) t (t i)) =
      ((k + 1 : ℕ) : ℝ) * rescaledMoment d (k + 1) t := by
  unfold sizeBiasPoly rescaledMoment
  simp only [Nat.add_sub_cancel]
  have hsum_raw :
      (∑ i : Fin n, d.α i * t i * binomConv (rawMomentSeq d.α t) (gammaSeq 1 (t i)) k) =
      rawMomentSeq d.α t (k + 1) := by
    calc
      (∑ i : Fin n, d.α i * t i * binomConv (rawMomentSeq d.α t) (gammaSeq 1 (t i)) k)
          = ∑ i : Fin n, ∑ r ∈ Finset.range (k + 1),
              (Nat.choose k r : ℝ) * (Nat.factorial r : ℝ) *
                (d.α i * (t i) ^ (r + 1)) * rawMomentSeq d.α t (k - r) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [binomConv_comm, binomConv, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            unfold gammaSeq
            rw [risingFact_one_eq_factorial, pow_succ']
            ring
      _ = ∑ r ∈ Finset.range (k + 1),
            (Nat.choose k r : ℝ) * (Nat.factorial r : ℝ) *
              (∑ i : Fin n, d.α i * (t i) ^ (r + 1)) * rawMomentSeq d.α t (k - r) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            have hleft : (Nat.choose k r : ℝ) * (Nat.factorial r : ℝ) *
                (∑ i : Fin n, d.α i * (t i) ^ (r + 1)) =
                ∑ i : Fin n, (Nat.choose k r : ℝ) * (Nat.factorial r : ℝ) *
                  (d.α i * (t i) ^ (r + 1)) := Finset.mul_sum _ _ _
            rw [hleft, Finset.sum_mul]
      _ = rawMomentSeq d.α t (k + 1) := by
            rw [(satisfiesCumulantRec_rawMomentSeq d.α t).2 k]
            unfold binomConv
            apply Finset.sum_congr rfl
            intro r _; dsimp only; ring
  have hp_eq : ∀ i : Fin n, d.toWeights.p i = d.α i / d.A := fun _ => rfl
  have hA_ne : d.A ≠ 0 := d.A_pos.ne'
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hr_ne : risingFact (d.A + 1) k ≠ 0 := (risingFact_pos (by linarith [d.A_pos]) k).ne'
  calc
    (∑ i : Fin n, d.toWeights.p i * t i *
        (1 / risingFact (d.A + 1) k * binomConv (rawMomentSeq d.α t) (gammaSeq 1 (t i)) k))
        = (1 / (d.A * risingFact (d.A + 1) k)) *
            ∑ i : Fin n, d.α i * t i * binomConv (rawMomentSeq d.α t) (gammaSeq 1 (t i)) k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hp_eq i]
          field_simp [hA_ne, hr_ne]
    _ = (1 / risingFact d.A (k + 1)) * rawMomentSeq d.α t (k + 1) := by
          rw [hsum_raw, risingFact_succ_left d.A k]
    _ = ((k + 1 : ℕ) : ℝ) *
          (1 / (↑(k + 1) * risingFact d.A (k + 1)) * rawMomentSeq d.α t (k + 1)) := by
          have hr1_ne : risingFact d.A (k + 1) ≠ 0 := (risingFact_pos d.A_pos (k + 1)).ne'
          push_cast at hk_ne ⊢
          field_simp [hk_ne, hr1_ne]

/-- **Lemma 3.1 (`Euler multiplier identity`, Equation (3.5))**: At any stationary point `t ∈ ℳ_p`
with `g_t(t_i) - ℓ t_i - β = 0`, the Lagrange multiplier satisfies `ℓ = m F_m(t)`. -/
theorem lemma_3_1_multiplier_eq {n : ℕ} [NeZero n] (d : DirichletParams n)
    {m : ℕ} (hm : 1 ≤ m) {t : Fin n → ℝ} (ht : t ∈ WeightedSphere d.toWeights)
    {ℓ β : ℝ} (hkkt : ∀ i : Fin n, sizeBiasPoly d m t (t i) - ℓ * t i - β = 0) :
    ℓ = (m : ℝ) * rescaledMoment d m t := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rcases ht with ⟨h1, h2⟩
  have hzero : ∑ i : Fin n, d.toWeights.p i * t i *
      (sizeBiasPoly d (k + 1) t (t i) - ℓ * t i - β) = 0 := by
    simp [hkkt]
  have hexp :
      (∑ i : Fin n, d.toWeights.p i * t i *
        (sizeBiasPoly d (k + 1) t (t i) - ℓ * t i - β)) =
      (∑ i : Fin n, d.toWeights.p i * t i * sizeBiasPoly d (k + 1) t (t i)) -
      ℓ * weightedNormSq d.toWeights t -
      β * weightedInner d.toWeights t (fun _ => 1) := by
    unfold weightedNormSq weightedInner
    calc
      ∑ i : Fin n, d.toWeights.p i * t i * (sizeBiasPoly d (k + 1) t (t i) - ℓ * t i - β)
          = ∑ i : Fin n,
              (d.toWeights.p i * t i * sizeBiasPoly d (k + 1) t (t i) -
               ℓ * (d.toWeights.p i * t i * t i) -
               β * (d.toWeights.p i * t i * 1)) := by
            apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, euler_sum_sizeBiasPoly, h1, h2] at hzero
  push_cast at hzero ⊢
  linarith

/-! ### Part 3: Iterated derivatives of `sizeBiasPoly` and Gamma moment positivity -/

lemma differentiable_binomConv_gammaSeq (U : ℕ → ℝ) (a : ℝ) (m : ℕ) :
    Differentiable ℝ (fun s => binomConv U (gammaSeq a s) m) := by
  cases m with
  | zero =>
    have hconst : (fun s => binomConv U (gammaSeq a s) 0) = fun _ => U 0 := by
      ext s; simp [binomConv, gammaSeq]
    rw [hconst]
    exact differentiable_const _
  | succ m =>
    intro s
    exact (hasDerivAt_binomConv_gammaSeq U a m s).differentiableAt

lemma differentiable_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (m : ℕ) (t : Fin n → ℝ) :
    Differentiable ℝ (sizeBiasPoly d m t) := by
  unfold sizeBiasPoly
  exact (differentiable_binomConv_gammaSeq (rawMomentSeq d.α t) 1 (m - 1)).const_mul _

lemma deriv1_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (k : ℕ) (t : Fin n → ℝ) :
    deriv (sizeBiasPoly d (k + 2) t) =
      fun s => (((k + 1 : ℕ) : ℝ) / risingFact (d.A + 1) (k + 1)) *
        binomConv (rawMomentSeq d.α t) (gammaSeq 2 s) k := by
  ext s
  have hk2 : k + 2 - 1 = k + 1 := by omega
  have hfun : sizeBiasPoly d (k + 2) t =
      fun s => (1 / risingFact (d.A + 1) (k + 1)) *
        binomConv (rawMomentSeq d.α t) (gammaSeq 1 s) (k + 1) := by
    ext x; unfold sizeBiasPoly; rw [hk2]
  rw [hfun]
  have hd := (hasDerivAt_binomConv_gammaSeq (rawMomentSeq d.α t) 1 k s).const_mul
    (1 / risingFact (d.A + 1) (k + 1))
  rw [hd.deriv]
  norm_num; ring

lemma deriv2_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (k : ℕ) (t : Fin n → ℝ) :
    deriv (deriv (sizeBiasPoly d (k + 3) t)) =
      fun s => (2 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / risingFact (d.A + 1) (k + 2)) *
        binomConv (rawMomentSeq d.α t) (gammaSeq 3 s) k := by
  rw [deriv1_sizeBiasPoly d (k + 1) t]
  ext s
  have hd := (hasDerivAt_binomConv_gammaSeq (rawMomentSeq d.α t) 2 k s).const_mul
    ((((k + 2 : ℕ) : ℝ) / risingFact (d.A + 1) (k + 2)))
  rw [hd.deriv]
  norm_num; ring

lemma deriv3_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (k : ℕ) (t : Fin n → ℝ) :
    deriv (deriv (deriv (sizeBiasPoly d (k + 4) t))) =
      fun s =>
        (6 * ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) /
          risingFact (d.A + 1) (k + 3)) *
        binomConv (rawMomentSeq d.α t) (gammaSeq 4 s) k := by
  rw [deriv2_sizeBiasPoly d (k + 1) t]
  ext s
  have hd := (hasDerivAt_binomConv_gammaSeq (rawMomentSeq d.α t) 3 k s).const_mul
    ((2 * ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / risingFact (d.A + 1) (k + 3)))
  rw [hd.deriv]
  norm_num; ring

lemma differentiable_deriv1_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (k : ℕ) (t : Fin n → ℝ) :
    Differentiable ℝ (deriv (sizeBiasPoly d (k + 2) t)) := by
  rw [deriv1_sizeBiasPoly]
  exact (differentiable_binomConv_gammaSeq _ 2 k).const_mul _

lemma differentiable_deriv2_sizeBiasPoly {n : ℕ} (d : DirichletParams n) (k : ℕ) (t : Fin n → ℝ) :
    Differentiable ℝ (deriv (deriv (sizeBiasPoly d (k + 3) t))) := by
  rw [deriv2_sizeBiasPoly]
  exact (differentiable_binomConv_gammaSeq _ 3 k).const_mul _

/-- Univariate polynomial evaluation `P(y) = ∑_{k=0}^{deg} c_k y^k`. -/
def evalPoly (deg : ℕ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (deg + 1), c k * y ^ k

/-- Real moment-sequence positivity: linear expectation of every globally nonnegative univariate
polynomial is nonnegative. -/
def IsRealMomentSeq (u : ℕ → ℝ) : Prop :=
  ∀ (deg : ℕ) (c : ℕ → ℝ), (∀ y : ℝ, 0 ≤ evalPoly deg c y) →
    0 ≤ ∑ k ∈ Finset.range (deg + 1), c k * u k

lemma gamma_add_nat {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + (k : ℝ)) = Real.Gamma a * risingFact a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : a + (k : ℝ) ≠ 0 := by positivity
    have hshift : a + ((k + 1 : ℕ) : ℝ) = (a + (k : ℝ)) + 1 := by push_cast; ring
    rw [hshift, Real.Gamma_add_one hpos, ih, risingFact_succ]
    ring

/-- Every 1D scaled Gamma moment sequence `k ↦ (a)_k s^k` (`a > 0`) satisfies `IsRealMomentSeq`,
proved directly from Euler's Gamma integral `Real.Gamma_eq_integral`. -/
lemma isRealMomentSeq_gammaSeq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IsRealMomentSeq (gammaSeq a s) := by
  intro deg c hpoly
  let f : ℕ → ℝ → ℝ := fun k x => (c k * s ^ k) * (Real.exp (-x) * x ^ (a + (k : ℝ) - 1))
  have hf_int : ∀ k ∈ Finset.range (deg + 1),
      MeasureTheory.IntegrableOn (f k) (Set.Ioi (0 : ℝ)) := by
    intro k _
    have hak : 0 < a + (k : ℝ) := by positivity
    exact (Real.GammaIntegral_convergent hak).const_mul (c k * s ^ k)
  have hf_val : ∀ k : ℕ,
      (∫ x in Set.Ioi (0 : ℝ), f k x) = Real.Gamma a * (c k * gammaSeq a s k) := by
    intro k
    have hak : 0 < a + (k : ℝ) := by positivity
    dsimp [f]
    rw [MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral hak, gamma_add_nat ha k]
    unfold gammaSeq
    ring
  have hsum_int :
      Real.Gamma a * (∑ k ∈ Finset.range (deg + 1), c k * gammaSeq a s k) =
        ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (deg + 1), f k x := by
    rw [MeasureTheory.integral_finsetSum _ hf_int, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; exact (hf_val k).symm
  have hae_nonneg :
      0 ≤ᵐ[MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))]
        fun x => ∑ k ∈ Finset.range (deg + 1), f k x := by
    refine Filter.eventually_of_mem (MeasureTheory.self_mem_ae_restrict measurableSet_Ioi) ?_
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hrewrite :
        (∑ k ∈ Finset.range (deg + 1), f k x) =
        Real.exp (-x) * x ^ (a - 1) * evalPoly deg c (s * x) := by
      unfold evalPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      have hrpow : x ^ (a + (k : ℝ) - 1) = x ^ (a - 1) * x ^ k := by
        have h1 : a + (k : ℝ) - 1 = (a - 1) + (k : ℝ) := by ring
        rw [h1, Real.rpow_add hx_pos (a - 1) (k : ℝ), Real.rpow_natCast]
      rw [hrpow, mul_pow]
      ring
    change 0 ≤ ∑ k ∈ Finset.range (deg + 1), f k x
    rw [hrewrite]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx_pos.le _))
      (hpoly (s * x))
  have hint_nonneg : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (deg + 1), f k x :=
    MeasureTheory.integral_nonneg_of_ae hae_nonneg
  rw [← hsum_int] at hint_nonneg
  exact (mul_nonneg_iff_of_pos_left (Real.Gamma_pos_of_pos ha)).mp hint_nonneg

/-- Binomial convolution preserves `IsRealMomentSeq`. -/
lemma isRealMomentSeq_binomConv {u v : ℕ → ℝ}
    (hu : IsRealMomentSeq u) (hv : IsRealMomentSeq v) :
    IsRealMomentSeq (binomConv u v) := by
  intro deg c hpoly
  let dx : ℝ → ℕ → ℝ := fun x q =>
    ∑ m ∈ Finset.range (deg + 1),
      if q ≤ m then c m * (Nat.choose m (m - q) : ℝ) * x ^ (m - q) else 0
  have hdx_poly : ∀ x y : ℝ, evalPoly deg (dx x) y = evalPoly deg c (x + y) := by
    intro x y
    unfold evalPoly
    calc
      ∑ q ∈ Finset.range (deg + 1), dx x q * y ^ q
          = ∑ q ∈ Finset.range (deg + 1), ∑ m ∈ Finset.range (deg + 1),
              if q ≤ m then c m * (Nat.choose m (m - q) : ℝ) * x ^ (m - q) * y ^ q else 0 := by
            apply Finset.sum_congr rfl
            intro q _
            dsimp [dx]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _
            by_cases hqm : q ≤ m <;> simp [hqm]
      _ = ∑ m ∈ Finset.range (deg + 1), ∑ q ∈ Finset.range (deg + 1),
            if q ≤ m then c m * (Nat.choose m (m - q) : ℝ) * x ^ (m - q) * y ^ q else 0 :=
            Finset.sum_comm
      _ = ∑ m ∈ Finset.range (deg + 1), c m * (x + y) ^ m := by
            apply Finset.sum_congr rfl
            intro m hm
            have hm_le : m ≤ deg := by simp at hm; omega
            rw [← sum_range_le_extend hm_le, add_comm x y, add_pow y x m, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq
            have hqm : q ≤ m := by simp at hq; omega
            rw [Nat.choose_symm hqm]
            ring
  let e : ℕ → ℝ := fun r =>
    ∑ m ∈ Finset.range (deg + 1),
      if r ≤ m then c m * (Nat.choose m r : ℝ) * v (m - r) else 0
  have he_nonneg : ∀ x : ℝ, 0 ≤ evalPoly deg e x := by
    intro x
    have hvx : 0 ≤ ∑ q ∈ Finset.range (deg + 1), dx x q * v q :=
      hv deg (dx x) (fun y => by rw [hdx_poly x y]; exact hpoly (x + y))
    have heq : evalPoly deg e x = ∑ q ∈ Finset.range (deg + 1), dx x q * v q := by
      unfold evalPoly
      calc
        ∑ r ∈ Finset.range (deg + 1), e r * x ^ r
            = ∑ r ∈ Finset.range (deg + 1), ∑ m ∈ Finset.range (deg + 1),
                if r ≤ m then c m * (Nat.choose m r : ℝ) * v (m - r) * x ^ r else 0 := by
              apply Finset.sum_congr rfl
              intro r _; dsimp [e]; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _; by_cases h : r ≤ m <;> simp [h]
        _ = ∑ m ∈ Finset.range (deg + 1), ∑ r ∈ Finset.range (deg + 1),
              if r ≤ m then c m * (Nat.choose m r : ℝ) * v (m - r) * x ^ r else 0 :=
              Finset.sum_comm
        _ = ∑ m ∈ Finset.range (deg + 1), ∑ q ∈ Finset.range (deg + 1),
              if q ≤ m then c m * (Nat.choose m (m - q) : ℝ) * x ^ (m - q) * v q else 0 := by
              apply Finset.sum_congr rfl
              intro m hm
              have hm_le : m ≤ deg := by simp at hm; omega
              rw [← sum_range_le_extend hm_le, ← sum_range_le_extend hm_le]
              apply Finset.sum_nbij' (fun r => m - r) (fun q => m - q)
              · intro r hr; simp at hr ⊢
              · intro q hq; simp at hq ⊢
              · intro r hr; simp at hr; omega
              · intro q hq; simp at hq; omega
              · intro r hr
                simp at hr
                have hsub : m - (m - r) = r := by omega
                rw [hsub]; ring
        _ = ∑ q ∈ Finset.range (deg + 1), dx x q * v q := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro q _; dsimp [dx]; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro m _; by_cases h : q ≤ m <;> simp [h]
    rwa [heq]
  have hu_e := hu deg e he_nonneg
  have hfinal : (∑ r ∈ Finset.range (deg + 1), e r * u r) =
      ∑ m ∈ Finset.range (deg + 1), c m * binomConv u v m := by
    calc
      ∑ r ∈ Finset.range (deg + 1), e r * u r
          = ∑ r ∈ Finset.range (deg + 1), ∑ m ∈ Finset.range (deg + 1),
              if r ≤ m then c m * (Nat.choose m r : ℝ) * v (m - r) * u r else 0 := by
            apply Finset.sum_congr rfl
            intro r _; dsimp [e]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _; by_cases h : r ≤ m <;> simp [h]
      _ = ∑ m ∈ Finset.range (deg + 1), ∑ r ∈ Finset.range (deg + 1),
            if r ≤ m then c m * (Nat.choose m r : ℝ) * v (m - r) * u r else 0 :=
            Finset.sum_comm
      _ = ∑ m ∈ Finset.range (deg + 1), c m * binomConv u v m := by
            apply Finset.sum_congr rfl
            intro m hm
            have hm_le : m ≤ deg := by simp at hm; omega
            rw [← sum_range_le_extend hm_le]
            unfold binomConv
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _; ring
  rwa [hfinal] at hu_e

/-- Every Dirichlet raw moment sequence `rawMomentSeq d.α t` satisfies `IsRealMomentSeq`. -/
lemma isRealMomentSeq_rawMomentSeq {n : ℕ} (d : DirichletParams n) (t : Fin n → ℝ) :
    IsRealMomentSeq (rawMomentSeq d.α t) := by
  classical
  have hS : ∀ S : Finset (Fin n),
      ∃ U : ℕ → ℝ, SatisfiesCumulantRec (fun r => ∑ j ∈ S, d.α j * (t j) ^ r) U ∧
        IsRealMomentSeq U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun k => if k = 0 then 1 else 0, ⟨by simp, fun m => by simp [binomConv]⟩, ?_⟩
      intro deg c hpoly
      have h0 : (∑ k ∈ Finset.range (deg + 1), c k * (if k = 0 then (1 : ℝ) else 0)) =
          evalPoly deg c 0 := by
        unfold evalPoly
        apply Finset.sum_congr rfl
        intro k _
        cases k with
        | zero => simp
        | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
      rw [h0]
      exact hpoly 0
    | @insert j S hj ih =>
      rcases ih with ⟨U, hU_rec, hU_pos⟩
      refine ⟨binomConv (gammaSeq (d.α j) (t j)) U, ?_,
        isRealMomentSeq_binomConv (isRealMomentSeq_gammaSeq (d.hα j) (t j)) hU_pos⟩
      have hcomb :=
        satisfiesCumulantRec_binomConv (satisfiesCumulantRec_gammaSeq (d.α j) (t j)) hU_rec
      have heq_κ : (fun r => d.α j * (t j) ^ r + ∑ i ∈ S, d.α i * (t i) ^ r) =
          fun r => ∑ i ∈ insert j S, d.α i * (t i) ^ r := by
        ext r; rw [Finset.sum_insert hj]
      rwa [heq_κ] at hcomb
  obtain ⟨U, hU_rec, hU_pos⟩ := hS Finset.univ
  have heq : rawMomentSeq d.α t = U :=
    funext (satisfiesCumulantRec_unique (fun _ _ => rfl)
      (satisfiesCumulantRec_rawMomentSeq d.α t) hU_rec)
  rwa [heq]

/-- Cauchy–Schwarz inductive positivity for even-indexed entries: if `z` satisfies `IsRealMomentSeq`
with `z 0 > 0` and `z 2 > 0`, then `z (2 * r) > 0` for all `r : ℕ`. -/
lemma even_pos_of_isRealMomentSeq {z : ℕ → ℝ}
    (hz : IsRealMomentSeq z) (hz0 : 0 < z 0) (hz2 : 0 < z 2) :
    ∀ r : ℕ, 0 < z (2 * r) := by
  have hpair : ∀ r : ℕ, 0 < z (2 * r) ∧ 0 < z (2 * (r + 1)) := by
    intro r
    induction r with
    | zero => exact ⟨hz0, hz2⟩
    | succ r ih =>
      rcases ih with ⟨hprev, hcurr⟩
      refine ⟨hcurr, ?_⟩
      set t₀ : ℝ := z (2 * (r + 1)) / z (2 * r)
      let deg : ℕ := 2 * r + 4
      let c : ℕ → ℝ := fun k =>
        (if k = 2 * r then t₀ ^ 2 else 0) +
        (if k = 2 * r + 2 then -2 * t₀ else 0) +
        (if k = 2 * r + 4 then 1 else 0)
      have hind_sum : ∀ f : ℕ → ℝ,
          ∑ k ∈ Finset.range (deg + 1), c k * f k =
            t₀ ^ 2 * f (2 * r) - 2 * t₀ * f (2 * r + 2) + f (2 * r + 4) := by
        intro f
        dsimp [c, deg]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_range]
        have h1 : 2 * r < 2 * r + 4 + 1 := by omega
        have h2 : 2 * r + 2 < 2 * r + 4 + 1 := by omega
        have h3 : 2 * r + 4 < 2 * r + 4 + 1 := by omega
        simp [h1, h2, h3]; ring
      have hpoly : ∀ y : ℝ, 0 ≤ evalPoly deg c y := by
        intro y
        unfold evalPoly
        rw [hind_sum]
        have hsq : t₀ ^ 2 * y ^ (2 * r) - 2 * t₀ * y ^ (2 * r + 2) + y ^ (2 * r + 4) =
            (t₀ * y ^ r - y ^ (r + 2)) ^ 2 := by ring
        rw [hsq]
        exact sq_nonneg _
      have hineq := hz deg c hpoly
      rw [hind_sum] at hineq
      have hsub : 2 * (r + 1) = 2 * r + 2 := by omega
      have hsub2 : 2 * (r + 1 + 1) = 2 * r + 4 := by omega
      rw [← hsub, ← hsub2] at hineq
      have hquad : t₀ ^ 2 * z (2 * r) - 2 * t₀ * z (2 * (r + 1)) =
          -(z (2 * (r + 1)) ^ 2 / z (2 * r)) := by
        dsimp [t₀]
        field_simp [hprev.ne']
        ring
      rw [hquad] at hineq
      have hquot_pos : 0 < z (2 * (r + 1)) ^ 2 / z (2 * r) :=
        div_pos (sq_pos_of_pos hcurr) hprev
      linarith
  exact fun r => (hpair r).1

/-- **Equation (3.8)**: For every odd `m = 2 * r + 3` (`r : ℕ`) and every `t ∈ ℳ_p`,
`g_t''(s) > 0` for all `s ∈ ℝ`. -/
theorem sizeBiasPoly_deriv2_pos {n : ℕ} [NeZero n] (d : DirichletParams n)
    (r : ℕ) {t : Fin n → ℝ} (ht : t ∈ WeightedSphere d.toWeights) (s : ℝ) :
    0 < deriv (deriv (sizeBiasPoly d (2 * r + 3) t)) s := by
  rw [deriv2_sizeBiasPoly d (2 * r) t]
  have hpref : 0 < 2 * ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) /
      risingFact (d.A + 1) (2 * r + 2) := by
    apply div_pos
    · positivity
    · exact risingFact_pos (by linarith [d.A_pos]) _
  apply mul_pos hpref
  set z : ℕ → ℝ := binomConv (rawMomentSeq d.α t) (gammaSeq 3 s)
  have hz : IsRealMomentSeq z :=
    isRealMomentSeq_binomConv (isRealMomentSeq_rawMomentSeq d t)
      (isRealMomentSeq_gammaSeq (by norm_num) s)
  have m0 : rawMomentSeq d.α t 0 = 1 := by simp [rawMomentSeq]
  obtain ⟨m1, m2, _, _, _, _⟩ := rawMoment_formulas_on_sphere d ht
  have hz0 : 0 < z 0 := by
    dsimp [z]; simp [binomConv, gammaSeq, m0]
  have hz2 : 0 < z 2 := by
    have hval : z 2 = d.A + 12 * s ^ 2 := by
      dsimp [z]
      simp [binomConv, Finset.sum_range_succ, Nat.choose, gammaSeq, risingFact, m0, m1, m2]
      ring
    rw [hval]
    nlinarith [d.A_pos, sq_nonneg s]
  exact even_pos_of_isRealMomentSeq hz hz0 hz2 r

/-- **Theorem 4.1 third-derivative positivity**: For every even `m = 2 * r + 4` (`r : ℕ`) and
every `t ∈ ℳ_p`, `g_t'''(s) > 0` for all `s ∈ ℝ`. -/
theorem sizeBiasPoly_deriv3_pos {n : ℕ} [NeZero n] (d : DirichletParams n)
    (r : ℕ) {t : Fin n → ℝ} (ht : t ∈ WeightedSphere d.toWeights) (s : ℝ) :
    0 < deriv (deriv (deriv (sizeBiasPoly d (2 * r + 4) t))) s := by
  rw [deriv3_sizeBiasPoly d (2 * r) t]
  have hpref : 0 < 6 * ((2 * r + 3 : ℕ) : ℝ) * ((2 * r + 2 : ℕ) : ℝ) *
      ((2 * r + 1 : ℕ) : ℝ) / risingFact (d.A + 1) (2 * r + 3) := by
    apply div_pos
    · positivity
    · exact risingFact_pos (by linarith [d.A_pos]) _
  apply mul_pos hpref
  set z : ℕ → ℝ := binomConv (rawMomentSeq d.α t) (gammaSeq 4 s)
  have hz : IsRealMomentSeq z :=
    isRealMomentSeq_binomConv (isRealMomentSeq_rawMomentSeq d t)
      (isRealMomentSeq_gammaSeq (by norm_num) s)
  have m0 : rawMomentSeq d.α t 0 = 1 := by simp [rawMomentSeq]
  obtain ⟨m1, m2, _, _, _, _⟩ := rawMoment_formulas_on_sphere d ht
  have hz0 : 0 < z 0 := by
    dsimp [z]; simp [binomConv, gammaSeq, m0]
  have hz2 : 0 < z 2 := by
    have hval : z 2 = d.A + 20 * s ^ 2 := by
      dsimp [z]
      simp [binomConv, Finset.sum_range_succ, Nat.choose, gammaSeq, risingFact, m0, m1, m2]
      ring
    rw [hval]
    nlinarith [d.A_pos, sq_nonneg s]
  exact even_pos_of_isRealMomentSeq hz hz0 hz2 r

/-! ### Part 4: Rolle root bounds, Lagrange MVT, Theorem 3.2, and Theorem 4.1 -/

/-- Lagrange mean value theorem on `[a, b]` from Rolle's theorem (`exists_hasDerivAt_eq_zero`). -/
lemma exists_deriv_eq_slope {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, deriv g c = (g b - g a) / (b - a) := by
  set slopeVal := (g b - g a) / (b - a)
  let φ : ℝ → ℝ := fun x => g x - slopeVal * (x - a)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (deriv g x - slopeVal) x := by
    intro x
    have hlin : HasDerivAt (fun x => slopeVal * (x - a)) slopeVal x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul slopeVal
    exact (hg x).hasDerivAt.sub hlin
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt
  have hφ_eq : φ a = φ b := by
    dsimp [φ, slopeVal]
    rw [sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  obtain ⟨c, hc_mem, hc0⟩ :=
    exists_hasDerivAt_eq_zero hab hφ_cont hφ_eq (fun x _ => hφ_deriv x)
  exact ⟨c, hc_mem, sub_eq_zero.mp hc0⟩

lemma strictMono_of_deriv_pos_global {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hpos : ∀ s : ℝ, 0 < deriv g s) : StrictMono g := by
  intro a b hab
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope hg hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos_c : 0 < (g b - g a) / (b - a) := hc ▸ hpos c
  have hnum : 0 < g b - g a := (div_pos_iff_of_pos_right hba).mp hpos_c
  linarith

lemma at_most_two_roots_of_deriv2_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hpos : ∀ s : ℝ, 0 < deriv (deriv f) s)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) : False := by
  obtain ⟨u, hu_mem, hu0⟩ :=
    exists_deriv_eq_zero hab hf.continuous.continuousOn (ha.trans hb.symm)
  obtain ⟨v, hv_mem, hv0⟩ :=
    exists_deriv_eq_zero hbc hf.continuous.continuousOn (hb.trans hc.symm)
  have huv : u < v := lt_trans hu_mem.2 hv_mem.1
  obtain ⟨ξ, _, hξ0⟩ :=
    exists_deriv_eq_zero huv hf'.continuous.continuousOn (hu0.trans hv0.symm)
  linarith [hpos ξ]

lemma at_most_three_roots_of_deriv3_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Differentiable ℝ (deriv (deriv f)))
    (hpos : ∀ s : ℝ, 0 < deriv (deriv (deriv f)) s)
    {a b c e : ℝ} (hab : a < b) (hbc : b < c) (hce : c < e)
    (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) (he : f e = 0) : False := by
  obtain ⟨u, hu_mem, hu0⟩ :=
    exists_deriv_eq_zero hab hf.continuous.continuousOn (ha.trans hb.symm)
  obtain ⟨v, hv_mem, hv0⟩ :=
    exists_deriv_eq_zero hbc hf.continuous.continuousOn (hb.trans hc.symm)
  obtain ⟨w, hw_mem, hw0⟩ :=
    exists_deriv_eq_zero hce hf.continuous.continuousOn (hc.trans he.symm)
  exact at_most_two_roots_of_deriv2_pos hf' hf'' hpos
    (lt_trans hu_mem.2 hv_mem.1) (lt_trans hv_mem.2 hw_mem.1) hu0 hv0 hw0

lemma extract_min_lt {S : Finset ℝ} (hcard : 1 ≤ S.card) :
    ∃ x ∈ S, ∃ S' : Finset ℝ, S' ⊆ S ∧ S'.card = S.card - 1 ∧ ∀ y ∈ S', x < y := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x := S.min' hne
  have hx : x ∈ S := Finset.min'_mem S hne
  refine ⟨x, hx, S.erase x, Finset.erase_subset x S, Finset.card_erase_of_mem hx, ?_⟩
  intro y hy
  have hyS : y ∈ S := Finset.mem_of_mem_erase hy
  have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
  exact lt_of_le_of_ne (Finset.min'_le S y hyS) hy_ne.symm

lemma card_roots_le_two_of_deriv2_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hpos : ∀ s : ℝ, 0 < deriv (deriv f) s)
    (S : Finset ℝ) (hroots : ∀ x ∈ S, f x = 0) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨x₁, hx₁, S₁, hS₁_sub, hS₁_card, hx₁_lt⟩ := extract_min_lt (by omega : 1 ≤ S.card)
  obtain ⟨x₂, hx₂, S₂, hS₂_sub, hS₂_card, hx₂_lt⟩ := extract_min_lt (by omega : 1 ≤ S₁.card)
  obtain ⟨x₃, hx₃, _, _, _, _⟩ := extract_min_lt (by omega : 1 ≤ S₂.card)
  exact at_most_two_roots_of_deriv2_pos hf hf' hpos
    (hx₁_lt x₂ hx₂) (hx₂_lt x₃ hx₃)
    (hroots x₁ hx₁) (hroots x₂ (hS₁_sub hx₂)) (hroots x₃ (hS₁_sub (hS₂_sub hx₃)))

lemma card_roots_le_three_of_deriv3_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Differentiable ℝ (deriv (deriv f)))
    (hpos : ∀ s : ℝ, 0 < deriv (deriv (deriv f)) s)
    (S : Finset ℝ) (hroots : ∀ x ∈ S, f x = 0) : S.card ≤ 3 := by
  by_contra hgt
  obtain ⟨x₁, hx₁, S₁, hS₁_sub, hS₁_card, hx₁_lt⟩ := extract_min_lt (by omega : 1 ≤ S.card)
  obtain ⟨x₂, hx₂, S₂, hS₂_sub, hS₂_card, hx₂_lt⟩ := extract_min_lt (by omega : 1 ≤ S₁.card)
  obtain ⟨x₃, hx₃, S₃, hS₃_sub, hS₃_card, hx₃_lt⟩ := extract_min_lt (by omega : 1 ≤ S₂.card)
  obtain ⟨x₄, hx₄, _, _, _, _⟩ := extract_min_lt (by omega : 1 ≤ S₃.card)
  exact at_most_three_roots_of_deriv3_pos hf hf' hf'' hpos
    (hx₁_lt x₂ hx₂) (hx₂_lt x₃ hx₃) (hx₃_lt x₄ hx₄)
    (hroots x₁ hx₁) (hroots x₂ (hS₁_sub hx₂))
    (hroots x₃ (hS₁_sub (hS₂_sub hx₃))) (hroots x₄ (hS₁_sub (hS₂_sub (hS₃_sub hx₄))))

/-- Every vector on `ℳ_p` has at least one strictly positive and one strictly negative coordinate. -/
lemma exists_pos_and_neg_on_weightedSphere {n : ℕ} (w : SimplexWeights n)
    {t : Fin n → ℝ} (ht : t ∈ WeightedSphere w) :
    (∃ ip : Fin n, 0 < t ip) ∧ (∃ im : Fin n, t im < 0) := by
  rcases ht with ⟨hmean, hnorm⟩
  unfold weightedInner at hmean
  unfold weightedNormSq weightedInner at hnorm
  have hnot_all_zero : ∃ i₀ : Fin n, t i₀ ≠ 0 := by
    by_contra hall0
    have h0 : ∀ i : Fin n, t i = 0 := fun i => Decidable.byContradiction (fun h => hall0 ⟨i, h⟩)
    simp [h0] at hnorm
  obtain ⟨i₀, hi₀⟩ := hnot_all_zero
  constructor
  · by_contra hno_pos
    have hle : ∀ i : Fin n, t i ≤ 0 := fun i => le_of_not_gt (fun hp => hno_pos ⟨i, hp⟩)
    have hlt0 : t i₀ < 0 := lt_of_le_of_ne (hle i₀) hi₀
    have hsum_neg : (∑ i : Fin n, w.p i * t i * 1) < 0 := by
      classical
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hterm : w.p i₀ * t i₀ * 1 < 0 := by
        simpa using mul_neg_of_pos_of_neg (w.hp i₀) hlt0
      have hrest : (∑ i ∈ Finset.univ.erase i₀, w.p i * t i * 1) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => by
          simpa using mul_nonpos_of_nonneg_of_nonpos (w.hp i).le (hle i))
      linarith
    linarith
  · by_contra hno_neg
    have hge : ∀ i : Fin n, 0 ≤ t i := fun i => le_of_not_gt (fun hn => hno_neg ⟨i, hn⟩)
    have hgt0 : 0 < t i₀ := lt_of_le_of_ne (hge i₀) hi₀.symm
    have hsum_pos : 0 < ∑ i : Fin n, w.p i * t i * 1 := by
      classical
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hterm : 0 < w.p i₀ * t i₀ * 1 := by
        simpa using mul_pos (w.hp i₀) hgt0
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, w.p i * t i * 1 :=
        Finset.sum_nonneg (fun i _ => by
          simpa using mul_nonneg (w.hp i).le (hge i))
      linarith
    linarith

/-- Any `t ∈ ℳ_p` taking at most `2` distinct coordinate values equals `twoLevelVec w S` for a
nonempty proper subset `S ⊂ [n]`. -/
lemma eq_twoLevelVec_of_card_image_le_two {n : ℕ} (w : SimplexWeights n)
    {t : Fin n → ℝ} (ht : t ∈ WeightedSphere w)
    (hcard : (open Classical in (Finset.univ.image t).card) ≤ 2) :
    ∃ S : Finset (Fin n), IsProperNonempty S ∧ t = twoLevelVec w S := by
  classical
  obtain ⟨⟨ip, hip⟩, ⟨im, him⟩⟩ := exists_pos_and_neg_on_weightedSphere w ht
  set a := t ip
  set b := t im
  have hba : b < a := lt_trans him hip
  have hsub : ({a, b} : Finset ℝ) ⊆ Finset.univ.image t := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact Finset.mem_image_of_mem t (Finset.mem_univ ip)
    · rw [Finset.mem_singleton.mp hxb]
      exact Finset.mem_image_of_mem t (Finset.mem_univ im)
  have hpair_card : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hba.ne'
  have himg_eq : Finset.univ.image t = {a, b} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have htwo_vals : ∀ i : Fin n, t i = a ∨ t i = b := by
    intro i
    have hmem : t i ∈ ({a, b} : Finset ℝ) := himg_eq ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)
    simpa using hmem
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < t i)
  have hS_prop : IsProperNonempty S := by
    refine ⟨⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩⟩, ?_⟩
    intro huniv
    have himS : im ∈ S := huniv ▸ Finset.mem_univ im
    have : 0 < t im := (Finset.mem_filter.mp himS).2
    linarith
  have ht_on_S : ∀ i ∈ S, t i = a := by
    intro i hi
    have hpos : 0 < t i := (Finset.mem_filter.mp hi).2
    rcases htwo_vals i with ha_eq | hb_eq
    · exact ha_eq
    · exfalso; rw [hb_eq] at hpos; linarith [him]
  have ht_on_Sc : ∀ i ∈ Sᶜ, t i = b := by
    intro i hi
    have hnS : ¬(0 < t i) := by
      have := Finset.mem_compl.mp hi
      simpa [S] using this
    rcases htwo_vals i with ha_eq | hb_eq
    · exfalso; rw [ha_eq] at hnS; exact hnS hip
    · exact hb_eq
  obtain ⟨hP0, hP1⟩ := subsetMass_bounds w hS_prop
  set P := subsetMass w S
  have h1mP : 0 < 1 - P := by linarith
  have hCompl : subsetMass w Sᶜ = 1 - P := by linarith [subsetMass_Compl w S]
  rcases ht with ⟨hmean, hnorm⟩
  have hmean_ab : P * a + (1 - P) * b = 0 := by
    unfold weightedInner at hmean
    rw [← Finset.sum_add_sum_compl S] at hmean
    have hs1 : (∑ i ∈ S, w.p i * t i * 1) = P * a := by
      calc (∑ i ∈ S, w.p i * t i * 1) = ∑ i ∈ S, w.p i * a :=
            Finset.sum_congr rfl (fun i hi => by rw [ht_on_S i hi]; ring)
        _ = P * a := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * t i * 1) = (1 - P) * b := by
      calc (∑ i ∈ Sᶜ, w.p i * t i * 1) = ∑ i ∈ Sᶜ, w.p i * b :=
            Finset.sum_congr rfl (fun i hi => by rw [ht_on_Sc i hi]; ring)
        _ = (1 - P) * b := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
    linarith
  have hnorm_ab : P * a ^ 2 + (1 - P) * b ^ 2 = 1 := by
    unfold weightedNormSq weightedInner at hnorm
    rw [← Finset.sum_add_sum_compl S] at hnorm
    have hs1 : (∑ i ∈ S, w.p i * t i * t i) = P * a ^ 2 := by
      calc (∑ i ∈ S, w.p i * t i * t i) = ∑ i ∈ S, w.p i * a ^ 2 :=
            Finset.sum_congr rfl (fun i hi => by rw [ht_on_S i hi]; ring)
        _ = P * a ^ 2 := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * t i * t i) = (1 - P) * b ^ 2 := by
      calc (∑ i ∈ Sᶜ, w.p i * t i * t i) = ∑ i ∈ Sᶜ, w.p i * b ^ 2 :=
            Finset.sum_congr rfl (fun i hi => by rw [ht_on_Sc i hi]; ring)
        _ = (1 - P) * b ^ 2 := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
    linarith
  have hb_from_a : b = -(P / (1 - P)) * a := by
    field_simp [h1mP.ne']
    linarith [hmean_ab]
  have ha_sq : a ^ 2 = (1 - P) / P := by
    have hn := hnorm_ab
    rw [hb_from_a] at hn
    have hsimp : P * a ^ 2 + (1 - P) * (-(P / (1 - P)) * a) ^ 2 =
        a ^ 2 * (P / (1 - P)) := by
      field_simp [h1mP.ne']; ring
    rw [hsimp] at hn
    field_simp [hP0.ne', h1mP.ne'] at hn ⊢
    linarith
  have ha_val : a = tauPlus w S := by
    unfold tauPlus
    rw [← ha_sq, Real.sqrt_sq hip.le]
  have hb_sq : b ^ 2 = P / (1 - P) := by
    rw [hb_from_a]
    calc (-(P / (1 - P)) * a) ^ 2 = (P / (1 - P)) ^ 2 * a ^ 2 := by ring
      _ = (P / (1 - P)) ^ 2 * ((1 - P) / P) := by rw [ha_sq]
      _ = P / (1 - P) := by field_simp [hP0.ne', h1mP.ne']
  have hb_val : b = tauMinus w S := by
    unfold tauMinus
    have hnegb : 0 ≤ -b := by linarith [him]
    have hsq_neg : (-b) ^ 2 = P / (1 - P) := by rw [neg_sq, hb_sq]
    have := Real.sqrt_sq hnegb
    rw [hsq_neg] at this
    linarith
  refine ⟨S, hS_prop, ?_⟩
  ext i
  unfold twoLevelVec
  by_cases hi : i ∈ S
  · simp [hi, ht_on_S i hi, ha_val]
  · simp [hi, ht_on_Sc i (Finset.mem_compl.mpr hi), hb_val]

/-- Every two-level vector `t^S` (`∅ ⊂ S ⊂ [n]`) is stationary for `F_m|_{ℳ_p}` at **every**
order `m ≥ 1` (both odd and even). -/
theorem twoLevel_isMomentStationary {n : ℕ} [NeZero n] (d : DirichletParams n)
    (m : ℕ) {S : Finset (Fin n)} (hS : IsProperNonempty S) :
    IsMomentStationary d m (twoLevelVec d.toWeights S) := by
  set w := d.toWeights
  set t := twoLevelVec w S
  refine ⟨twoLevelVec_mem_weightedSphere w hS, ?_⟩
  set a := tauPlus w S
  set b := tauMinus w S
  obtain ⟨_, _, hba⟩ := tauPlus_pos_tauMinus_neg w hS
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  set g := sizeBiasPoly d m t
  set ℓ := (g a - g b) / (a - b)
  set β := g a - ℓ * a
  refine ⟨ℓ, β, fun i => ?_⟩
  change g (twoLevelVec w S i) - ℓ * twoLevelVec w S i - β = 0
  unfold twoLevelVec
  by_cases hi : i ∈ S
  · simp [hi, a, β]
  · simp only [hi, ↓reduceIte]
    change g b - ℓ * b - (g a - ℓ * a) = 0
    have hsec : ℓ * (a - b) = g a - g b := div_mul_cancel₀ _ hne
    linarith

lemma deriv_kktPoly {g : ℝ → ℝ} (hg : Differentiable ℝ g) (ℓ β : ℝ) :
    Differentiable ℝ (fun s => g s - ℓ * s - β) ∧
    deriv (fun s => g s - ℓ * s - β) = fun s => deriv g s - ℓ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x => g x - ℓ * x - β) (deriv g s - ℓ) s := by
    intro s
    have hlin : HasDerivAt (fun x => ℓ * x) ℓ s := by
      simpa using (hasDerivAt_id s).const_mul ℓ
    exact ((hg s).hasDerivAt.sub hlin).sub_const β
  exact ⟨fun s => (hderiv s).differentiableAt, funext (fun s => (hderiv s).deriv)⟩

/-- **Theorem 3.2 (`Odd-order Z-eigenpair classification`)**: For every odd `m = 2 * r + 3`
(`m ≥ 3`) and every `α ∈ ℝ_{>0}^n`, a vector `t ∈ ℳ_p` is stationary for `F_m|_{ℳ_p}` if and only
if `t = twoLevelVec d.toWeights S` for a (unique) nonempty proper subset `∅ ⊂ S ⊂ [n]`. -/
theorem odd_order_stationary_iff_twoLevel {n : ℕ} [NeZero n] (d : DirichletParams n)
    (r : ℕ) (t : Fin n → ℝ) :
    IsMomentStationary d (2 * r + 3) t ↔
      ∃ S : Finset (Fin n), IsProperNonempty S ∧ t = twoLevelVec d.toWeights S := by
  constructor
  · rintro ⟨ht, ℓ, β, hkkt⟩
    classical
    set g := sizeBiasPoly d (2 * r + 3) t
    have hg : Differentiable ℝ g := differentiable_sizeBiasPoly d (2 * r + 3) t
    have hg' : Differentiable ℝ (deriv g) := differentiable_deriv1_sizeBiasPoly d (2 * r + 1) t
    obtain ⟨hf, hf_d1⟩ := deriv_kktPoly hg ℓ β
    have hf_d2 : deriv (deriv (fun s => g s - ℓ * s - β)) = deriv (deriv g) := by
      rw [hf_d1]
      ext s
      exact ((hg' s).hasDerivAt.sub_const ℓ).deriv
    have hf' : Differentiable ℝ (deriv (fun s => g s - ℓ * s - β)) := by
      rw [hf_d1]; exact fun s => ((hg' s).hasDerivAt.sub_const ℓ).differentiableAt
    have hpos : ∀ s : ℝ, 0 < deriv (deriv (fun s => g s - ℓ * s - β)) s := by
      intro s; rw [hf_d2]; exact sizeBiasPoly_deriv2_pos d r ht s
    have hcard : (Finset.univ.image t).card ≤ 2 := by
      apply card_roots_le_two_of_deriv2_pos hf hf' hpos
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hkkt i
    exact eq_twoLevelVec_of_card_image_le_two d.toWeights ht hcard
  · rintro ⟨S, hS, rfl⟩
    exact twoLevel_isMomentStationary d (2 * r + 3) hS

/-- **Theorem 4.1 (`Even-order at-most-three-level theorem`)**: For every even `m = 2 * r + 4`
(`m ≥ 4`) and every `α ∈ ℝ_{>0}^n`:
1. Every two-level vector `t^S` (`∅ ⊂ S ⊂ [n]`) is stationary for `F_m|_{ℳ_p}`;
2. Every stationary point `t` of `F_m|_{ℳ_p}` takes `2` or `3` distinct coordinate values. -/
theorem even_order_at_most_three_levels {n : ℕ} [NeZero n] (d : DirichletParams n) (r : ℕ) :
    (∀ S : Finset (Fin n), IsProperNonempty S →
      IsMomentStationary d (2 * r + 4) (twoLevelVec d.toWeights S)) ∧
    (∀ t : Fin n → ℝ, IsMomentStationary d (2 * r + 4) t →
      open Classical in
      2 ≤ (Finset.univ.image t).card ∧ (Finset.univ.image t).card ≤ 3) := by
  refine ⟨fun S hS => twoLevel_isMomentStationary d (2 * r + 4) hS, ?_⟩
  intro t ⟨ht, ℓ, β, hkkt⟩
  classical
  -- Lower bound `2 ≤ (Finset.univ.image t).card` from existence of positive and negative entries:
  obtain ⟨⟨ip, hip⟩, ⟨im, him⟩⟩ := exists_pos_and_neg_on_weightedSphere d.toWeights ht
  have hge2 : 2 ≤ (Finset.univ.image t).card := by
    have hsub : ({t ip, t im} : Finset ℝ) ⊆ Finset.univ.image t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact Finset.mem_image_of_mem t (Finset.mem_univ ip)
      · rw [Finset.mem_singleton.mp hxb]
        exact Finset.mem_image_of_mem t (Finset.mem_univ im)
    have hpair : ({t ip, t im} : Finset ℝ).card = 2 :=
      Finset.card_pair (lt_trans him hip).ne'
    have := Finset.card_le_card hsub
    omega
  -- Upper bound `(Finset.univ.image t).card ≤ 3` from `g_t'''(s) > 0`:
  set g := sizeBiasPoly d (2 * r + 4) t
  have hg : Differentiable ℝ g := differentiable_sizeBiasPoly d (2 * r + 4) t
  have hg' : Differentiable ℝ (deriv g) := differentiable_deriv1_sizeBiasPoly d (2 * r + 2) t
  have hg'' : Differentiable ℝ (deriv (deriv g)) :=
    differentiable_deriv2_sizeBiasPoly d (2 * r + 1) t
  obtain ⟨hf, hf_d1⟩ := deriv_kktPoly hg ℓ β
  have hf_d2 : deriv (deriv (fun s => g s - ℓ * s - β)) = deriv (deriv g) := by
    rw [hf_d1]; ext s; exact ((hg' s).hasDerivAt.sub_const ℓ).deriv
  have hf_d3 : deriv (deriv (deriv (fun s => g s - ℓ * s - β))) = deriv (deriv (deriv g)) := by
    rw [hf_d2]
  have hf' : Differentiable ℝ (deriv (fun s => g s - ℓ * s - β)) := by
    rw [hf_d1]; exact fun s => ((hg' s).hasDerivAt.sub_const ℓ).differentiableAt
  have hf'' : Differentiable ℝ (deriv (deriv (fun s => g s - ℓ * s - β))) := by
    rw [hf_d2]; exact hg''
  have hpos3 : ∀ s : ℝ, 0 < deriv (deriv (deriv (fun s => g s - ℓ * s - β))) s := by
    intro s; rw [hf_d3]; exact sizeBiasPoly_deriv3_pos d r ht s
  have hle3 : (Finset.univ.image t).card ≤ 3 := by
    apply card_roots_le_three_of_deriv3_pos hf hf' hf'' hpos3
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hkkt i
  exact ⟨hge2, hle3⟩

/-! ### Part 5: Lemma 3.4 & Theorem 3.5 (Exact Hessian spectrum and Morse inertia) -/

/-- **Lemma 3.4 (Within-block moment invariance)**: Whenever `h` satisfies
`∑_i α_i t_i^k h_i = 0` for all `k : ℕ`, every raw moment `M_m(t + ε h)` has zero derivative at
`ε = 0`. -/
lemma hasDerivAt_withinBlock_rawMoment {n : ℕ} (α t h : Fin n → ℝ)
    (hpow0 : ∀ k : ℕ, ∑ i : Fin n, α i * (t i) ^ k * h i = 0) (m : ℕ) :
    HasDerivAt (fun ε : ℝ => rawMomentSeq α (fun i => t i + ε * h i) m) 0 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [rawMomentSeq]
      exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ m =>
      have hκ : ∀ k : ℕ,
          HasDerivAt (fun ε : ℝ => ∑ i : Fin n, α i * (t i + ε * h i) ^ (k + 1)) 0 0 := by
        intro k
        have hsum : HasDerivAt
            (fun ε : ℝ => ∑ i : Fin n, α i * (t i + ε * h i) ^ (k + 1))
            (∑ i : Fin n, α i * (((k + 1 : ℕ) : ℝ) * (t i + 0 * h i) ^ k * h i)) 0 := by
          apply HasDerivAt.fun_sum
          intro i _
          have hlin : HasDerivAt (fun ε : ℝ => t i + ε * h i) (h i) 0 := by
            convert ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (t i) using 1
            · ext ε; simp
            · ring
          have hpow := (hlin.fun_pow (k + 1)).const_mul (α i)
          simpa [Nat.add_sub_cancel] using hpow
        convert hsum using 1
        calc
          (0 : ℝ) = ((k + 1 : ℕ) : ℝ) * (∑ i : Fin n, α i * (t i) ^ k * h i) := by
            rw [hpow0 k, mul_zero]
          _ = ∑ i : Fin n, α i * (((k + 1 : ℕ) : ℝ) * (t i + 0 * h i) ^ k * h i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _; ring
      simp only [rawMomentSeq]
      have hterms : HasDerivAt
          (fun ε : ℝ => ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
              (∑ i : Fin n, α i * (t i + ε * h i) ^ (k + 1)) *
              rawMomentSeq α (fun i => t i + ε * h i) (m - k))
          (∑ _k ∈ Finset.range (m + 1), (0 : ℝ)) 0 := by
        apply HasDerivAt.fun_sum
        intro k hk
        have hkm : k ≤ m := by simp at hk; omega
        have hd_prod := (hκ k).mul (ih (m - k) (by omega))
        have hd_scaled := hd_prod.const_mul ((Nat.choose m k : ℝ) * (Nat.factorial k : ℝ))
        convert hd_scaled using 1
        · ext ε; dsimp only [Pi.mul_apply]; ring
        · ring
      simpa using hterms

/-- **Lemma 3.4 (Directional derivative of `g_t(s)` and gradient along within-block `h`)**:
When `∑_i α_i t_i^k h_i = 0` for all `k : ℕ`:
1. For fixed `s`, `(d/dε)|_{ε=0} g_{t + ε h}(s) = 0`;
2. Along `s = t_i + ε h_i`, `(d/dε)|_{ε=0} [p_i g_{t + ε h}(t_i + ε h_i)] = p_i g_t'(t_i) h_i`. -/
theorem lemma_3_4_withinBlock_gradient_deriv {n : ℕ} [NeZero n] (d : DirichletParams n)
    (k : ℕ) {t h : Fin n → ℝ}
    (hpow0 : ∀ r : ℕ, ∑ i : Fin n, d.α i * (t i) ^ r * h i = 0) :
    (∀ s : ℝ, HasDerivAt (fun ε : ℝ => sizeBiasPoly d (k + 2) (fun j => t j + ε * h j) s) 0 0) ∧
    (∀ i : Fin n, HasDerivAt
      (fun ε : ℝ => d.toWeights.p i *
        sizeBiasPoly d (k + 2) (fun j => t j + ε * h j) (t i + ε * h i))
      (d.toWeights.p i * deriv (sizeBiasPoly d (k + 2) t) (t i) * h i) 0) := by
  constructor
  · intro s
    unfold sizeBiasPoly binomConv
    have hsum : HasDerivAt
        (fun ε : ℝ => ∑ r ∈ Finset.range (k + 2 - 1 + 1),
          (Nat.choose (k + 2 - 1) r : ℝ) *
            rawMomentSeq d.α (fun j => t j + ε * h j) r * gammaSeq 1 s (k + 2 - 1 - r))
        (∑ _r ∈ Finset.range (k + 2 - 1 + 1), (0 : ℝ)) 0 := by
      apply HasDerivAt.fun_sum
      intro r _
      have hd := (hasDerivAt_withinBlock_rawMoment d.α t h hpow0 r).const_mul
        ((Nat.choose (k + 2 - 1) r : ℝ) * gammaSeq 1 s (k + 2 - 1 - r))
      convert hd using 1
      · ext ε; ring
      · ring
    have hscaled := hsum.const_mul (1 / risingFact (d.A + 1) (k + 2 - 1))
    simpa using hscaled
  · intro i
    have hk2 : k + 2 - 1 = k + 1 := by omega
    have hexpr :
        (fun ε : ℝ => sizeBiasPoly d (k + 2) (fun j => t j + ε * h j) (t i + ε * h i)) =
        fun ε : ℝ => (1 / risingFact (d.A + 1) (k + 1)) *
          ∑ r ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
              (rawMomentSeq d.α (fun j => t j + ε * h j) (k + 1 - r) *
                (t i + ε * h i) ^ r) := by
      ext ε
      unfold sizeBiasPoly
      rw [hk2]
      congr 1
      rw [binomConv_comm]
      unfold binomConv gammaSeq
      apply Finset.sum_congr rfl
      intro r _; ring
    have hsum_deriv : HasDerivAt
        (fun ε : ℝ => ∑ r ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
            (rawMomentSeq d.α (fun j => t j + ε * h j) (k + 1 - r) *
              (t i + ε * h i) ^ r))
        (∑ r ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
            rawMomentSeq d.α t (k + 1 - r) * ((r : ℝ) * (t i) ^ (r - 1) * h i)) 0 := by
      apply HasDerivAt.fun_sum
      intro r _
      have hm_d := hasDerivAt_withinBlock_rawMoment d.α t h hpow0 (k + 1 - r)
      have hlin : HasDerivAt (fun ε : ℝ => t i + ε * h i) (h i) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (t i) using 1
        · ext ε; simp
        · ring
      have hpow_d := hlin.fun_pow r
      have hprod := (hm_d.mul hpow_d).const_mul ((Nat.choose (k + 1) r : ℝ) * risingFact 1 r)
      convert hprod using 1
      simp only [zero_mul, add_zero]
      ring
    have hmatch :
        (1 / risingFact (d.A + 1) (k + 1)) *
          (∑ r ∈ Finset.range (k + 2),
            (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
              rawMomentSeq d.α t (k + 1 - r) * ((r : ℝ) * (t i) ^ (r - 1) * h i)) =
        deriv (sizeBiasPoly d (k + 2) t) (t i) * h i := by
      have hg_sum : HasDerivAt (sizeBiasPoly d (k + 2) t)
          ((1 / risingFact (d.A + 1) (k + 1)) *
            ∑ r ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
                rawMomentSeq d.α t (k + 1 - r) * ((r : ℝ) * (t i) ^ (r - 1) * 1)) (t i) := by
        have hg_eq : sizeBiasPoly d (k + 2) t =
            fun s => (1 / risingFact (d.A + 1) (k + 1)) *
              ∑ r ∈ Finset.range (k + 2),
                (Nat.choose (k + 1) r : ℝ) * risingFact 1 r *
                  rawMomentSeq d.α t (k + 1 - r) * s ^ r := by
          ext s
          unfold sizeBiasPoly
          rw [hk2]
          congr 1
          rw [binomConv_comm]
          unfold binomConv gammaSeq
          apply Finset.sum_congr rfl
          intro r _; ring
        rw [hg_eq]
        apply HasDerivAt.const_mul
        apply HasDerivAt.fun_sum
        intro r _
        exact ((hasDerivAt_id (t i)).fun_pow r).const_mul _
      rw [hg_sum.deriv, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro r _; ring
    have hd_inner := hsum_deriv.const_mul (1 / risingFact (d.A + 1) (k + 1))
    rw [← hexpr] at hd_inner
    have hd_all := hd_inner.const_mul (d.toWeights.p i)
    convert hd_all using 1
    rw [hmatch]; ring

/-- Every tangent vector `h ∈ T_{t^S} ℳ_p` satisfies `∑_i α_i (t^S_i)^r h_i = 0` for all `r : ℕ`. -/
lemma twoLevel_tangent_pow_orthog {n : ℕ} [NeZero n] (d : DirichletParams n)
    {S : Finset (Fin n)} (hS : IsProperNonempty S) {h : Fin n → ℝ}
    (hh : h ∈ TangentSpaceMp d.toWeights (twoLevelVec d.toWeights S)) (r : ℕ) :
    ∑ i : Fin n, d.α i * (twoLevelVec d.toWeights S i) ^ r * h i = 0 := by
  set w := d.toWeights
  obtain ⟨hS0, hC0⟩ := (tangent_twoLevel_iff w hS h).mp hh
  rw [← Finset.sum_add_sum_compl S]
  have hs1 : (∑ i ∈ S, d.α i * (twoLevelVec w S i) ^ r * h i) =
      d.A * (tauPlus w S) ^ r * ∑ i ∈ S, w.p i * h i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [d.α_eq_A_mul_p i]
    simp only [twoLevelVec, hi, ↓reduceIte]; ring
  have hs2 : (∑ i ∈ Sᶜ, d.α i * (twoLevelVec w S i) ^ r * h i) =
      d.A * (tauMinus w S) ^ r * ∑ i ∈ Sᶜ, w.p i * h i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [d.α_eq_A_mul_p i]
    simp only [twoLevelVec, Finset.mem_compl.mp hi, ↓reduceIte]; ring
  rw [hs1, hs2, hS0, hC0]
  ring

/-- KKT multiplier `ℓ(S) = (g_t(τ_+^S) - g_t(τ_-^S)) / (τ_+^S - τ_-^S)` at `t = t^S`. -/
def twoLevelMultiplier {n : ℕ} [NeZero n] (d : DirichletParams n) (m : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  let w := d.toWeights
  let t := twoLevelVec w S
  (sizeBiasPoly d m t (tauPlus w S) - sizeBiasPoly d m t (tauMinus w S)) /
    (tauPlus w S - tauMinus w S)

/-- Eigenvalues `d_+ = g_t'(τ_+^S) - ℓ` and `d_- = g_t'(τ_-^S) - ℓ` (`Equation (3.13)`). -/
def oddEigenPlus {n : ℕ} [NeZero n] (d : DirichletParams n) (m : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  deriv (sizeBiasPoly d m (twoLevelVec d.toWeights S)) (tauPlus d.toWeights S) -
    twoLevelMultiplier d m S

def oddEigenMinus {n : ℕ} [NeZero n] (d : DirichletParams n) (m : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  deriv (sizeBiasPoly d m (twoLevelVec d.toWeights S)) (tauMinus d.toWeights S) -
    twoLevelMultiplier d m S

/-- Constrained Riemannian Hessian quadratic form `∑_i p_i (g_t'(t_i) - ℓ) h_i^2` (`(3.12)`). -/
def oddHessForm {n : ℕ} [NeZero n] (d : DirichletParams n) (m : ℕ)
    (S : Finset (Fin n)) (h : Fin n → ℝ) : ℝ :=
  let w := d.toWeights
  let t := twoLevelVec w S
  ∑ i : Fin n, w.p i * (deriv (sizeBiasPoly d m t) (t i) - twoLevelMultiplier d m S) * (h i) ^ 2

/-- Helper constructing a nonzero zero-weighted-sum vector supported on any block `T` with
`2 ≤ T.card`. -/
lemma exists_block_zero_sum_nonzero {n : ℕ} (w : SimplexWeights n) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) :
    ∃ h : Fin n → ℝ, (∀ i ∉ T, h i = 0) ∧ (∑ i ∈ T, w.p i * h i = 0) ∧
      0 < ∑ i ∈ T, w.p i * (h i) ^ 2 := by
  classical
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  let h : Fin n → ℝ :=
    fun i => if i = i₁ then 1 / w.p i₁ else if i = i₂ then -1 / w.p i₂ else 0
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i hiT
    have h1 : i ≠ i₁ := fun he => hiT (he ▸ hi₁)
    have h2 : i ≠ i₂ := fun he => hiT (he ▸ hi₂)
    simp [h, h1, h2]
  · rw [← Finset.add_sum_erase T _ hi₁]
    have hi₂_er : i₂ ∈ T.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
    rw [← Finset.add_sum_erase (T.erase i₁) _ hi₂_er]
    have hrest : (∑ i ∈ (T.erase i₁).erase i₂, w.p i * h i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [h, h1, h2]
    rw [hrest, add_zero]
    simp only [h, ↓reduceIte, hne.symm]
    have hp1 : w.p i₁ ≠ 0 := (w.hp i₁).ne'
    have hp2 : w.p i₂ ≠ 0 := (w.hp i₂).ne'
    field_simp [hp1, hp2]
    ring
  · rw [← Finset.add_sum_erase T _ hi₁]
    have hi₂_er : i₂ ∈ T.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
    rw [← Finset.add_sum_erase (T.erase i₁) _ hi₂_er]
    have hrest : 0 ≤ ∑ i ∈ (T.erase i₁).erase i₂, w.p i * (h i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (w.hp i).le (sq_nonneg _))
    have ht1 : 0 < w.p i₁ * (h i₁) ^ 2 := by
      simp only [h, ↓reduceIte]
      exact mul_pos (w.hp i₁) (sq_pos_of_pos (one_div_pos.mpr (w.hp i₁)))
    have ht2 : 0 < w.p i₂ * (h i₂) ^ 2 := by
      simp only [h, hne.symm, ↓reduceIte]
      have hsq2 : (-1 / w.p i₂) ^ 2 = (1 / w.p i₂) ^ 2 := by ring
      rw [hsq2]
      exact mul_pos (w.hp i₂) (sq_pos_of_pos (one_div_pos.mpr (w.hp i₂)))
    linarith

lemma eq_zero_on_le_one_of_zero_sum {n : ℕ} (w : SimplexWeights n) {T : Finset (Fin n)}
    (hne : T.Nonempty) (hle : T.card ≤ 1) {h : Fin n → ℝ}
    (hsum : ∑ i ∈ T, w.p i * h i = 0) :
    ∀ i ∈ T, h i = 0 := by
  have hpos : 0 < T.card := Finset.card_pos.mpr hne
  have hcard1 : T.card = 1 := by omega
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
  simp only [Finset.sum_singleton] at hsum
  have hi₀ : h i₀ = 0 := (mul_eq_zero.mp hsum).resolve_left (w.hp i₀).ne'
  intro i hi
  rw [Finset.mem_singleton.mp hi, hi₀]

/-- **Theorem 3.5 (`Exact odd-order Hessian spectrum and Morse inertia`)**:
For every odd `m = 2 * r + 3` (`m ≥ 3`), every `α ∈ ℝ_{>0}^n`, and every nonempty proper subset
`S ⊂ [n]`:
1. `d_- < 0 < d_+` (`Equation (3.13)`);
2. On `ℝ^n` (and in particular on `T_{t^S} ℳ_p`), `oddHessForm` decomposes orthogonally as
   `d_+ ∑_{i ∈ S} p_i h_i^2 + d_- ∑_{i ∈ S^c} p_i h_i^2`;
3. For `n ≥ 2`, `oddHessForm` is strictly negative definite on `T_{t^S} ℳ_p \ {0}` (strict local
   maximum) iff `|S| = 1`, strictly positive definite on `T_{t^S} ℳ_p \ {0}` (strict local
   minimum) iff `|S| = n - 1`, and strictly indefinite (strict saddle) iff `2 ≤ |S| ≤ n - 2`. -/
theorem odd_order_hessian_spectrum_and_inertia {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (d : DirichletParams n) (r : ℕ) {S : Finset (Fin n)} (hS : IsProperNonempty S) :
    let w := d.toWeights
    let t := twoLevelVec w S
    let m := 2 * r + 3
    oddEigenMinus d m S < 0 ∧
    0 < oddEigenPlus d m S ∧
    (∀ h : Fin n → ℝ, oddHessForm d m S h =
      oddEigenPlus d m S * (∑ i ∈ S, w.p i * (h i) ^ 2) +
      oddEigenMinus d m S * (∑ i ∈ Sᶜ, w.p i * (h i) ^ 2)) ∧
    ((∀ h ∈ TangentSpaceMp w t, h ≠ 0 → oddHessForm d m S h < 0) ↔ S.card = 1) ∧
    ((∀ h ∈ TangentSpaceMp w t, h ≠ 0 → 0 < oddHessForm d m S h) ↔ S.card = n - 1) ∧
    (2 ≤ S.card ∧ S.card ≤ n - 2 →
      (∃ hp ∈ TangentSpaceMp w t, hp ≠ 0 ∧ 0 < oddHessForm d m S hp) ∧
      (∃ hm ∈ TangentSpaceMp w t, hm ≠ 0 ∧ oddHessForm d m S hm < 0)) := by
  intro w t m
  have htS : t ∈ WeightedSphere w := twoLevelVec_mem_weightedSphere w hS
  obtain ⟨_, _, hτ_lt⟩ := tauPlus_pos_tauMinus_neg w hS
  set g := sizeBiasPoly d m t
  have hg : Differentiable ℝ g := differentiable_sizeBiasPoly d m t
  have hg' : Differentiable ℝ (deriv g) := differentiable_deriv1_sizeBiasPoly d (2 * r + 1) t
  have hmono_g' : StrictMono (deriv g) :=
    strictMono_of_deriv_pos_global hg' (fun s => sizeBiasPoly_deriv2_pos d r htS s)
  -- Step 1: `d_- < 0 < d_+` via Lagrange MVT `exists_deriv_eq_slope` on `[τ_-, τ_+]`:
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope hg hτ_lt
  have hd_minus : oddEigenMinus d m S < 0 := by
    unfold oddEigenMinus twoLevelMultiplier
    change deriv g (tauMinus w S) - (g (tauPlus w S) - g (tauMinus w S)) /
        (tauPlus w S - tauMinus w S) < 0
    rw [← hc_slope]
    linarith [hmono_g' hc_mem.1]
  have hd_plus : 0 < oddEigenPlus d m S := by
    unfold oddEigenPlus twoLevelMultiplier
    change 0 < deriv g (tauPlus w S) - (g (tauPlus w S) - g (tauMinus w S)) /
        (tauPlus w S - tauMinus w S)
    rw [← hc_slope]
    linarith [hmono_g' hc_mem.2]
  -- Step 2: Block quadratic form identity:
  have hdecomp : ∀ h : Fin n → ℝ, oddHessForm d m S h =
      oddEigenPlus d m S * (∑ i ∈ S, w.p i * (h i) ^ 2) +
      oddEigenMinus d m S * (∑ i ∈ Sᶜ, w.p i * (h i) ^ 2) := by
    intro h
    unfold oddHessForm oddEigenPlus oddEigenMinus
    dsimp only
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hti : twoLevelVec w S i = tauPlus w S := by simp [twoLevelVec, hi]
      rw [hti]; ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hti : twoLevelVec w S i = tauMinus w S := by simp [twoLevelVec, Finset.mem_compl.mp hi]
      rw [hti]; ring
  -- Cardinality helpers on `S` and `Sᶜ`:
  have hSc_ne : Sᶜ.Nonempty := by
    by_contra hemp
    apply hS.2
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hemp ⟨i, Finset.mem_compl.mpr hi⟩
  have hcard_sum : S.card + Sᶜ.card = n := by
    have := Finset.card_add_card_compl S
    simp at this ⊢
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS.1
  have hSc_pos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc_ne
  -- Helper constructing positive-curvature tangent vector whenever `2 ≤ S.card`:
  have hex_pos : 2 ≤ S.card →
      ∃ hp ∈ TangentSpaceMp w t, hp ≠ 0 ∧ 0 < oddHessForm d m S hp := by
    intro hS2
    obtain ⟨hp, hzero_out, hsumS, hsqS⟩ := exists_block_zero_sum_nonzero w hS2
    have hsumC : ∑ i ∈ Sᶜ, w.p i * hp i = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero_out i (Finset.mem_compl.mp hi), mul_zero])
    have hsqC : ∑ i ∈ Sᶜ, w.p i * (hp i) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [hzero_out i (Finset.mem_compl.mp hi)]; ring)
    have hmem : hp ∈ TangentSpaceMp w t := (tangent_twoLevel_iff w hS hp).mpr ⟨hsumS, hsumC⟩
    have hne0 : hp ≠ 0 := by
      intro h0; simp [h0] at hsqS
    refine ⟨hp, hmem, hne0, ?_⟩
    rw [hdecomp hp, hsqC, mul_zero, add_zero]
    exact mul_pos hd_plus hsqS
  -- Helper constructing negative-curvature tangent vector whenever `2 ≤ Sᶜ.card`:
  have hex_neg : 2 ≤ Sᶜ.card →
      ∃ hm ∈ TangentSpaceMp w t, hm ≠ 0 ∧ oddHessForm d m S hm < 0 := by
    intro hSc2
    obtain ⟨hm, hzero_out, hsumC, hsqC⟩ := exists_block_zero_sum_nonzero w hSc2
    have hzero_S : ∀ i ∈ S, hm i = 0 := fun i hi =>
      hzero_out i (by simp [hi])
    have hsumS : ∑ i ∈ S, w.p i * hm i = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero_S i hi, mul_zero])
    have hsqS : ∑ i ∈ S, w.p i * (hm i) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero_S i hi]; ring)
    have hmem : hm ∈ TangentSpaceMp w t := (tangent_twoLevel_iff w hS hm).mpr ⟨hsumS, hsumC⟩
    have hne0 : hm ≠ 0 := by
      intro h0; simp [h0] at hsqC
    refine ⟨hm, hmem, hne0, ?_⟩
    rw [hdecomp hm, hsqS, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos hd_minus hsqC
  refine ⟨hd_minus, hd_plus, hdecomp, ?_, ?_, ?_⟩
  · -- Strict negative definiteness ↔ `S.card = 1`:
    constructor
    · intro hneg_def
      by_contra hne1
      obtain ⟨hp, hmem, hne0, hpos⟩ := hex_pos (by omega)
      linarith [hneg_def hp hmem hne0]
    · intro hcard1 h hh hne0
      obtain ⟨hsumS, _⟩ := (tangent_twoLevel_iff w hS h).mp hh
      have hzeroS := eq_zero_on_le_one_of_zero_sum w hS.1 (by omega) hsumS
      have hsqS : ∑ i ∈ S, w.p i * (h i) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hzeroS i hi]; ring)
      -- Since `h ≠ 0` and `h = 0` on `S`, some `i₀ ∈ Sᶜ` has `h i₀ ≠ 0`:
      have hex_nz : ∃ i₀ ∈ Sᶜ, h i₀ ≠ 0 := by
        by_contra hall0
        apply hne0
        ext i
        by_cases hi : i ∈ S
        · exact hzeroS i hi
        · exact Decidable.byContradiction (fun hni => hall0 ⟨i, Finset.mem_compl.mpr hi, hni⟩)
      obtain ⟨i₀, hi₀C, hhi₀⟩ := hex_nz
      have hsqC_pos : 0 < ∑ i ∈ Sᶜ, w.p i * (h i) ^ 2 := by
        classical
        rw [← Finset.add_sum_erase Sᶜ _ hi₀C]
        have ht0 : 0 < w.p i₀ * (h i₀) ^ 2 := mul_pos (w.hp i₀) (sq_pos_of_ne_zero hhi₀)
        have hrest : 0 ≤ ∑ i ∈ Sᶜ.erase i₀, w.p i * (h i) ^ 2 :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (w.hp i).le (sq_nonneg _))
        linarith
      rw [hdecomp h, hsqS, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos hd_minus hsqC_pos
  · -- Strict positive definiteness ↔ `S.card = n - 1`:
    constructor
    · intro hpos_def
      by_contra hnen1
      obtain ⟨hm, hmem, hne0, hneg⟩ := hex_neg (by omega)
      linarith [hpos_def hm hmem hne0]
    · intro hcard_n1 h hh hne0
      obtain ⟨_, hsumC⟩ := (tangent_twoLevel_iff w hS h).mp hh
      have hzeroC := eq_zero_on_le_one_of_zero_sum w hSc_ne (by omega) hsumC
      have hsqC : ∑ i ∈ Sᶜ, w.p i * (h i) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hzeroC i hi]; ring)
      have hex_nz : ∃ i₀ ∈ S, h i₀ ≠ 0 := by
        by_contra hall0
        apply hne0
        ext i
        by_cases hi : i ∈ S
        · exact Decidable.byContradiction (fun hni => hall0 ⟨i, hi, hni⟩)
        · exact hzeroC i (Finset.mem_compl.mpr hi)
      obtain ⟨i₀, hi₀S, hhi₀⟩ := hex_nz
      have hsqS_pos : 0 < ∑ i ∈ S, w.p i * (h i) ^ 2 := by
        classical
        rw [← Finset.add_sum_erase S _ hi₀S]
        have ht0 : 0 < w.p i₀ * (h i₀) ^ 2 := mul_pos (w.hp i₀) (sq_pos_of_ne_zero hhi₀)
        have hrest : 0 ≤ ∑ i ∈ S.erase i₀, w.p i * (h i) ^ 2 :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (w.hp i).le (sq_nonneg _))
        linarith
      rw [hdecomp h, hsqC, mul_zero, add_zero]
      exact mul_pos hd_plus hsqS_pos
  · -- Strict saddle when `2 ≤ S.card ≤ n - 2`:
    rintro ⟨hge2, hle_n2⟩
    exact ⟨hex_pos hge2, hex_neg (by omega)⟩

/-! ### Part 6: Corollary 3.6 & Corollary 3.7 (Power-sum equivalence, simplex frame, asymmetry) -/

/-- Stationarity for the weighted odd power-sum functional `(1 / m) ∑_i p_i t_i^m` on `ℳ_p`. -/
def IsPowerSumStationary {n : ℕ} (w : SimplexWeights n) (m : ℕ) (t : Fin n → ℝ) : Prop :=
  t ∈ WeightedSphere w ∧ ∃ ℓ β : ℝ, ∀ i : Fin n, (t i) ^ (m - 1) - ℓ * t i - β = 0

/-- **Corollary 3.6 (`Equivalence with weighted power sums` — critical set)**:
For every odd `m = 2 * r + 3` (`m ≥ 3`), the stationary points of `(1 / m) ∑_i p_i t_i^m` on
`ℳ_p` coincide identically with the stationary points of `F_m` (namely `{t^S : ∅ ⊂ S ⊂ [n]}`). -/
theorem odd_powerSum_stationary_iff_momentStationary {n : ℕ} [NeZero n]
    (d : DirichletParams n) (r : ℕ) (t : Fin n → ℝ) :
    IsPowerSumStationary d.toWeights (2 * r + 3) t ↔ IsMomentStationary d (2 * r + 3) t := by
  rw [odd_order_stationary_iff_twoLevel]
  set w := d.toWeights
  constructor
  · rintro ⟨ht, ℓ, β, hkkt⟩
    classical
    -- Strict monotonicity of `s ↦ s ^ (2 * r + 1)` gives strict monotonicity of `deriv (s ↦ s ^ (2 * r + 2) - ℓ * s - β)`:
    let f : ℝ → ℝ := fun s => s ^ (2 * r + 2) - ℓ * s - β
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (((2 * r + 2 : ℕ) : ℝ) * s ^ (2 * r + 1) - ℓ) s := by
      intro s
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * r + 2))
          (((2 * r + 2 : ℕ) : ℝ) * s ^ (2 * r + 1)) s := by
        convert (hasDerivAt_id s).fun_pow (2 * r + 2) using 1
        · ext x; simp
        · have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
          rw [hsub, mul_one]; rfl
      have hl : HasDerivAt (fun x : ℝ => ℓ * x) ℓ s := by
        simpa using (hasDerivAt_id s).const_mul ℓ
      exact (hp.sub hl).sub_const β
    have hf_cont : ∀ a b : ℝ, ContinuousOn f (Set.Icc a b) :=
      fun _ _ x _ => (hf_deriv x).continuousAt.continuousWithinAt
    have hpow_mono : StrictMono (fun s : ℝ => s ^ (2 * r + 1)) :=
      Odd.strictMono_pow ⟨r, by ring⟩
    have hf'_mono : StrictMono (fun s : ℝ => ((2 * r + 2 : ℕ) : ℝ) * s ^ (2 * r + 1) - ℓ) := by
      intro u v huv
      have hc_pos : (0 : ℝ) < ((2 * r + 2 : ℕ) : ℝ) := by positivity
      have hmul : ((2 * r + 2 : ℕ) : ℝ) * u ^ (2 * r + 1) <
          ((2 * r + 2 : ℕ) : ℝ) * v ^ (2 * r + 1) :=
        mul_lt_mul_of_pos_left (hpow_mono huv) hc_pos
      linarith
    have hno3 : ∀ {a b c : ℝ}, a < b → b < c → f a = 0 → f b = 0 → f c = 0 → False := by
      intro a b c hab hbc ha hb hc
      obtain ⟨u, hu_mem, hu0⟩ :=
        exists_hasDerivAt_eq_zero hab (hf_cont a b) (ha.trans hb.symm) (fun x _ => hf_deriv x)
      obtain ⟨v, hv_mem, hv0⟩ :=
        exists_hasDerivAt_eq_zero hbc (hf_cont b c) (hb.trans hc.symm) (fun x _ => hf_deriv x)
      have huv : u < v := lt_trans hu_mem.2 hv_mem.1
      have hlt := hf'_mono huv
      linarith
    have hcard : (Finset.univ.image t).card ≤ 2 := by
      by_contra hgt
      obtain ⟨x₁, hx₁, S₁, hS₁_sub, hS₁_card, hx₁_lt⟩ :=
        extract_min_lt (by omega : 1 ≤ (Finset.univ.image t).card)
      obtain ⟨x₂, hx₂, S₂, hS₂_sub, hS₂_card, hx₂_lt⟩ :=
        extract_min_lt (by omega : 1 ≤ S₁.card)
      obtain ⟨x₃, hx₃, _, _, _, _⟩ := extract_min_lt (by omega : 1 ≤ S₂.card)
      have hr1 : f x₁ = 0 := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁; exact hkkt i
      have hr2 : f x₂ = 0 := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS₁_sub hx₂); exact hkkt i
      have hr3 : f x₃ = 0 := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS₁_sub (hS₂_sub hx₃)); exact hkkt i
      exact hno3 (hx₁_lt x₂ hx₂) (hx₂_lt x₃ hx₃) hr1 hr2 hr3
    exact eq_twoLevelVec_of_card_image_le_two w ht hcard
  · rintro ⟨S, hS, rfl⟩
    refine ⟨twoLevelVec_mem_weightedSphere w hS, ?_⟩
    set a := tauPlus w S
    set b := tauMinus w S
    obtain ⟨_, _, hba⟩ := tauPlus_pos_tauMinus_neg w hS
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    set ℓ := (a ^ (2 * r + 2) - b ^ (2 * r + 2)) / (a - b)
    set β := a ^ (2 * r + 2) - ℓ * a
    refine ⟨ℓ, β, fun i => ?_⟩
    change (twoLevelVec w S i) ^ (2 * r + 2) - ℓ * twoLevelVec w S i - β = 0
    unfold twoLevelVec
    by_cases hi : i ∈ S
    · simp [hi, a, β]
    · simp only [hi, ↓reduceIte]
      change b ^ (2 * r + 2) - ℓ * b - (a ^ (2 * r + 2) - ℓ * a) = 0
      have hsec : ℓ * (a - b) = a ^ (2 * r + 2) - b ^ (2 * r + 2) := div_mul_cancel₀ _ hne
      linarith

/-- **Corollary 3.7 (`Barycentric recovery and heavy-component negative eigenvalue`)**:
1. From the pairwise inner products `⟨t^{{i}}, t^{{j}}⟩_p = -√((p_i p_j)/((1-p_i)(1-p_j)))` (`i ≠ j`)
   and `tauPlus w {i} = √((1 - p_i) / p_i)`, each weight is uniquely recovered as
   `p_i = 1 / (1 + (tauPlus w {i})^2)`;
2. Whenever `p_i ≥ 1 / 2` (`p_i > 1 / 2`), the singleton strict local maximum `t^{{i}}` at order
   `m = 3` has **nonpositive** (**strictly negative**) Z-eigenvalue `λ_3({i}) ≤ 0` (`< 0`),
   demonstrating how asymmetry reverses the symmetric positive-eigenvalue rule. -/
theorem singleton_frame_and_heavy_asymmetry {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (d : DirichletParams n) (i j : Fin n) (hij : i ≠ j) :
    let w := d.toWeights
    have hprop_i : IsProperNonempty ({i} : Finset (Fin n)) := by
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      intro huniv; have hc := congr_arg Finset.card huniv; simp at hc; omega
    w.p i = 1 / (1 + (tauPlus w {i}) ^ 2) ∧
    weightedInner w (twoLevelVec w {i}) (twoLevelVec w {j}) =
      -Real.sqrt ((w.p i * w.p j) / ((1 - w.p i) * (1 - w.p j))) ∧
    (1 / 2 < w.p i →
      ((d.A + 1) * Real.sqrt (d.A + 1) / risingFact d.A 3) *
        rawMomentSeq d.α (twoLevelVec w {i}) 3 < 0) := by
  intro w hprop_i
  have hprop_j : IsProperNonempty ({j} : Finset (Fin n)) := by
    refine ⟨Finset.singleton_nonempty j, ?_⟩
    intro huniv; have hc := congr_arg Finset.card huniv; simp at hc; omega
  have hPi : subsetMass w {i} = w.p i := by simp [subsetMass]
  have hPj : subsetMass w {j} = w.p j := by simp [subsetMass]
  obtain ⟨hpi0, hpi1⟩ := subsetMass_bounds w hprop_i
  obtain ⟨hpj0, hpj1⟩ := subsetMass_bounds w hprop_j
  rw [hPi] at hpi0 hpi1
  rw [hPj] at hpj0 hpj1
  have h1mpi : 0 < 1 - w.p i := by linarith
  have h1mpj : 0 < 1 - w.p j := by linarith
  -- (1) Exact weight recovery `p_i = 1 / (1 + τ_+({i})^2)`:
  have hrec : w.p i = 1 / (1 + (tauPlus w {i}) ^ 2) := by
    unfold tauPlus
    rw [hPi, Real.sq_sqrt (div_pos h1mpi hpi0).le]
    field_simp [hpi0.ne']
    ring
  -- (2) Pairwise weighted inner product `<t^{{i}}, t^{{j}}>_p`:
  have hinner : weightedInner w (twoLevelVec w {i}) (twoLevelVec w {j}) =
      -Real.sqrt ((w.p i * w.p j) / ((1 - w.p i) * (1 - w.p j))) := by
    classical
    unfold weightedInner
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_er]
    have hrest_mass :
        (∑ k ∈ (Finset.univ.erase i).erase j, w.p k) = 1 - w.p i - w.p j := by
      have htot := w.hsum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htot
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_er] at htot
      linarith
    have hrest :
        (∑ k ∈ (Finset.univ.erase i).erase j,
          w.p k * twoLevelVec w {i} k * twoLevelVec w {j} k) =
        (1 - w.p i - w.p j) * (tauMinus w {i} * tauMinus w {j}) := by
      calc
        (∑ k ∈ (Finset.univ.erase i).erase j,
            w.p k * twoLevelVec w {i} k * twoLevelVec w {j} k)
            = ∑ k ∈ (Finset.univ.erase i).erase j,
                w.p k * (tauMinus w {i} * tauMinus w {j}) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp only [twoLevelVec, Finset.mem_singleton, hki, hkj, ↓reduceIte]; ring
        _ = (1 - w.p i - w.p j) * (tauMinus w {i} * tauMinus w {j}) := by
              rw [← Finset.sum_mul, hrest_mass]
    rw [hrest]
    simp only [twoLevelVec, Finset.mem_singleton, ↓reduceIte, hij, hij.symm]
    unfold tauPlus tauMinus
    rw [hPi, hPj]
    set ri := Real.sqrt (w.p i / (1 - w.p i))
    set rj := Real.sqrt (w.p j / (1 - w.p j))
    have htau_i : w.p i * Real.sqrt ((1 - w.p i) / w.p i) = (1 - w.p i) * ri := by
      have h1 : (w.p i * Real.sqrt ((1 - w.p i) / w.p i)) ^ 2 = ((1 - w.p i) * ri) ^ 2 := by
        dsimp [ri]
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos h1mpi hpi0).le,
            Real.sq_sqrt (div_pos hpi0 h1mpi).le]
        field_simp [hpi0.ne', h1mpi.ne']
      have hpL : 0 ≤ w.p i * Real.sqrt ((1 - w.p i) / w.p i) := by positivity
      have hpR : 0 ≤ (1 - w.p i) * ri := by dsimp [ri]; positivity
      nlinarith
    have htau_j : w.p j * Real.sqrt ((1 - w.p j) / w.p j) = (1 - w.p j) * rj := by
      have h1 : (w.p j * Real.sqrt ((1 - w.p j) / w.p j)) ^ 2 = ((1 - w.p j) * rj) ^ 2 := by
        dsimp [rj]
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos h1mpj hpj0).le,
            Real.sq_sqrt (div_pos hpj0 h1mpj).le]
        field_simp [hpj0.ne', h1mpj.ne']
      have hpL : 0 ≤ w.p j * Real.sqrt ((1 - w.p j) / w.p j) := by positivity
      have hpR : 0 ≤ (1 - w.p j) * rj := by dsimp [rj]; positivity
      nlinarith
    have hlin_cancel :
        w.p i * Real.sqrt ((1 - w.p i) / w.p i) * (-rj) +
        (w.p j * (-ri) * Real.sqrt ((1 - w.p j) / w.p j) +
          (1 - w.p i - w.p j) * (-ri * -rj)) = -(ri * rj) := by
      have hi_term : w.p i * Real.sqrt ((1 - w.p i) / w.p i) * (-rj) =
          -(1 - w.p i) * (ri * rj) := by rw [htau_i]; ring
      have hj_term : w.p j * (-ri) * Real.sqrt ((1 - w.p j) / w.p j) =
          -(1 - w.p j) * (ri * rj) := by
        calc w.p j * (-ri) * Real.sqrt ((1 - w.p j) / w.p j)
            = (w.p j * Real.sqrt ((1 - w.p j) / w.p j)) * (-ri) := by ring
          _ = -(1 - w.p j) * (ri * rj) := by rw [htau_j]; ring
      rw [hi_term, hj_term]; ring
    rw [hlin_cancel]
    dsimp [ri, rj]
    rw [← Real.sqrt_mul (div_pos hpi0 h1mpi).le]
    congr 1
    field_simp [h1mpi.ne', h1mpj.ne']
  -- (3) Heavy vertex `p_i > 1/2` gives `λ_3({i}) < 0`:
  refine ⟨hrec, hinner, ?_⟩
  intro hheavy
  rw [lambda3_twoLevel_formula d hprop_i, hPi]
  have hpref_pos : 0 < 2 * Real.sqrt (d.A + 1) / (d.A + 2) := by
    have hA : 0 < d.A := d.A_pos
    positivity
  have hden_pos : 0 < Real.sqrt (w.p i * (1 - w.p i)) :=
    Real.sqrt_pos.mpr (mul_pos hpi0 h1mpi)
  have hnum_neg : 1 - 2 * w.p i < 0 := by linarith
  exact mul_neg_of_pos_of_neg hpref_pos (div_neg_of_neg_of_pos hnum_neg hden_pos)

end

end DirichletMomentTensors

