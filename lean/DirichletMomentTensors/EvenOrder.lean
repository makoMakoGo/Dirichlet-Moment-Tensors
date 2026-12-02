import DirichletMomentTensors.Model

/-!
# Fourth-Order Partition Classification and Sixth-Order Transition (Section 4.2–4.5)

This module formalizes Subsections 4.2–4.5 of *On the Real Eigenstructure and Optimization
Landscape of Dirichlet Moment Tensors*:
* Normalized quartic objective `J(t) = (1/4) μ_4(t)`, KKT equations `t_i^3 - ℓ t_i - β = 0`,
  and constrained Hessian quadratic form `∑_i p_i (3 t_i^2 - ℓ) h_i^2`;
* **Theorem 4.2 (`Exhaustive fourth-order representation`)**: two-level bipartitions, unique
  non-uniform three-block antipodal pairs `(a, b, c) ∝ (Q - R, R - P, P - Q)`, and continuous
  critical circles when `P = Q = R = 1/3`;
* **Corollary 4.3 (`Generic fourth-order count`)**: exact count `(3^(n-1) - 1) / 2` of projective
  eigenlines (`3^(n-1) - 1` unit eigenvectors);
* **Theorem 4.4 (`Generic fourth-order inertia`)**: exact two-level eigenvalues
  `(2 - 3P)/(P(1-P))` and `(3P - 1)/(P(1-P))`, three-level within-block signs `(4.9)`,
  between-block curvature formula `(4.10)`, and sign dichotomy `Q > 1/3` vs `Q < 1/3`;
* **Corollary 4.5 (`Fourth-order maxima`)**: strict local-maximum characterization and exact
  line count `(n - k) + k.choose 2` where `k = #{i : p_i > 1/3}`, plus **Example 4.6**;
* **Proposition 4.7 (`Sixth-order vertex transition`)**: exact singleton curvature formula
  `D_6(P, A)` (`(4.13)`) and concentration sign-reversal at `P = 19/50, A_* = 1180/589`.
-/

open scoped BigOperators

namespace DirichletMomentTensors

noncomputable section

/-! ### Subsection 4.2: Quartic KKT equations and Theorem 4.2 -/

/-- Normalized quartic objective `J(t) = (1/4) ∑_{i=1}^n p_i t_i^4` (`Equation (4.1)`). -/
def quarticObj {n : ℕ} (w : SimplexWeights n) (t : Fin n → ℝ) : ℝ :=
  (1 / 4 : ℝ) * weightedMu w 4 t

/-- Stationarity of `t ∈ ℳ_p` for `J|_{ℳ_p}` (`Equation (4.2)`). -/
def IsQuarticStationary {n : ℕ} (w : SimplexWeights n) (t : Fin n → ℝ) : Prop :=
  t ∈ WeightedSphere w ∧ ∃ ℓ β : ℝ, ∀ i : Fin n, (t i) ^ 3 - ℓ * t i - β = 0

/-- Constrained Hessian quadratic form of `J` on `T_t ℳ_p` (`Equation (4.3)`). -/
def quarticHessForm {n : ℕ} (w : SimplexWeights n) (t : Fin n → ℝ) (ℓ : ℝ)
    (h : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w.p i * (3 * (t i) ^ 2 - ℓ) * (h i) ^ 2

/-- Euler identity `ℓ = μ_4(t)` at any quartic stationary point (`Equation (4.2)`). -/
theorem quartic_multiplier_eq_mu4 {n : ℕ} (w : SimplexWeights n) {t : Fin n → ℝ}
    (ht : t ∈ WeightedSphere w) {ℓ β : ℝ}
    (hkkt : ∀ i : Fin n, (t i) ^ 3 - ℓ * t i - β = 0) :
    ℓ = weightedMu w 4 t := by
  rcases ht with ⟨h1, h2⟩
  have hsum : ∑ i : Fin n, w.p i * t i * ((t i) ^ 3 - ℓ * t i - β) = 0 := by
    simp [hkkt]
  have hexpand :
      (∑ i : Fin n, w.p i * t i * ((t i) ^ 3 - ℓ * t i - β)) =
      weightedMu w 4 t - ℓ * weightedNormSq w t - β * weightedInner w t (fun _ => 1) := by
    unfold weightedMu weightedNormSq weightedInner
    calc
      ∑ i : Fin n, w.p i * t i * ((t i) ^ 3 - ℓ * t i - β)
          = ∑ i : Fin n, (w.p i * (t i) ^ 4 - ℓ * (w.p i * t i * t i) - β * (w.p i * t i * 1)) := by
            apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, h1, h2] at hsum
  linarith

/-- A depressed cubic `s^3 - ℓ s - β` has Vieta sum `a + b + c = 0` across any three distinct
roots, and admits no fourth distinct root. -/
lemma depressed_cubic_three_roots {ℓ β a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ^ 3 - ℓ * a - β = 0) (hb : b ^ 3 - ℓ * b - β = 0) (hc : c ^ 3 - ℓ * c - β = 0) :
    a + b + c = 0 ∧ ℓ = -(a * b + b * c + c * a) ∧ β = a * b * c ∧
    ∀ d : ℝ, d ^ 3 - ℓ * d - β = 0 → (d = a ∨ d = b ∨ d = c) := by
  have hab' : a ^ 2 + a * b + b ^ 2 = ℓ := by
    have hdiff : (a - b) * (a ^ 2 + a * b + b ^ 2 - ℓ) = 0 := by linarith [ha, hb]
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact False.elim (hab (sub_eq_zero.mp h0))
    · linarith
  have hbc' : b ^ 2 + b * c + c ^ 2 = ℓ := by
    have hdiff : (b - c) * (b ^ 2 + b * c + c ^ 2 - ℓ) = 0 := by linarith [hb, hc]
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact False.elim (hbc (sub_eq_zero.mp h0))
    · linarith
  have hsum0 : a + b + c = 0 := by
    have hdiff : (a - c) * (a + b + c) = 0 := by linarith [hab', hbc']
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact False.elim (hac (sub_eq_zero.mp h0))
    · exact h0
  have hc_eq : c = -(a + b) := by linarith [hsum0]
  have hℓ : ℓ = -(a * b + b * c + c * a) := by
    rw [hc_eq, ← hab']
    ring
  have hβ : β = a * b * c := by
    have hβ0 : β = a ^ 3 - ℓ * a := by linarith [ha]
    rw [hβ0, hℓ, hc_eq]
    ring
  refine ⟨hsum0, hℓ, hβ, ?_⟩
  intro d hd
  have hfac : (d - a) * (d - b) * (d - c) = 0 := by
    calc
      (d - a) * (d - b) * (d - c)
          = d ^ 3 - (a + b + c) * d ^ 2 + (a * b + b * c + c * a) * d - a * b * c := by ring
      _ = d ^ 3 - ℓ * d - β := by rw [hsum0, hℓ, hβ]; ring
      _ = 0 := hd
  rcases mul_eq_zero.mp hfac with hab_prod | hdc
  · rcases mul_eq_zero.mp hab_prod with hda | hdb
    · exact Or.inl (sub_eq_zero.mp hda)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hdb))
  · exact Or.inr (Or.inr (sub_eq_zero.mp hdc))

/-- Ordered three-block partition of `Fin n`. -/
structure ThreeBlockPartition (n : ℕ) where
  S₁ : Finset (Fin n)
  S₂ : Finset (Fin n)
  S₃ : Finset (Fin n)
  ne₁ : S₁.Nonempty
  ne₂ : S₂.Nonempty
  ne₃ : S₃.Nonempty
  disj₁₂ : Disjoint S₁ S₂
  disj₁₃ : Disjoint S₁ S₃
  disj₂₃ : Disjoint S₂ S₃
  cover : S₁ ∪ S₂ ∪ S₃ = Finset.univ

namespace ThreeBlockPartition

def P {n : ℕ} (w : SimplexWeights n) (B : ThreeBlockPartition n) : ℝ := subsetMass w B.S₁
def Q {n : ℕ} (w : SimplexWeights n) (B : ThreeBlockPartition n) : ℝ := subsetMass w B.S₂
def R {n : ℕ} (w : SimplexWeights n) (B : ThreeBlockPartition n) : ℝ := subsetMass w B.S₃

lemma masses_pos_and_sum {n : ℕ} (w : SimplexWeights n) (B : ThreeBlockPartition n) :
    0 < B.P w ∧ 0 < B.Q w ∧ 0 < B.R w ∧ B.P w + B.Q w + B.R w = 1 := by
  refine ⟨Finset.sum_pos (fun i _ => w.hp i) B.ne₁,
          Finset.sum_pos (fun i _ => w.hp i) B.ne₂,
          Finset.sum_pos (fun i _ => w.hp i) B.ne₃, ?_⟩
  unfold P Q R subsetMass
  have hd : Disjoint (B.S₁ ∪ B.S₂) B.S₃ := Finset.disjoint_union_left.mpr ⟨B.disj₁₃, B.disj₂₃⟩
  rw [← Finset.sum_union B.disj₁₂, ← Finset.sum_union hd, B.cover, w.hsum]

/-- Block-constant vector taking values `a, b, c` on `S₁, S₂, S₃`. -/
def blockVec {n : ℕ} (B : ThreeBlockPartition n) (a b c : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ B.S₁ then a else if i ∈ B.S₂ then b else c

lemma blockVec_eval {n : ℕ} (B : ThreeBlockPartition n) (a b c : ℝ) (i : Fin n) :
    (i ∈ B.S₁ → B.blockVec a b c i = a) ∧
    (i ∈ B.S₂ → B.blockVec a b c i = b) ∧
    (i ∈ B.S₃ → B.blockVec a b c i = c) := by
  refine ⟨fun h1 => by simp [blockVec, h1],
          fun h2 => by
            have hn1 : i ∉ B.S₁ := Finset.disjoint_right.mp B.disj₁₂ h2
            simp [blockVec, hn1, h2],
          fun h3 => by
            have hn1 : i ∉ B.S₁ := Finset.disjoint_right.mp B.disj₁₃ h3
            have hn2 : i ∉ B.S₂ := Finset.disjoint_right.mp B.disj₂₃ h3
            simp [blockVec, hn1, hn2]⟩

lemma sum_over_blocks {n : ℕ} (B : ThreeBlockPartition n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = (∑ i ∈ B.S₁, f i) + (∑ i ∈ B.S₂, f i) + (∑ i ∈ B.S₃, f i) := by
  have hd : Disjoint (B.S₁ ∪ B.S₂) B.S₃ := Finset.disjoint_union_left.mpr ⟨B.disj₁₃, B.disj₂₃⟩
  rw [← Finset.sum_union B.disj₁₂, ← Finset.sum_union hd, B.cover]

lemma blockVec_mem_sphere_iff {n : ℕ} (w : SimplexWeights n) (B : ThreeBlockPartition n)
    (a b c : ℝ) :
    B.blockVec a b c ∈ WeightedSphere w ↔
      (B.P w * a + B.Q w * b + B.R w * c = 0 ∧
       B.P w * a ^ 2 + B.Q w * b ^ 2 + B.R w * c ^ 2 = 1) := by
  change (∑ i : Fin n, w.p i * B.blockVec a b c i * 1 = 0 ∧
          ∑ i : Fin n, w.p i * B.blockVec a b c i * B.blockVec a b c i = 1) ↔
    ((∑ i ∈ B.S₁, w.p i) * a + (∑ i ∈ B.S₂, w.p i) * b + (∑ i ∈ B.S₃, w.p i) * c = 0 ∧
     (∑ i ∈ B.S₁, w.p i) * a ^ 2 + (∑ i ∈ B.S₂, w.p i) * b ^ 2 + (∑ i ∈ B.S₃, w.p i) * c ^ 2 = 1)
  rw [B.sum_over_blocks, B.sum_over_blocks]
  have s1_lin : (∑ i ∈ B.S₁, w.p i * B.blockVec a b c i * 1) = (∑ i ∈ B.S₁, w.p i) * a := by
    calc
      (∑ i ∈ B.S₁, w.p i * B.blockVec a b c i * 1)
          = ∑ i ∈ B.S₁, w.p i * a :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).1 hi]; ring)
      _ = (∑ i ∈ B.S₁, w.p i) * a := by rw [← Finset.sum_mul]
  have s2_lin : (∑ i ∈ B.S₂, w.p i * B.blockVec a b c i * 1) = (∑ i ∈ B.S₂, w.p i) * b := by
    calc
      (∑ i ∈ B.S₂, w.p i * B.blockVec a b c i * 1)
          = ∑ i ∈ B.S₂, w.p i * b :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).2.1 hi]; ring)
      _ = (∑ i ∈ B.S₂, w.p i) * b := by rw [← Finset.sum_mul]
  have s3_lin : (∑ i ∈ B.S₃, w.p i * B.blockVec a b c i * 1) = (∑ i ∈ B.S₃, w.p i) * c := by
    calc
      (∑ i ∈ B.S₃, w.p i * B.blockVec a b c i * 1)
          = ∑ i ∈ B.S₃, w.p i * c :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).2.2 hi]; ring)
      _ = (∑ i ∈ B.S₃, w.p i) * c := by rw [← Finset.sum_mul]
  have s1_sq : (∑ i ∈ B.S₁, w.p i * B.blockVec a b c i * B.blockVec a b c i) =
      (∑ i ∈ B.S₁, w.p i) * a ^ 2 := by
    calc
      (∑ i ∈ B.S₁, w.p i * B.blockVec a b c i * B.blockVec a b c i)
          = ∑ i ∈ B.S₁, w.p i * a ^ 2 :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).1 hi]; ring)
      _ = (∑ i ∈ B.S₁, w.p i) * a ^ 2 := by rw [← Finset.sum_mul]
  have s2_sq : (∑ i ∈ B.S₂, w.p i * B.blockVec a b c i * B.blockVec a b c i) =
      (∑ i ∈ B.S₂, w.p i) * b ^ 2 := by
    calc
      (∑ i ∈ B.S₂, w.p i * B.blockVec a b c i * B.blockVec a b c i)
          = ∑ i ∈ B.S₂, w.p i * b ^ 2 :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).2.1 hi]; ring)
      _ = (∑ i ∈ B.S₂, w.p i) * b ^ 2 := by rw [← Finset.sum_mul]
  have s3_sq : (∑ i ∈ B.S₃, w.p i * B.blockVec a b c i * B.blockVec a b c i) =
      (∑ i ∈ B.S₃, w.p i) * c ^ 2 := by
    calc
      (∑ i ∈ B.S₃, w.p i * B.blockVec a b c i * B.blockVec a b c i)
          = ∑ i ∈ B.S₃, w.p i * c ^ 2 :=
            Finset.sum_congr rfl (fun i hi => by rw [(B.blockVec_eval a b c i).2.2 hi]; ring)
      _ = (∑ i ∈ B.S₃, w.p i) * c ^ 2 := by rw [← Finset.sum_mul]
  rw [s1_lin, s2_lin, s3_lin, s1_sq, s2_sq, s3_sq]

end ThreeBlockPartition

/-- **Theorem 4.2(a) sufficiency**: Every two-level bipartition vector `t^S` is quartic stationary. -/
theorem twoLevel_isQuarticStationary {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) :
    IsQuarticStationary w (twoLevelVec w S) := by
  refine ⟨twoLevelVec_mem_weightedSphere w hS, ?_⟩
  set a := tauPlus w S
  set b := tauMinus w S
  obtain ⟨_, _, hlt⟩ := tauPlus_pos_tauMinus_neg w hS
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
  set ℓ := (a ^ 3 - b ^ 3) / (a - b)
  set β := a ^ 3 - ℓ * a
  refine ⟨ℓ, β, fun i => ?_⟩
  unfold twoLevelVec
  by_cases hi : i ∈ S
  · simp [hi, a, β]
  · simp only [hi, ↓reduceIte]
    change b ^ 3 - ℓ * b - (a ^ 3 - ℓ * a) = 0
    have : ℓ * (a - b) = a ^ 3 - b ^ 3 := div_mul_cancel₀ _ hne
    linarith

/-- **Theorem 4.2(b) & (c) sufficiency**: Any three-block vector `t ∈ ℳ_p` with `a + b + c = 0`
(in particular `(a, b, c) ∝ (Q - R, R - P, P - Q)` or any point on the `P = Q = R = 1/3` circle)
is quartic stationary. -/
theorem threeBlock_zero_sum_isQuarticStationary {n : ℕ} (w : SimplexWeights n)
    (B : ThreeBlockPartition n) {a b c : ℝ}
    (hsphere : B.blockVec a b c ∈ WeightedSphere w) (hzero : a + b + c = 0) :
    IsQuarticStationary w (B.blockVec a b c) := by
  refine ⟨hsphere, -(a * b + b * c + c * a), a * b * c, fun i => ?_⟩
  have hroot : ∀ s : ℝ, s = a ∨ s = b ∨ s = c →
      s ^ 3 - (-(a * b + b * c + c * a)) * s - a * b * c = 0 := by
    intro s hs
    have hfac : (s - a) * (s - b) * (s - c) = 0 := by
      rcases hs with rfl | rfl | rfl <;> ring
    calc
      s ^ 3 - (-(a * b + b * c + c * a)) * s - a * b * c
          = (s - a) * (s - b) * (s - c) + (a + b + c) * s ^ 2 := by ring
      _ = 0 := by rw [hfac, hzero]; ring
  have hmem : i ∈ B.S₁ ∪ B.S₂ ∪ B.S₃ := B.cover.symm ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [(B.blockVec_eval a b c i).1 h1]; exact hroot a (Or.inl rfl)
    · rw [(B.blockVec_eval a b c i).2.1 h2]; exact hroot b (Or.inr (Or.inl rfl))
  · rw [(B.blockVec_eval a b c i).2.2 h3]; exact hroot c (Or.inr (Or.inr rfl))

/-- **Theorem 4.2(b)–(c) necessity (plane intersection law)**: Any genuine three-level quartic
stationary point with levels `a, b, c` on blocks of masses `P, Q, R` satisfies BOTH:
* when `(P, Q, R) ≠ (1/3, 1/3, 1/3)`, `(a, b, c) = γ • (Q - R, R - P, P - Q)` for a unique `γ`;
* when `P = Q = R = 1/3`, `a + b + c = 0` and `(a^2 + b^2 + c^2) / 3 = 1`. -/
theorem quartic_three_level_structure {P Q R a b c ℓ β : ℝ}
    (hsumP : P + Q + R = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ^ 3 - ℓ * a - β = 0) (hb : b ^ 3 - ℓ * b - β = 0) (hc : c ^ 3 - ℓ * c - β = 0)
    (hmean : P * a + Q * b + R * c = 0) (hnorm : P * a ^ 2 + Q * b ^ 2 + R * c ^ 2 = 1) :
    a + b + c = 0 ∧
    ((P = 1 / 3 ∧ Q = 1 / 3 ∧ R = 1 / 3 ∧ (a ^ 2 + b ^ 2 + c ^ 2) / 3 = 1) ∨
     (¬(P = 1 / 3 ∧ Q = 1 / 3 ∧ R = 1 / 3) ∧
      ∃ γ : ℝ, γ ≠ 0 ∧ a = γ * (Q - R) ∧ b = γ * (R - P) ∧ c = γ * (P - Q))) := by
  obtain ⟨hzero, _, _, _⟩ := depressed_cubic_three_roots hab hbc hac ha hb hc
  refine ⟨hzero, ?_⟩
  by_cases hunif : P = 1 / 3 ∧ Q = 1 / 3 ∧ R = 1 / 3
  · rcases hunif with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl, by linarith⟩
  · right
    refine ⟨hunif, ?_⟩
    have hc_eq : c = -a - b := by linarith [hzero]
    have ha_eq : a = -b - c := by linarith [hzero]
    have hb_eq : b = -a - c := by linarith [hzero]
    have rel1 : (R - P) * a = (Q - R) * b := by
      have hm := hmean; rw [hc_eq] at hm; linarith
    have rel2 : (P - Q) * b = (R - P) * c := by
      have hm := hmean; rw [ha_eq] at hm; linarith
    have rel3 : (Q - R) * c = (P - Q) * a := by
      have hm := hmean; rw [hb_eq] at hm; linarith
    by_cases hQR : Q - R ≠ 0
    · refine ⟨a / (Q - R), ?_, ?_, ?_, ?_⟩
      · intro h0
        have ha0 : a = 0 := (div_eq_zero_iff.mp h0).resolve_right hQR
        have hb0 : b = 0 := by
          have r1 := rel1; rw [ha0, mul_zero] at r1
          exact (mul_eq_zero.mp r1.symm).resolve_left hQR
        exact hab (ha0.trans hb0.symm)
      · exact (div_mul_cancel₀ a hQR).symm
      · field_simp [hQR]; linarith [rel1]
      · field_simp [hQR]; linarith [rel3]
    · rw [not_ne_iff] at hQR
      have hRP : R - P ≠ 0 := by
        intro hRP0
        apply hunif
        refine ⟨by linarith, by linarith, by linarith⟩
      refine ⟨b / (R - P), ?_, ?_, ?_, ?_⟩
      · intro h0
        have hb0 : b = 0 := (div_eq_zero_iff.mp h0).resolve_right hRP
        have hc0 : c = 0 := by
          have r2 := rel2; rw [hb0, mul_zero] at r2
          exact (mul_eq_zero.mp r2.symm).resolve_left hRP
        exact hbc (hb0.trans hc0.symm)
      · field_simp [hRP]; linarith [rel1]
      · exact (div_mul_cancel₀ b hRP).symm
      · field_simp [hRP]; linarith [rel2]

/-! ### Subsection 4.3 & 4.4: Generic fourth-order count, Hessian inertia, and maxima count -/

lemma fourth_order_count_arith {n : ℕ} (hn : 1 ≤ n) :
    3 * 2 ^ n - 3 ≤ 3 ^ n ∧
    (2 ^ n - 2) / 2 + (3 ^ n - (3 * 2 ^ n - 3)) / 6 = (3 ^ (n - 1) - 1) / 2 ∧
    (2 ^ n - 2) + (3 ^ n - (3 * 2 ^ n - 3)) / 3 = 3 ^ (n - 1) - 1 ∧
    3 ^ n - (3 * 2 ^ n - 3) = 3 ^ n + 3 - 3 * 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  clear hn
  simp only [Nat.add_sub_cancel]
  have hpow : ∀ r : ℕ, 2 ^ (r + 1) ≤ 3 ^ r + 1 := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      calc 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
        _ ≤ 2 * (3 ^ r + 1) := by omega
        _ ≤ 3 * 3 ^ r + 1 := by omega
        _ = 3 ^ (r + 1) + 1 := by ring
  have hodd3 : ∀ r : ℕ, ∃ q, 3 ^ r = 2 * q + 1 := by
    intro r
    induction r with
    | zero => exact ⟨0, rfl⟩
    | succ r ih =>
      rcases ih with ⟨q, hq⟩
      exact ⟨3 * q + 1, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := hodd3 m
  have hm_pow := hpow m
  have hk1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h3m1 : 3 ^ (m + 1) = 6 * q + 3 := by rw [pow_succ, hq]; ring
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [h2m1, hq] at hm_pow
  rw [h3m1, hq, h2m1]
  omega

/-- **Corollary 4.3 (`Generic fourth-order count`)**: For `n ≥ 1`, the number of surjective
three-block labelings `Fin n → Fin 3` (equivalently ordered 3-partitions `(S₁, S₂, S₃)`) is
`3 ^ n - 3 * 2 ^ n + 3`, and combining unordered 2-block partitions `(2^n - 2)/2` with unordered
3-block partitions `(3^n - 3 * 2^n + 3)/6` yields `(3 ^ (n - 1) - 1) / 2` projective eigenlines
(and `3 ^ (n - 1) - 1` unit eigenvectors). -/
theorem generic_fourth_order_count {n : ℕ} (hn : 1 ≤ n) :
    open Classical in
    let twoOrdered := ((Finset.univ : Finset (Finset (Fin n))).filter IsProperNonempty).card
    let threeOrdered := ((Finset.univ : Finset (Fin n → Fin 3)).filter Function.Surjective).card
    threeOrdered = 3 ^ n + 3 - 3 * 2 ^ n ∧
    twoOrdered / 2 + threeOrdered / 6 = (3 ^ (n - 1) - 1) / 2 ∧
    twoOrdered + threeOrdered / 3 = 3 ^ (n - 1) - 1 := by
  classical
  intro twoOrdered threeOrdered
  have htwo : twoOrdered = 2 ^ n - 2 := card_properNonempty_finsets hn
  set A : Fin 3 → Finset (Fin n → Fin 3) :=
    fun k => Finset.univ.filter (fun f => ∀ i, f i ≠ k)
  have hA_card : ∀ k : Fin 3, (A k).card = 2 ^ n := by
    intro k
    let u : Fin 3 := if k = 0 then 1 else 0
    let v : Fin 3 := if k = 2 then 1 else 2
    have huv : u ≠ v := by dsimp [u, v]; fin_cases k <;> decide
    have huk : u ≠ k := by dsimp [u]; fin_cases k <;> decide
    have hvk : v ≠ k := by dsimp [v]; fin_cases k <;> decide
    have hcover : ∀ y : Fin 3, y ≠ k → (y = u ∨ y = v) := by
      intro y hy; dsimp [u, v]; fin_cases k <;> fin_cases y <;> simp_all
    have hbij : (Finset.univ : Finset (Fin n → Bool)).card = (A k).card := by
      apply Finset.card_bij (fun (g : Fin n → Bool) _ => fun i => if g i then u else v)
      · intro g _
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i; by_cases hg : g i <;> simp [hg, huk, hvk]
      · intro g₁ _ g₂ _ heq
        ext i
        have hi := congr_fun heq i
        cases hg1 : g₁ i <;> cases hg2 : g₂ i <;> simp [hg1, hg2, huv, huv.symm] at hi ⊢
      · intro f hf
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨fun i => decide (f i = u), Finset.mem_univ _, ?_⟩
        ext i
        rcases hcover (f i) (hf i) with hfu | hfv
        · simp [hfu]
        · simp [hfv, huv.symm]
    rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have i0 : Fin n := ⟨0, hn⟩
  have hA01 : A 0 ∩ A 1 = {fun _ => 2} := by
    ext f; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩; ext i
      have hi0 : (f i).val ≠ 0 := fun he => h0 i (Fin.ext he)
      have hi1 : (f i).val ≠ 1 := fun he => h1 i (Fin.ext he)
      have hlt := (f i).isLt
      change (f i).val = 2; omega
    · rintro rfl; exact ⟨fun _ => by dsimp; decide, fun _ => by dsimp; decide⟩
  have hA02 : A 0 ∩ A 2 = {fun _ => 1} := by
    ext f; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h2⟩; ext i
      have hi0 : (f i).val ≠ 0 := fun he => h0 i (Fin.ext he)
      have hi2 : (f i).val ≠ 2 := fun he => h2 i (Fin.ext he)
      have hlt := (f i).isLt
      change (f i).val = 1; omega
    · rintro rfl; exact ⟨fun _ => by dsimp; decide, fun _ => by dsimp; decide⟩
  have hA12 : A 1 ∩ A 2 = {fun _ => 0} := by
    ext f; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; ext i
      have hi1 : (f i).val ≠ 1 := fun he => h1 i (Fin.ext he)
      have hi2 : (f i).val ≠ 2 := fun he => h2 i (Fin.ext he)
      have hlt := (f i).isLt
      change (f i).val = 0; omega
    · rintro rfl; exact ⟨fun _ => by dsimp; decide, fun _ => by dsimp; decide⟩
  have hcard01 : (A 0 ∪ A 1).card = 2 * 2 ^ n - 1 := by
    have := Finset.card_union_add_card_inter (A 0) (A 1)
    rw [hA_card 0, hA_card 1, hA01, Finset.card_singleton] at this
    omega
  have hinter2 : (A 0 ∪ A 1) ∩ A 2 = {(fun _ => 1), (fun _ => 0)} := by
    rw [Finset.union_inter_distrib_right, hA02, hA12]; rfl
  have hne10 : (fun _ : Fin n => (1 : Fin 3)) ≠ (fun _ => 0) := by
    intro h; have := congr_fun h i0; revert this; decide
  have hcard012 : (A 0 ∪ A 1 ∪ A 2).card = 3 * 2 ^ n - 3 := by
    have := Finset.card_union_add_card_inter (A 0 ∪ A 1) (A 2)
    rw [hcard01, hA_card 2, hinter2, Finset.card_pair hne10] at this
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hsurj_sdiff : Finset.univ.filter (Function.Surjective (α := Fin n) (β := Fin 3)) =
      Finset.univ \ (A 0 ∪ A 1 ∪ A 2) := by
    ext f
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · intro hsurj hbad
      rcases hbad with (hbad01 | h2)
      · rcases hbad01 with h0 | h1
        · obtain ⟨i, hi⟩ := hsurj 0; exact h0 i hi
        · obtain ⟨i, hi⟩ := hsurj 1; exact h1 i hi
      · obtain ⟨i, hi⟩ := hsurj 2; exact h2 i hi
    · intro hgood y
      by_contra hny
      have hforall : ∀ i : Fin n, f i ≠ y := fun i hi => hny ⟨i, hi⟩
      fin_cases y
      · exact hgood (Or.inl (Or.inl hforall))
      · exact hgood (Or.inl (Or.inr hforall))
      · exact hgood (Or.inr hforall)
  obtain ⟨_, ha1, ha2, ha3⟩ := fourth_order_count_arith hn
  have hthree_raw : threeOrdered = 3 ^ n - (3 * 2 ^ n - 3) := by
    dsimp [threeOrdered]
    rw [hsurj_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard012]
  rw [htwo, hthree_raw]
  exact ⟨ha3, ha1, ha2⟩

/-- Sharp hyperplane-avoidance condition `(4.5)`: no proper nonempty subset has mass `1/3`. -/
def NoOneThirdSubset {n : ℕ} (w : SimplexWeights n) : Prop :=
  ∀ S : Finset (Fin n), IsProperNonempty S → subsetMass w S ≠ 1 / 3

/-- **Theorem 4.4(a), Equation (4.7)**: At any two-level point `t^S` of mass `P = P_S`,
`μ_4(t^S) = (1 - 3P + 3P^2) / (P(1-P))`, and the diagonal Hessian coefficients on `S` and `S^c`
equal `(2 - 3P) / (P(1-P))` and `(3P - 1) / (P(1-P))`, respectively. -/
theorem quartic_twoLevel_hessian_coeffs {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) :
    let P := subsetMass w S
    let ℓ := weightedMu w 4 (twoLevelVec w S)
    ℓ = (1 - 3 * P + 3 * P ^ 2) / (P * (1 - P)) ∧
    3 * (tauPlus w S) ^ 2 - ℓ = (2 - 3 * P) / (P * (1 - P)) ∧
    3 * (tauMinus w S) ^ 2 - ℓ = (3 * P - 1) / (P * (1 - P)) := by
  intro P ℓ
  obtain ⟨hP0, hP1⟩ := subsetMass_bounds w hS
  have h1mP : 0 < 1 - P := by linarith
  have hCompl : subsetMass w Sᶜ = 1 - P := by linarith [subsetMass_Compl w S]
  have hsq_plus : (tauPlus w S) ^ 2 = (1 - P) / P :=
    Real.sq_sqrt (div_pos h1mP hP0).le
  have hsq_minus : (tauMinus w S) ^ 2 = P / (1 - P) := by
    unfold tauMinus
    rw [neg_sq, Real.sq_sqrt (div_pos hP0 h1mP).le]
  have hℓ : ℓ = (1 - 3 * P + 3 * P ^ 2) / (P * (1 - P)) := by
    change weightedMu w 4 (twoLevelVec w S) = _
    unfold weightedMu twoLevelVec
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 4) =
        P * ((tauPlus w S) ^ 2) ^ 2 := by
      calc
        (∑ i ∈ S, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 4)
            = ∑ i ∈ S, w.p i * ((tauPlus w S) ^ 2) ^ 2 :=
              Finset.sum_congr rfl (fun i hi => by simp only [hi, ↓reduceIte]; ring)
        _ = P * ((tauPlus w S) ^ 2) ^ 2 := by rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 4) =
        (1 - P) * ((tauMinus w S) ^ 2) ^ 2 := by
      calc
        (∑ i ∈ Sᶜ, w.p i * (if i ∈ S then tauPlus w S else tauMinus w S) ^ 4)
            = ∑ i ∈ Sᶜ, w.p i * ((tauMinus w S) ^ 2) ^ 2 :=
              Finset.sum_congr rfl (fun i hi => by
                simp only [Finset.mem_compl.mp hi, ↓reduceIte]; ring)
        _ = (1 - P) * ((tauMinus w S) ^ 2) ^ 2 := by
              rw [← Finset.sum_mul, ← subsetMass, hCompl]
    rw [hs1, hs2, hsq_plus, hsq_minus]
    field_simp [hP0.ne', h1mP.ne']
    ring
  refine ⟨hℓ, ?_, ?_⟩
  · rw [hsq_plus, hℓ]; field_simp [hP0.ne', h1mP.ne']; ring
  · rw [hsq_minus, hℓ]; field_simp [hP0.ne', h1mP.ne']; ring

/-- Tangent equations at `t^S` decouple into zero-block-sum equations on `S` and `S^c`. -/
lemma tangent_twoLevel_iff {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) (h : Fin n → ℝ) :
    h ∈ TangentSpaceMp w (twoLevelVec w S) ↔
      (∑ i ∈ S, w.p i * h i = 0 ∧ ∑ i ∈ Sᶜ, w.p i * h i = 0) := by
  obtain ⟨_, _, hlt⟩ := tauPlus_pos_tauMinus_neg w hS
  change (∑ i : Fin n, w.p i * h i * 1 = 0 ∧
          ∑ i : Fin n, w.p i * h i * (if i ∈ S then tauPlus w S else tauMinus w S) = 0) ↔
    (∑ i ∈ S, w.p i * h i = 0 ∧ ∑ i ∈ Sᶜ, w.p i * h i = 0)
  simp only [mul_one]
  rw [← Finset.sum_add_sum_compl S,
      ← Finset.sum_add_sum_compl S (f := fun i => w.p i * h i * _)]
  have hs1 : (∑ i ∈ S, w.p i * h i * (if i ∈ S then tauPlus w S else tauMinus w S)) =
      tauPlus w S * ∑ i ∈ S, w.p i * h i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i hi; simp only [hi, ↓reduceIte]; ring
  have hs2 : (∑ i ∈ Sᶜ, w.p i * h i * (if i ∈ S then tauPlus w S else tauMinus w S)) =
      tauMinus w S * ∑ i ∈ Sᶜ, w.p i * h i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i hi; simp only [Finset.mem_compl.mp hi, ↓reduceIte]; ring
  rw [hs1, hs2]
  constructor
  · rintro ⟨hsum, htau⟩
    have hC_eq : (∑ i ∈ Sᶜ, w.p i * h i) = -(∑ i ∈ S, w.p i * h i) := by linarith
    have hdiff : (tauPlus w S - tauMinus w S) * (∑ i ∈ S, w.p i * h i) = 0 := by
      rw [hC_eq] at htau; linarith
    have hS0 : ∑ i ∈ S, w.p i * h i = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne')
    exact ⟨hS0, by linarith⟩
  · rintro ⟨hS0, hC0⟩
    exact ⟨by linarith, by rw [hS0, hC0]; ring⟩

/-- **Theorem 4.4(a) quadratic form**: Exact spectral block decomposition of `Hess_{ℳ_p} J(t^S)`. -/
theorem quartic_twoLevel_hessian_decomp {n : ℕ} (w : SimplexWeights n) {S : Finset (Fin n)}
    (hS : IsProperNonempty S) (h : Fin n → ℝ) :
    let P := subsetMass w S
    let ℓ := weightedMu w 4 (twoLevelVec w S)
    quarticHessForm w (twoLevelVec w S) ℓ h =
      ((2 - 3 * P) / (P * (1 - P))) * (∑ i ∈ S, w.p i * (h i) ^ 2) +
      ((3 * P - 1) / (P * (1 - P))) * (∑ i ∈ Sᶜ, w.p i * (h i) ^ 2) := by
  intro P ℓ
  obtain ⟨_, hplus, hminus⟩ := quartic_twoLevel_hessian_coeffs w hS
  unfold quarticHessForm
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hti : twoLevelVec w S i = tauPlus w S := by simp [twoLevelVec, hi]
    rw [hti, hplus]; ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hti : twoLevelVec w S i = tauMinus w S := by simp [twoLevelVec, Finset.mem_compl.mp hi]
    rw [hti, hminus]; ring

/-- **Theorem 4.4(b), Equations (4.9)–(4.10)**: At any genuine three-level quartic stationary point
`a < b < c` with masses `P, Q, R` under `(4.5)`, the within-block coefficients have signs `+, -, +`,
and the between-block direction `h_btw = (-y/P, (x+y)/Q, -x/R)` is strictly positive iff `Q > 1/3`
and strictly negative iff `Q < 1/3`. -/
theorem quartic_threeLevel_hessian_signs {P Q R a b c ℓ β : ℝ}
    (hP0 : 0 < P) (hQ0 : 0 < Q) (hR0 : 0 < R) (hsum : P + Q + R = 1)
    (hP3 : P ≠ 1 / 3) (_hQ3 : Q ≠ 1 / 3) (_hR3 : R ≠ 1 / 3)
    (hab : a < b) (hbc : b < c)
    (ha : a ^ 3 - ℓ * a - β = 0) (hb : b ^ 3 - ℓ * b - β = 0) (hc : c ^ 3 - ℓ * c - β = 0)
    (hmean : P * a + Q * b + R * c = 0) :
    let x := b - a
    let y := c - b
    let btwCurv :=
      P * (3 * a ^ 2 - ℓ) * (-y / P) ^ 2 +
      Q * (3 * b ^ 2 - ℓ) * ((x + y) / Q) ^ 2 +
      R * (3 * c ^ 2 - ℓ) * (-x / R) ^ 2
    3 * a ^ 2 - ℓ = x * (x + y) ∧ 0 < 3 * a ^ 2 - ℓ ∧
    3 * b ^ 2 - ℓ = -(x * y) ∧ 3 * b ^ 2 - ℓ < 0 ∧
    3 * c ^ 2 - ℓ = y * (x + y) ∧ 0 < 3 * c ^ 2 - ℓ ∧
    x * (1 - 3 * P) = y * (1 - 3 * R) ∧
    btwCurv = x * y * (x + y) * (y / P - (x + y) / Q + x / R) ∧
    ((Q > 1 / 3 → 0 < btwCurv ∧ P < 1 / 3 ∧ R < 1 / 3) ∧
     (Q < 1 / 3 → btwCurv < 0 ∧ P > 1 / 3 ∧ R > 1 / 3)) := by
  intro x y btwCurv
  have hx : 0 < x := sub_pos.mpr hab
  have hy : 0 < y := sub_pos.mpr hbc
  have hxy : 0 < x + y := add_pos hx hy
  obtain ⟨hzero, hℓ, _, _⟩ :=
    depressed_cubic_three_roots hab.ne hbc.ne (hab.trans hbc).ne ha hb hc
  have ha_xy : a = -(2 * x + y) / 3 := by dsimp [x, y]; linarith [hzero]
  have hb_xy : b = (x - y) / 3 := by dsimp [x, y]; linarith [hzero]
  have hc_xy : c = (x + 2 * y) / 3 := by dsimp [x, y]; linarith [hzero]
  have da : 3 * a ^ 2 - ℓ = x * (x + y) := by rw [hℓ, ha_xy, hb_xy, hc_xy]; ring
  have db : 3 * b ^ 2 - ℓ = -(x * y) := by rw [hℓ, ha_xy, hb_xy, hc_xy]; ring
  have dc : 3 * c ^ 2 - ℓ = y * (x + y) := by rw [hℓ, ha_xy, hb_xy, hc_xy]; ring
  have hbalance : x * (1 - 3 * P) = y * (1 - 3 * R) := by
    have hm := hmean
    have hQ_eq : Q = 1 - P - R := by linarith [hsum]
    rw [ha_xy, hb_xy, hc_xy, hQ_eq] at hm
    linarith
  have hbtw : btwCurv = x * y * (x + y) * (y / P - (x + y) / Q + x / R) := by
    dsimp [btwCurv]
    rw [da, db, dc]
    field_simp [hP0.ne', hQ0.ne', hR0.ne']
    ring
  refine ⟨da, by rw [da]; positivity, db, by rw [db]; exact neg_lt_zero.mpr (mul_pos hx hy),
          dc, by rw [dc]; positivity, hbalance, hbtw, ?_, ?_⟩
  · intro hQgt
    have hP_lt : P < 1 / 3 := by
      rcases lt_or_gt_of_ne hP3 with hlt | hgt
      · exact hlt
      · have h13P : 1 - 3 * P < 0 := by linarith
        have hprod : y * (1 - 3 * R) < 0 := hbalance ▸ mul_neg_of_pos_of_neg hx h13P
        have h13R : 1 - 3 * R < 0 := by
          by_contra hge
          have : 0 ≤ y * (1 - 3 * R) := mul_nonneg hy.le (by linarith)
          linarith
        linarith
    have hR_lt : R < 1 / 3 := by
      have h13P : 0 < 1 - 3 * P := by linarith
      have hprod : 0 < y * (1 - 3 * R) := hbalance ▸ mul_pos hx h13P
      have h13R : 0 < 1 - 3 * R := (mul_pos_iff_of_pos_left hy).mp hprod
      linarith
    refine ⟨?_, hP_lt, hR_lt⟩
    rw [hbtw]
    have h1P : 3 < 1 / P := by rw [lt_div_iff₀ hP0]; linarith
    have h1R : 3 < 1 / R := by rw [lt_div_iff₀ hR0]; linarith
    have h1Q : 1 / Q < 3 := by rw [div_lt_iff₀ hQ0]; linarith
    have hyP : y * 3 < y / P := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1P hy
    have hxR : x * 3 < x / R := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1R hx
    have hxyQ : (x + y) / Q < (x + y) * 3 := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1Q hxy
    have hbrack : 0 < y / P - (x + y) / Q + x / R := by linarith
    exact mul_pos (mul_pos (mul_pos hx hy) hxy) hbrack
  · intro hQlt
    have hP_gt : P > 1 / 3 := by
      rcases lt_or_gt_of_ne hP3 with hlt | hgt
      · have h13P : 0 < 1 - 3 * P := by linarith
        have hprod : 0 < y * (1 - 3 * R) := hbalance ▸ mul_pos hx h13P
        have h13R : 0 < 1 - 3 * R := (mul_pos_iff_of_pos_left hy).mp hprod
        linarith
      · exact hgt
    have hR_gt : R > 1 / 3 := by
      have h13P : 1 - 3 * P < 0 := by linarith
      have hprod : y * (1 - 3 * R) < 0 := hbalance ▸ mul_neg_of_pos_of_neg hx h13P
      have h13R : 1 - 3 * R < 0 := by
        by_contra hge
        have : 0 ≤ y * (1 - 3 * R) := mul_nonneg hy.le (by linarith)
        linarith
      linarith
    refine ⟨?_, hP_gt, hR_gt⟩
    rw [hbtw]
    have h1P : 1 / P < 3 := by rw [div_lt_iff₀ hP0]; linarith
    have h1R : 1 / R < 3 := by rw [div_lt_iff₀ hR0]; linarith
    have h1Q : 3 < 1 / Q := by rw [lt_div_iff₀ hQ0]; linarith
    have hyP : y / P < y * 3 := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1P hy
    have hxR : x / R < x * 3 := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1R hx
    have hxyQ : (x + y) * 3 < (x + y) / Q := by
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h1Q hxy
    have hbrack : y / P - (x + y) / Q + x / R < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hx hy) hxy) hbrack

/-- **Corollary 4.5 combinatorial identity (`Equation (4.11)`)**: Under `(4.5)` for `n ≥ 2`,
the disjoint union of light singletons `{i : p_i < 1/3}` and heavy unordered pairs
`{{i, j} : p_i > 1/3, p_j > 1/3, i ≠ j}` has exact cardinality `(n - k) + k.choose 2`,
where `k = #{i : p_i > 1/3} ∈ {0, 1, 2}`. -/
theorem fourth_order_maxima_count {n : ℕ} (hn : 2 ≤ n) (w : SimplexWeights n)
    (hgen : NoOneThirdSubset w) :
    let heavy := (Finset.univ : Finset (Fin n)).filter (fun i => 1 / 3 < w.p i)
    let light := (Finset.univ : Finset (Fin n)).filter (fun i => w.p i < 1 / 3)
    let k := heavy.card
    k ≤ 2 ∧
    light.card + (heavy.powersetCard 2).card = (n - k) + Nat.choose k 2 := by
  intro heavy light k
  have hk_le_two : k ≤ 2 := by
    by_contra hgt
    have hk3 : 3 ≤ heavy.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk3
    have hTsum_gt : 1 < ∑ i ∈ T, w.p i := by
      have hbound : ∑ _i ∈ T, (1 / 3 : ℝ) < ∑ i ∈ T, w.p i := by
        apply Finset.sum_lt_sum_of_nonempty
        · rw [Finset.nonempty_iff_ne_empty]; intro he; simp [he] at hTcard
        · intro i hi; exact (Finset.mem_filter.mp (hTsub hi)).2
      simp [hTcard] at hbound
      linarith
    have hTsum_le : ∑ i ∈ T, w.p i ≤ 1 := by
      rw [← w.hsum]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => (w.hp i).le)
    linarith
  have hno_third : ∀ i : Fin n, w.p i ≠ 1 / 3 := by
    intro i
    have hprop : IsProperNonempty ({i} : Finset (Fin n)) := by
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      intro huniv
      have hcard := congr_arg Finset.card huniv
      simp at hcard
      omega
    simpa [subsetMass] using hgen {i} hprop
  have hpart : light ∪ heavy = Finset.univ := by
    ext i
    simp only [light, heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (hno_third i)
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have l1 := (Finset.mem_filter.mp h1).2
    have l2 := (Finset.mem_filter.mp h2).2
    linarith
  have hcard_sum : light.card + k = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  refine ⟨hk_le_two, ?_⟩
  rw [Finset.card_powersetCard]
  dsimp only [k] at hcard_sum ⊢
  omega

/-- **Example 4.6 (`Bifurcation to a nonvertex local maximum`)**:
For `p = (2/5, 2/5, 1/5)`, heavy vertices give `μ_4 = 7/6`, the light vertex gives `μ_4 = 13/4`,
and `t = (√5/2, -√5/2, 0) ∈ ℳ_p` is quartic stationary with `μ_4 = 5/4 > 7/6`. -/
theorem example_4_6_bifurcation :
    let w : SimplexWeights 3 := {
      p := ![2 / 5, 2 / 5, 1 / 5]
      hp := fun i => by fin_cases i <;> norm_num
      hsum := by simp [Fin.sum_univ_three]; norm_num
    }
    let tNonvertex : Fin 3 → ℝ := ![Real.sqrt 5 / 2, -Real.sqrt 5 / 2, 0]
    weightedMu w 4 (twoLevelVec w {0}) = 7 / 6 ∧
    weightedMu w 4 (twoLevelVec w {2}) = 13 / 4 ∧
    IsQuarticStationary w tNonvertex ∧
    weightedMu w 4 tNonvertex = 5 / 4 ∧
    (7 / 6 : ℝ) < 5 / 4 := by
  intro w tNonvertex
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_4 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [hs5]
  have h0_prop : IsProperNonempty ({0} : Finset (Fin 3)) := by
    refine ⟨Finset.singleton_nonempty 0, ?_⟩
    intro h; have hc := congr_arg Finset.card h; simp at hc
  have h2_prop : IsProperNonempty ({2} : Finset (Fin 3)) := by
    refine ⟨Finset.singleton_nonempty 2, ?_⟩
    intro h; have hc := congr_arg Finset.card h; simp at hc
  have hmu0 : weightedMu w 4 (twoLevelVec w {0}) = 7 / 6 := by
    rw [(quartic_twoLevel_hessian_coeffs w h0_prop).1]
    simp [subsetMass, w]
    norm_num
  have hmu2 : weightedMu w 4 (twoLevelVec w {2}) = 13 / 4 := by
    rw [(quartic_twoLevel_hessian_coeffs w h2_prop).1]
    simp [subsetMass, w]
    norm_num
  have htS : tNonvertex ∈ WeightedSphere w := by
    constructor
    · simp [weightedInner, tNonvertex, w, Fin.sum_univ_three]; ring
    · simp [weightedNormSq, weightedInner, tNonvertex, w, Fin.sum_univ_three]
      ring_nf
      nlinarith [hs5]
  have htStat : IsQuarticStationary w tNonvertex := by
    refine ⟨htS, 5 / 4, 0, fun i => ?_⟩
    fin_cases i
    · simp [tNonvertex]; ring_nf; nlinarith [hs5]
    · simp [tNonvertex]; ring_nf; nlinarith [hs5]
    · simp [tNonvertex]
  have hmuNV : weightedMu w 4 tNonvertex = 5 / 4 := by
    simp [weightedMu, tNonvertex, w, Fin.sum_univ_three]
    ring_nf
    nlinarith [hs5_4]
  exact ⟨hmu0, hmu2, htStat, hmuNV, by norm_num⟩

/-! ### Subsection 4.5: Proposition 4.7 (Sixth-order concentration-driven vertex transition) -/

/-- Sixth-order reduced objective `J_6(t) = 120 μ_6(t) + 90 A μ_4(t) + 40 A μ_3(t)^2` (`(4.12)`). -/
def sixthReducedObj {n : ℕ} (w : SimplexWeights n) (A : ℝ) (t : Fin n → ℝ) : ℝ :=
  120 * weightedMu w 6 t + 90 * A * weightedMu w 4 t + 40 * A * (weightedMu w 3 t) ^ 2

/-- Analytic singleton sixth-order curvature `D_6(P, A)` (`Equation (4.13)`). -/
def sixthSingletonCurvature (P A : ℝ) : ℝ :=
  720 * (10 * P ^ 3 - 10 * P ^ 2 + 5 * P - 1) / (P ^ 2 * (1 - P) ^ 2) +
  120 * A * (13 * P - 5) / (P * (1 - P))

/-- Constrained second variation of `J_6` at `t` along `h ∈ T_t ℳ_p`:
`D^2 J_6(t)[h, h] - ⟨t, ∇_p J_6(t)⟩_p ‖h‖_p^2`. -/
def sixthConstrainedHessian {n : ℕ} (w : SimplexWeights n) (A : ℝ) (t h : Fin n → ℝ) : ℝ :=
  let d2_mu6 := 30 * ∑ j, w.p j * (t j) ^ 4 * (h j) ^ 2
  let d2_mu4 := 12 * ∑ j, w.p j * (t j) ^ 2 * (h j) ^ 2
  let dh_mu3 := 3 * ∑ j, w.p j * (t j) ^ 2 * h j
  let d2_mu3 := 6 * ∑ j, w.p j * t j * (h j) ^ 2
  let mult := 720 * weightedMu w 6 t + 360 * A * weightedMu w 4 t +
              240 * A * (weightedMu w 3 t) ^ 2
  120 * d2_mu6 + 90 * A * d2_mu4 +
    40 * A * (2 * dh_mu3 ^ 2 + 2 * weightedMu w 3 t * d2_mu3) -
    mult * weightedNormSq w h

/-- **Proposition 4.7, Equation (4.13)**: At a singleton direction `t^{{i}}` of weight `P = p_i`,
for every tangent vector `h ∈ T_{t^{{i}}} ℳ_p`, `Hess_{ℳ_p} J_6(t^{{i}})[h, h]` equals
`sixthSingletonCurvature P A * ‖h‖_p^2`. -/
theorem prop_4_7_sixth_singleton_hessian {n : ℕ} (hn : 2 ≤ n) (w : SimplexWeights n)
    (A : ℝ) (i : Fin n) {h : Fin n → ℝ}
    (hh : h ∈ TangentSpaceMp w (twoLevelVec w {i})) :
    sixthConstrainedHessian w A (twoLevelVec w {i}) h =
      sixthSingletonCurvature (w.p i) A * weightedNormSq w h := by
  have hprop : IsProperNonempty ({i} : Finset (Fin n)) := by
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    intro huniv
    have hc := congr_arg Finset.card huniv
    simp at hc; omega
  set P := w.p i
  have hPS : subsetMass w {i} = P := by simp [subsetMass, P]
  obtain ⟨hP0, hP1⟩ := subsetMass_bounds w hprop
  rw [hPS] at hP0 hP1
  have h1mP : 0 < 1 - P := by linarith
  have hCompl : subsetMass w ({i} : Finset (Fin n))ᶜ = 1 - P := by
    linarith [subsetMass_Compl w {i}]
  obtain ⟨hi_sum, hcompl_sum⟩ := (tangent_twoLevel_iff w hprop h).mp hh
  simp only [Finset.sum_singleton] at hi_sum
  have hhi0 : h i = 0 := (mul_eq_zero.mp hi_sum).resolve_left (w.hp i).ne'
  set τm := tauMinus w {i}
  set τp := tauPlus w {i}
  have hτp_sq : τp ^ 2 = (1 - P) / P := by
    dsimp [τp, tauPlus]; rw [hPS, Real.sq_sqrt (div_pos h1mP hP0).le]
  have hτm_sq : τm ^ 2 = P / (1 - P) := by
    dsimp [τm, tauMinus]; rw [hPS, neg_sq, Real.sq_sqrt (div_pos hP0 h1mP).le]
  have hnorm_compl : (∑ j ∈ ({i} : Finset (Fin n))ᶜ, w.p j * (h j) ^ 2) = weightedNormSq w h := by
    unfold weightedNormSq weightedInner
    rw [← Finset.sum_add_sum_compl {i}]
    simp [hhi0]; ring_nf
  have hdh_mu3 : (∑ j : Fin n, w.p j * (twoLevelVec w {i} j) ^ 2 * h j) = 0 := by
    rw [← Finset.sum_add_sum_compl {i}]
    simp only [Finset.sum_singleton, hhi0, mul_zero, zero_add]
    calc
      ∑ j ∈ ({i} : Finset (Fin n))ᶜ, w.p j * (twoLevelVec w {i} j) ^ 2 * h j
          = τm ^ 2 * ∑ j ∈ ({i} : Finset (Fin n))ᶜ, w.p j * h j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hj)
            simp [twoLevelVec, hji, τm]; ring
      _ = 0 := by rw [hcompl_sum, mul_zero]
  have hd2_pow : ∀ r : ℕ,
      (∑ j : Fin n, w.p j * (twoLevelVec w {i} j) ^ r * (h j) ^ 2) =
      τm ^ r * weightedNormSq w h := by
    intro r
    rw [← Finset.sum_add_sum_compl {i}]
    simp only [Finset.sum_singleton, hhi0, sq, mul_zero, zero_add]
    simp only [← sq]
    rw [← hnorm_compl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hj)
    simp [twoLevelVec, hji, τm]; ring
  have hmu_pow : ∀ r : ℕ,
      weightedMu w r (twoLevelVec w {i}) = P * τp ^ r + (1 - P) * τm ^ r := by
    intro r
    unfold weightedMu
    rw [← Finset.sum_add_sum_compl {i}]
    simp only [Finset.sum_singleton, twoLevelVec, Finset.mem_singleton, ↓reduceIte]
    congr 1
    calc
      (∑ j ∈ ({i} : Finset (Fin n))ᶜ,
          w.p j * (if j = i then tauPlus w {i} else tauMinus w {i}) ^ r)
          = ∑ j ∈ ({i} : Finset (Fin n))ᶜ, w.p j * τm ^ r := by
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hj)
            simp [hji, τm]
      _ = (1 - P) * τm ^ r := by rw [← Finset.sum_mul, ← subsetMass, hCompl]
  unfold sixthConstrainedHessian
  dsimp only
  rw [hdh_mu3, hd2_pow 4, hd2_pow 2, hmu_pow 6, hmu_pow 4, hmu_pow 3]
  have hd3 : (∑ j : Fin n, w.p j * twoLevelVec w {i} j * (h j) ^ 2) =
      τm * weightedNormSq w h := by
    simpa [pow_one] using hd2_pow 1
  rw [hd3]
  have hτ_prod : τp * τm = -1 := by
    dsimp [τp, τm, tauPlus, tauMinus]
    rw [hPS, mul_neg, ← Real.sqrt_mul (div_pos h1mP hP0).le]
    have : (1 - P) / P * (P / (1 - P)) = 1 := by field_simp [hP0.ne', h1mP.ne']
    rw [this, Real.sqrt_one]
  have hτp4 : τp ^ 4 = ((1 - P) / P) ^ 2 := by
    calc τp ^ 4 = (τp ^ 2) ^ 2 := by ring
      _ = _ := by rw [hτp_sq]
  have hτp6 : τp ^ 6 = ((1 - P) / P) ^ 3 := by
    calc τp ^ 6 = (τp ^ 2) ^ 3 := by ring
      _ = _ := by rw [hτp_sq]
  have hτm4 : τm ^ 4 = (P / (1 - P)) ^ 2 := by
    calc τm ^ 4 = (τm ^ 2) ^ 2 := by ring
      _ = _ := by rw [hτm_sq]
  have hτm6 : τm ^ 6 = (P / (1 - P)) ^ 3 := by
    calc τm ^ 6 = (τm ^ 2) ^ 3 := by ring
      _ = _ := by rw [hτm_sq]
  have hmu3_τm : (P * τp ^ 3 + (1 - P) * τm ^ 3) * τm =
      P * ((1 - P) / P) * (-1) + (1 - P) * (P / (1 - P)) ^ 2 := by
    calc
      (P * τp ^ 3 + (1 - P) * τm ^ 3) * τm
          = P * τp ^ 2 * (τp * τm) + (1 - P) * τm ^ 4 := by ring
      _ = _ := by rw [hτp_sq, hτ_prod, hτm4]
  have hmu3_sq : (P * τp ^ 3 + (1 - P) * τm ^ 3) ^ 2 =
      (1 - 2 * P) ^ 2 / (P * (1 - P)) := by
    calc
      (P * τp ^ 3 + (1 - P) * τm ^ 3) ^ 2
          = P ^ 2 * τp ^ 6 + 2 * P * (1 - P) * (τp * τm) ^ 3 + (1 - P) ^ 2 * τm ^ 6 := by ring
      _ = P ^ 2 * ((1 - P) / P) ^ 3 + 2 * P * (1 - P) * (-1) ^ 3 +
          (1 - P) ^ 2 * (P / (1 - P)) ^ 3 := by rw [hτp6, hτ_prod, hτm6]
      _ = (1 - 2 * P) ^ 2 / (P * (1 - P)) := by field_simp [hP0.ne', h1mP.ne']; ring
  unfold sixthSingletonCurvature
  have hrat :
      120 * (30 * τm ^ 4) + 90 * A * (12 * τm ^ 2) +
      480 * A * ((P * τp ^ 3 + (1 - P) * τm ^ 3) * τm) -
      (720 * (P * τp ^ 6 + (1 - P) * τm ^ 6) +
       360 * A * (P * τp ^ 4 + (1 - P) * τm ^ 4) +
       240 * A * (P * τp ^ 3 + (1 - P) * τm ^ 3) ^ 2) =
      720 * (10 * P ^ 3 - 10 * P ^ 2 + 5 * P - 1) / (P ^ 2 * (1 - P) ^ 2) +
      120 * A * (13 * P - 5) / (P * (1 - P)) := by
    rw [hmu3_τm, hmu3_sq, hτp6, hτm6, hτp4, hτm4, hτm_sq]
    field_simp [hP0.ne', h1mP.ne']
    ring
  calc
    120 * (30 * (τm ^ 4 * weightedNormSq w h)) +
        90 * A * (12 * (τm ^ 2 * weightedNormSq w h)) +
        40 * A * (2 * (3 * 0) ^ 2 +
          2 * (P * τp ^ 3 + (1 - P) * τm ^ 3) * (6 * (τm * weightedNormSq w h))) -
        (720 * (P * τp ^ 6 + (1 - P) * τm ^ 6) +
         360 * A * (P * τp ^ 4 + (1 - P) * τm ^ 4) +
         240 * A * (P * τp ^ 3 + (1 - P) * τm ^ 3) ^ 2) * weightedNormSq w h
        = (120 * (30 * τm ^ 4) + 90 * A * (12 * τm ^ 2) +
           480 * A * ((P * τp ^ 3 + (1 - P) * τm ^ 3) * τm) -
           (720 * (P * τp ^ 6 + (1 - P) * τm ^ 6) +
            360 * A * (P * τp ^ 4 + (1 - P) * τm ^ 4) +
            240 * A * (P * τp ^ 3 + (1 - P) * τm ^ 3) ^ 2)) * weightedNormSq w h := by ring
    _ = _ := by rw [hrat]

/-- **Proposition 4.7 sign transition**: At `P = 19 / 50`, `D_6(19/50, A)` vanishes at
`A_* = 1180 / 589`, is strictly positive for `0 < A < 1180 / 589` (strict local minimum),
and is strictly negative for `A > 1180 / 589` (strict local maximum). -/
theorem prop_4_7_sign_transition (A : ℝ) :
    sixthSingletonCurvature (19 / 50) A =
      21240000 / 346921 - (18000 / 589) * A ∧
    sixthSingletonCurvature (19 / 50) (1180 / 589) = 0 ∧
    (A < 1180 / 589 → 0 < sixthSingletonCurvature (19 / 50) A) ∧
    (1180 / 589 < A → sixthSingletonCurvature (19 / 50) A < 0) := by
  have hlin : ∀ B : ℝ, sixthSingletonCurvature (19 / 50) B =
      21240000 / 346921 - (18000 / 589) * B := by
    intro B
    unfold sixthSingletonCurvature
    norm_num
    ring
  refine ⟨hlin A, ?_, ?_, ?_⟩
  · rw [hlin]; norm_num
  · intro hlt; rw [hlin]; linarith
  · intro hgt; rw [hlin]; linarith

end

end DirichletMomentTensors
