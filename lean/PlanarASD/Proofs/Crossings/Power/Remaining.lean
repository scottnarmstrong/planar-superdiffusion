module

public import PlanarASD.Statements.Crossings.Compare
public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Crossings.Ratio
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.AssemblyMult

/-! # The remaining annuli

Proof of `RemainingAnnuli.Stmt`, proof of Proposition 6.1 (step `u.heights`). -/

public section

open MeasureTheory Set

namespace PlanarASD

namespace Power

variable {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}

/-- Under the hypothesis of the induction a crossing at a height in `[-h,0]` satisfies the
hypothesis of the comparison, with the constant `2A + 1`, proof of Proposition 6.1. -/
theorem layered_of_induction (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hψ : IsStream φ μ γ P ψ) {A : ℝ} (hA : 1 ≤ A)
    (hR : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      crossProb P ψ (m - j) 0 ≤ Real.exp (A * (1 + j)) * crossProb P ψ m 0)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ}
    (hind : ∀ l : ℕ, 1 ≤ l → l < k → ∀ h' ∈ Icc 0 h,
      crossProb P ψ l (-h') ≤ 2 * crossProb P ψ l 0)
    {r : ℝ} (hr : IsTriadic r) {h₁ : ℝ} (hh₁ : h₁ ∈ Icc 0 h) {p q : ℕ} (hpq : p + q = 1) :
    IsLayered P ψ 0 (annulusLayers 0 r k p q) (2 * A + 1)
      (crossingAt 0 r (3 ^ k * r) (r ^ γ * -h₁)) := by
  refine CrossLayered.proof φ μ hφ hμ γ hγ Ω P ψ hψ 0 r k p q (-h₁) (2 * A + 1) hr hk (by lia)
    fun i hi => ?_
  rw [hpq, one_mul] at hi ⊢
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  set u := (3 : ℝ) ^ (-(γ * (p * ((i : ℝ) + 1)))) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have := hγ.1
    have : 0 ≤ γ * (p * ((i : ℝ) + 1)) := by positivity
    linarith)
  have huh : u * h₁ ∈ Icc 0 h := ⟨mul_nonneg hu0.le hh₁.1,
    (mul_le_of_le_one_left hh₁.1 hu1).trans hh₁.2⟩
  have h1 : crossProb P ψ (k - (i + 1)) (u * -h₁) ≤ 2 * crossProb P ψ (k - (i + 1)) 0 := by
    rw [mul_neg]
    rcases Nat.eq_zero_or_pos (k - (i + 1)) with h2 | h2
    · rw [h2, crossProb_zero, crossProb_zero]
      norm_num
    · exact hind _ h2 (by lia) _ huh
  have h2 := hR k hk (i + 1) (by lia)
  have h3 : crossProb P ψ k 0 ≤ crossProb P ψ k (-h₁) :=
    crossProb_anti CrossingEvents.proof P ψ le_rfl (by linarith [hh₁.1])
  have h4 : 2 * Real.exp (A * (1 + ((i + 1 : ℕ) : ℝ))) ≤ Real.exp ((2 * A + 1) * (1 + i)) := by
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ ≤ Real.exp 1 * Real.exp (A * (1 + ((i + 1 : ℕ) : ℝ))) := by gcongr
      _ = Real.exp (1 + A * (1 + ((i + 1 : ℕ) : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; nlinarith)
  calc _ ≤ 2 * crossProb P ψ (k - (i + 1)) 0 := h1
    _ ≤ 2 * (Real.exp (A * (1 + ((i + 1 : ℕ) : ℝ))) * crossProb P ψ k 0) := by linarith
    _ = 2 * Real.exp (A * (1 + ((i + 1 : ℕ) : ℝ))) * crossProb P ψ k 0 := by ring
    _ ≤ _ := mul_le_mul h4 h3 (crossProb_nonneg _ _ _ _) (Real.exp_pos _).le

end Power

open Power

/-- **"The remaining annuli"**, proof of Proposition 6.1. -/
theorem RemainingAnnuli.proof_of (hR : CrossRatio.Stmt) (hM : QuasiMult.Stmt)
    (hC : ConcentricComparison.Stmt) : RemainingAnnuli.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  obtain ⟨B, hB, hM⟩ := hM φ μ hφ hμ a b ha hb
  obtain ⟨ξ, c, C, hξ, hc, hC0, hC⟩ := hC φ μ hφ hμ a b ha hb
  obtain ⟨g, hg, hgc⟩ := exists_separation hξ hc (2 * A + 1) 3
  set D := Real.exp (A * (1 + (2 * g + 1))) with hD
  have hD0 : 0 < D := Real.exp_pos _
  refine ⟨g, D * (2 + 4 * C * B), by lia, by positivity, fun γ hγ Ω _ P _ ψ hψ n hn h hh hind j
    hj => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  have hR := hR γ hγ Ω P ψ hψ
  have hp := fun n => crossProb_nonneg P ψ n 0
  -- the ratio for at most `2 g + 1` layers
  have hrat : ∀ l ≤ n, n ≤ l + (2 * g + 1) → crossProb P ψ l 0 ≤ D * crossProb P ψ n 0 := by
    intro l hl hnl
    have h1 := hR n hn (n - l) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hl] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hp n))
    have : ((n - l : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by lia : n - l ≤ 2 * g + 1)
    gcongr
  have hbig : ∀ x : ℝ, x ≤ 2 * (D * crossProb P ψ n 0) →
      x ≤ D * (2 + 4 * C * B) * crossProb P ψ n 0 := fun x hx => by
    have h1 : 0 ≤ D * (4 * C * B) * crossProb P ψ n 0 := mul_nonneg (by positivity) (hp n)
    linarith
  -- the probabilities of the two events
  have ht0 : IsTriadic (1 : ℝ) := ⟨0, by simp⟩
  have ht : ∀ k : ℕ, IsTriadic ((3 : ℝ) ^ k) := fun k => ⟨k, by simp⟩
  set r : ℝ := 3 ^ (j + 1 + g) with hr
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr0 : 0 < r := by linarith
  have hrγ : 1 ≤ r ^ γ := Real.one_le_rpow hr1 hγ'.1.le
  set h₁ := h / r ^ γ with hh₁
  have hh₁' : h₁ ∈ Icc 0 h := ⟨div_nonneg hh.1 (by positivity), div_le_self hh.1 hrγ⟩
  have hheight : r ^ γ * -h₁ = -h := by
    rw [hh₁]
    field_simp
  have hE₁ : g < j → P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ (j - g)) (-h)} ≤
      2 * crossProb P ψ (j - g) 0 := fun hgj => by
    have h1 := hind (j - g) (by lia) (by lia) h ⟨hh.1, le_rfl⟩
    rwa [crossProb, ite_eq_right (by lia)] at h1
  have hE₂ : j + 1 + g < n → P.real {ω | ψ ω ∈ crossingAt 0 r (3 ^ n) (-h)} ≤
      2 * crossProb P ψ (n - (j + 1 + g)) 0 := fun hjn => by
    have h1 := CrossScaling.proof φ μ hφ hμ γ hγ' Ω P ψ hψ 0 r (n - (j + 1 + g)) (-h₁) (ht _)
      (by lia)
    rw [hheight, hr, ← pow_add, Nat.sub_add_cancel hjn.le, ← hr] at h1
    rw [h1]
    exact hind _ (by lia) (by lia) h₁ hh₁'
  rcases lt_or_ge g j with hgj | hgj <;> rcases lt_or_ge (j + 1 + g) n with hjn | hjn
  · -- both annuli are left
    have h1 := layered_of_induction hφ hμ hγ' hψ hA hR (k := j - g) (by lia)
      (fun l hl hlk => hind l hl (by lia)) ht0 (h₁ := h) ⟨hh.1, le_rfl⟩ (p := 0) (q := 1) rfl
    have h2 := layered_of_induction hφ hμ hγ' hψ hA hR (k := n - (j + 1 + g)) (by lia)
      (fun l hl hlk => hind l hl (by lia)) (ht (j + 1 + g)) hh₁' (p := 1) (q := 0) rfl
    rw [Real.one_rpow, one_mul, mul_one] at h1
    rw [← hr, hheight, hr, ← pow_add, Nat.sub_add_cancel hjn.le, ← hr] at h2
    have h3 := (hC γ hγ Ω P ψ hψ (2 * A + 1) g (by linarith) hg hgc 0 _ _ ∅
      (fun i i' x hx y hy => ?_) (by simp) (by simp) _ _ univ h1 h2 .univ fun f g _ => rfl).2
    · rw [show P.real {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1 by simp, Real.sqrt_one,
        mul_one] at h3
      have h4 := (hM γ hγ Ω P ψ hψ (j - g) (n - (j + 1 + g)) (by lia) (by lia)).1
      rw [mul_assoc, inv_mul_le_iff₀ hB] at h4
      have h5 := hrat (j - g + (n - (j + 1 + g))) (by lia) (by lia)
      have hsub : {ω | ψ ω ∈ remainingCross g n j h} ⊆
          {ω | ψ ω ∈ crossingAt 0 1 (3 ^ (j - g)) (-h) ∩ crossingAt 0 r (3 ^ n) (-h) ∩ univ} :=
        fun ω hω => ⟨⟨hω.1 hgj, hω.2 hjn⟩, mem_univ _⟩
      have h6 := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans h3
      have h7 := mul_le_mul (hE₁ hgj) (hE₂ hjn) measureReal_nonneg
        (mul_nonneg zero_le_two (hp _))
      calc _ ≤ _ := h6
        _ ≤ C * (2 * crossProb P ψ (j - g) 0 * (2 * crossProb P ψ (n - (j + 1 + g)) 0)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h7 hC0.le
        _ = 4 * C * (crossProb P ψ (j - g) 0 * crossProb P ψ (n - (j + 1 + g)) 0) := by ring
        _ ≤ 4 * C * (B * (D * crossProb P ψ n 0)) :=
            mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hB.le))
              (by positivity)
        _ ≤ _ := by
            have h8 : 0 ≤ 2 * D * crossProb P ψ n 0 := mul_nonneg (by positivity) (hp n)
            linarith
    · -- the separation
      have hx' : 3 ^ i * ‖x - 0‖ ≤ 3 ^ (j - g) := by simpa using hx.2.1
      have hy' : 3 ^ i' * r ≤ ‖y - 0‖ := by simpa using hy.1
      have h9 : (3 : ℝ) ^ g * 3 ^ (j - g) ≤ r := by
        rw [hr, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by lia)
      calc (3 : ℝ) ^ (g + i + i') * ‖x - 0‖ = 3 ^ i' * (3 ^ g * (3 ^ i * ‖x - 0‖)) := by ring
        _ ≤ 3 ^ i' * (3 ^ g * 3 ^ (j - g)) := by gcongr
        _ ≤ 3 ^ i' * r := by gcongr
        _ ≤ _ := hy'
  · refine hbig _ ((measureReal_mono (fun ω hω => hω.1 hgj) (measure_ne_top _ _)).trans
      ((hE₁ hgj).trans ?_))
    exact mul_le_mul_of_nonneg_left (hrat _ (by lia) (by lia)) zero_le_two
  · refine hbig _ ((measureReal_mono (fun ω hω => hω.2 hjn) (measure_ne_top _ _)).trans
      ((hE₂ hjn).trans ?_))
    exact mul_le_mul_of_nonneg_left (hrat _ (by lia) (by lia)) zero_le_two
  · refine hbig _ (measureReal_le_one.trans ?_)
    have h1 := hrat 0 (Nat.zero_le _) (by lia)
    rw [crossProb_zero] at h1
    linarith

end PlanarASD
