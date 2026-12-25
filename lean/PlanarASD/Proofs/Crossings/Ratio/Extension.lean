module

public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Compare.Access
import PlanarASD.Proofs.Crossings.Compare.EndField
import PlanarASD.Proofs.Crossings.Events
import PlanarASD.Proofs.Crossings.AssemblyRatio
import PlanarASD.Proofs.Crossings.Ratio.CurveShift
import PlanarASD.Proofs.Crossings.Ratio.EndEvent
import PlanarASD.Proofs.Crossings.Ratio.Norms
import PlanarASD.Proofs.Crossings.Ratio.ShiftTools

/-! # The extension of a crossing

Proof of `CrossExtension.Stmt`, (6.16), proof of Proposition 6.8. The list (6.17) is taken over
`1 ≤ j ≤ k`, and `X_1 ≤ M` is asked in addition; the paper starts the list at `j = 2`. The event
`B` asks `X_j ≤ a_j`; the paper asks `⌈X_j⌉ = a_j`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

open Ratio

/-- The event that the norms of the annuli in `J` are large. -/
private def badNorms (γ V : ℝ) (J : Finset ℤ) : Set C(Plane, ℝ) :=
  {f | ENNReal.ofReal V < ∑ j ∈ J, (1 + annulusNorm γ j f) ^ 2}

private theorem measurableSet_badNorms {γ : ℝ} (hγ : 0 < γ) (V : ℝ) (J : Finset ℤ) :
    MeasurableSet (badNorms γ V J) :=
  measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun j _ =>
    ((AnnulusNormFacts.proof γ j hγ).1.const_add 1).pow_const 2)

private theorem dependsOnInc_badNorms {γ : ℝ} (hγ : 0 < γ) (V : ℝ) {J : Finset ℤ}
    (hJ : ∀ j ∈ J, 1 ≤ j) : DependsOnInc 0 {x | 1 / 3 ≤ ‖x‖} (· ∈ badNorms γ V J) := by
  intro f g hfg
  have h : ∑ j ∈ J, (1 + annulusNorm γ j f) ^ 2 = ∑ j ∈ J, (1 + annulusNorm γ j g) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(AnnulusNormFacts.proof γ j hγ).2.1 f g fun x hx => hfg x ?_]
    have h1 : (1 : ℝ) ≤ 3 ^ (j - 1) := one_le_zpow₀ (by norm_num) (by linarith [hJ j hj])
    have h2 := hx.1
    rw [sub_zero] at h2
    change 1 / 3 ≤ ‖x‖
    linarith
  change (ENNReal.ofReal V < ∑ j ∈ J, (1 + annulusNorm γ j f) ^ 2) =
    (ENNReal.ofReal V < ∑ j ∈ J, (1 + annulusNorm γ j g) ^ 2)
  rw [h]

/-- The complement of three bad events, proof of Proposition 6.8. -/
private theorem half_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E B₁ B₂ B₃ : Set Ω} {p : ℝ} (hE : P.real E = p) (h₁ : P.real (B₁ ∩ E) ≤ p / 6)
    (h₂ : P.real (B₂ ∩ E) ≤ p / 6) (h₃ : P.real (B₃ ∩ E) ≤ p / 6) :
    p / 2 ≤ P.real (E ∩ (B₁ᶜ ∩ B₂ᶜ ∩ B₃ᶜ)) := by
  have h : E ⊆ E ∩ (B₁ᶜ ∩ B₂ᶜ ∩ B₃ᶜ) ∪ (B₁ ∩ E ∪ (B₂ ∩ E ∪ B₃ ∩ E)) := fun x hx => by
    by_cases h1 : x ∈ B₁
    · exact Or.inr (Or.inl ⟨h1, hx⟩)
    by_cases h2 : x ∈ B₂
    · exact Or.inr (Or.inr (Or.inl ⟨h2, hx⟩))
    by_cases h3 : x ∈ B₃
    · exact Or.inr (Or.inr (Or.inr ⟨h3, hx⟩))
    exact Or.inl ⟨hx, ⟨h1, h2⟩, h3⟩
  have h4 := measureReal_mono (μ := P) h (measure_ne_top P _)
  have h5 := measureReal_union_le (μ := P) (E ∩ (B₁ᶜ ∩ B₂ᶜ ∩ B₃ᶜ)) (B₁ ∩ E ∪ (B₂ ∩ E ∪ B₃ ∩ E))
  have h6 := measureReal_union_le (μ := P) (B₁ ∩ E) (B₂ ∩ E ∪ B₃ ∩ E)
  have h7 := measureReal_union_le (μ := P) (B₂ ∩ E) (B₃ ∩ E)
  linarith

/-- The choice of `ρ`, proof of Proposition 6.8. -/
private theorem exists_rho {a κ M : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hM : 0 < M) :
    ∃ ρ ∈ Ioc (0 : ℝ) (1 / 4), 3 * M * ρ ^ (a / 2) ≤ κ := by
  have h0 : 0 < κ / (3 * M) := by positivity
  have h1 : 0 < (κ / (3 * M)) ^ (2 / a) := Real.rpow_pos_of_pos h0 _
  have h2 : 0 < min (1 / 4) ((κ / (3 * M)) ^ (2 / a)) := lt_min (by norm_num) h1
  refine ⟨_, ⟨h2, min_le_left _ _⟩, ?_⟩
  have h3 := Real.rpow_le_rpow h2.le (min_le_right (1 / 4) ((κ / (3 * M)) ^ (2 / a)))
    (by positivity : 0 ≤ a / 2)
  rw [← Real.rpow_mul h0.le, show 2 / a * (a / 2) = 1 by field_simp, Real.rpow_one] at h3
  calc _ ≤ 3 * M * (κ / (3 * M)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = κ := by field_simp

/-- `X_1 ≤ M` outside the bad event of the first annulus. -/
private theorem norm_le_of_not_bad {γ V M : ℝ} (hM : 0 ≤ M) (hV : V ≤ (1 + M) ^ 2)
    {f : C(Plane, ℝ)} (h : f ∉ badNorms γ V {1}) : annulusNorm γ 1 f ≤ ENNReal.ofReal M := by
  by_contra! h1
  refine h ?_
  change _ < ∑ j ∈ {1}, (1 + annulusNorm γ j f) ^ 2
  rw [Finset.sum_singleton]
  refine (ENNReal.ofReal_le_ofReal hV).trans_lt ?_
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
  exact ENNReal.pow_lt_pow_left two_ne_zero (ENNReal.add_lt_add_left ENNReal.one_ne_top h1)

/-- The event `B` of the proof of Proposition 6.8. -/
private def goodEvent (γ κ r M : ℝ) {k : ℕ} (q : (ℤˣ → Plane) × (Fin k → ℕ)) :
    Set C(Plane, ℝ) :=
  endEvent κ r q.1 ∩ ({f | annulusNorm γ 1 f ≤ ENNReal.ofReal M} ∩
    {f | ∀ i : Fin k, annulusNorm γ ((i : ℤ) + 1) f ≤ q.2 i})

private theorem measurableSet_goodEvent {γ : ℝ} (hγ : 0 < γ) (κ r M : ℝ) {k : ℕ}
    (q : (ℤˣ → Plane) × (Fin k → ℕ)) : MeasurableSet (goodEvent γ κ r M q) := by
  refine (measurableSet_endEvent _ _ _).inter ((measurableSet_le
    (AnnulusNormFacts.proof γ _ hγ).1 measurable_const).inter ?_)
  simp only [ofPred_forall]
  exact .iInter fun i => measurableSet_le (AnnulusNormFacts.proof γ _ hγ).1 measurable_const

/-- The final computation, proof of Proposition 6.8. -/
private theorem final_bound {p q L S U : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {x : ℝ}
    (h1 : p / 2 / (L * Real.exp U) ≤ x) (hL : 0 < L) (h2 : 0 < p → x ^ 2 ≤ Real.exp S * p * q) :
    Real.exp (-(2 * Real.log 2 + 2 * Real.log L + 2 * U + S)) * p ≤ q := by
  rcases hp.eq_or_lt with rfl | hp
  · rwa [mul_zero]
  have h3 := (pow_le_pow_left₀ (by positivity) h1 2).trans (h2 hp)
  have h4 : Real.exp (-(2 * Real.log 2 + 2 * Real.log L + 2 * U + S)) =
      (2 ^ 2 * L ^ 2 * Real.exp U ^ 2 * Real.exp S)⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_add, two_mul, two_mul, two_mul,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log two_pos, Real.exp_log hL]
    ring
  rw [h4, inv_mul_le_iff₀ (by positivity)]
  rw [div_div, div_pow, div_le_iff₀ (by positivity)] at h3
  refine le_of_mul_le_mul_left (h3.trans_eq' (by ring) |>.trans_eq ?_) hp
  ring

/-- The shift, on the event `B`, proof of Proposition 6.8. -/
private theorem sq_goodEvent_le {a b Cc C' Cs ρ : ℝ} (ha : 0 < a) (hb : b < 1) (hCc : 0 < Cc)
    (hC' : 0 < C') (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 4))
    (hcurve : ∀ γ ∈ Icc a b, ∀ (k : ℕ) (r : ℝ) (w : ℕ → ℝ) (x y : ℤˣ → Plane), 2 ≤ k → 0 < r →
      (∀ j ∈ Icc 1 k, 1 ≤ w j) → (∀ σ, ‖x σ‖ = r ∧ ‖y σ‖ = 3 ^ k * r) →
      ρ * r ≤ ‖x 1 - x (-1)‖ → ρ * (3 ^ k * r) ≤ ‖y 1 - y (-1)‖ →
      ∃ (H : C(Plane, ℝ)) (Γ : ℤˣ → ℝ → Plane), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        (∀ z, ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖ → H z = 0) ∧
        homSobolevSq (1 + γ) H ≤
          ENNReal.ofReal (C' * (w 1 ^ 2 + w k ^ 2) + Cc * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2) ∧
        ∀ σ, ContinuousOn (Γ σ) (Icc r (3 ^ k * r)) ∧ Γ σ r = x σ ∧ Γ σ (3 ^ k * r) = y σ ∧
          ∀ s ∈ Icc r (3 ^ k * r), ‖Γ σ s‖ = s ∧ 0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧
            ∀ j ∈ Icc 1 k, 3 ^ (j - 1) * r ≤ s → s ≤ 3 ^ j * r → ρ * r ≤ ‖Γ σ s - x σ‖ →
              ρ * (3 ^ k * r) ≤ ‖Γ σ s - y σ‖ →
              2 * w j * (3 ^ j * r) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s))
    {γ U κ M r : ℝ} (hγ : γ ∈ Icc a b) (hκ : 0 < κ) (hM0 : 0 < M) (hU0 : 0 ≤ U)
    (hMρ : 3 * M * ρ ^ (a / 2) ≤ κ) (hr0 : 0 < r) (hr1 : r ≤ 1) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)}
    (hshift : ∀ (H : C(Plane, ℝ)) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) H → HasCompactSupport H →
      H 0 = 0 → 0 ≤ M → homSobolevSq (1 + γ) H ≤ ENNReal.ofReal M → ∀ B E T : Set C(Plane, ℝ),
      MeasurableSet B → MeasurableSet E → (∀ f, f + H ∈ E ↔ f ∈ E) → B ⊆ E →
      (∀ f ∈ B, f + H ∈ T) → P.real {ω | ψ ω ∈ B} ^ 2 ≤
        Real.exp (Cs * M) * P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ T})
    {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ} (hw1 : ∀ i, 1 ≤ w i) (hwV : ∑ i, (w i : ℝ) ^ 2 ≤ U)
    {z : ℤˣ → Plane} (hz1 : ∀ σ, ‖z σ‖ = 1)
    (hqP : 0 < P.real {ω | ψ ω ∈ goodEvent γ κ r M (z, w)}) :
    P.real {ω | ψ ω ∈ goodEvent γ κ r M (z, w)} ^ 2 ≤
      Real.exp (Cs * (C' * ((M + 1) ^ 2 + 1) + Cc * U)) *
        P.real {ω | ψ ω ∈ crossingAt 0 r 1 0} * P.real {ω | ψ ω ∈ crossingAt 0 r (3 ^ k) 0} := by
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ < 1 := hγ.2.trans_lt hb
  have hne : ∃ ω, ψ ω ∈ goodEvent γ κ r M (z, w) := by
    by_contra! h
    have h1 : {ω | ψ ω ∈ goodEvent γ κ r M (z, w)} = ∅ := eq_empty_of_forall_notMem h
    rw [h1, measureReal_empty] at hqP
    exact lt_irrefl _ hqP
  obtain ⟨ω₀, hω₀⟩ := hne
  have hzz := le_norm_sub ha hγ.1 hγ1.le hM0.le hρ.1 (by linarith [hρ.2]) hκ hMρ hω₀.2.1 hz1 hω₀.1
  -- the shift
  obtain ⟨H, hHs, hHc, hH1, hHn, hHT⟩ := exists_extension ha hb hCc hρ.1 hρ.2 hcurve hγ hκ hM0.le
    hMρ hk hw1 hwV hz1 hzz
  have hH0 : H 0 = 0 := hH1 0 (by simp)
  have hEv := CrossingEvents.proof 0 r 1 0 hr0 hr1
  exact hshift H (C' * ((M + 1) ^ 2 + 1) + Cc * U) hHs hHc hH0
    (by positivity) hHn (goodEvent γ κ r M (z, w)) (crossingAt 0 r 1 0) (crossingAt 0 r (3 ^ k) 0)
    (measurableSet_goodEvent hγ0 _ _ _ _) hEv.2.1
    (fun f => iff_of_eq (hEv.2.2.1 (f + H) f fun x hx => by
      have h : ‖x‖ ≤ 1 := by simpa only [sub_zero] using hx.2
      rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hH0, hH1 x h, add_zero, add_zero]))
    (fun f hf => mem_crossingAt_iff.2 fun σ => by
      obtain ⟨⟨x, hx, hxz⟩, -⟩ := hf.1 σ
      exact ⟨x, z σ, by rwa [sub_zero], by rw [sub_zero, hz1], hxz⟩)
    fun f hf => hHT r f hr1 hf.1 hf.2.1 hf.2.2

/-- **Step `u.extension`**, (6.16), proof of Proposition 6.8. -/
theorem CrossExtension.proof : CrossExtension.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨c, Cn, hc, hCn, htail⟩ := NormTail.proof φ μ hφ hμ a b ha hb
  obtain ⟨Cc, hCc, hcurve⟩ := CurveShift.proof a b ha hb
  obtain ⟨Cs, hCs, hshift⟩ := shift_real hφ hμ ha hb
  refine ⟨2 * Cn + Cs * (Cc * Cn), by positivity, fun A hA => ?_⟩
  obtain ⟨Ce, hCe, hend⟩ := EndField.proof φ μ hφ hμ a b ha hb A hA
  set η : ℝ := (1 / (6 * Ce)) ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hηs : Ce * √η = 1 / 6 := by
    rw [hη, Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨κ, ⟨hκ, -⟩, Z, Z', hZ, -, hG⟩ := AccessList.proof φ μ hφ hμ a b ha hb η hη0
  set v := |Real.log η| / c with hv
  have hv0 : 0 ≤ v := by positivity
  have hvη : Real.exp (-(c * v)) ≤ η := by
    rw [show c * v = |Real.log η| by rw [hv]; field_simp]
    calc _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log η)])
      _ = η := Real.exp_log hη0
  set M := Cn + v with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨ρ, hρ, hMρ⟩ := exists_rho ha hκ hM0
  obtain ⟨C', hC', hcurve⟩ := hcurve ρ hρ
  set L : ℝ := (Z.card : ℝ) ^ 2 + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith [sq_nonneg (Z.card : ℝ)]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 2 + 2 * Real.log L + 2 * v + Cs * (C' * ((M + 1) ^ 2 + 1) + Cc * v),
    by positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ m hm hmax k hk
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ < 1 := hγ.2.trans_lt hb
  obtain ⟨G, hGm, hGd, hGl, hGP⟩ := hG γ hγ
  set r : ℝ := ((3 : ℝ) ^ m)⁻¹ with hr
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  have hr0 : 0 < r := by positivity
  have hr3 : r ≤ 1 / 3 := by
    rw [hr, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hr1 : r ≤ 1 := by linarith
  have hscale : ∀ n : ℕ, 1 ≤ n → P.real {ω | ψ ω ∈ crossingAt 0 r (3 ^ n * r) 0} =
      crossProb P ψ n 0 := fun n hn => by
    have h := CrossScaling.proof φ μ hφ hμ γ ⟨hγ0, hγ1⟩ Ω P ψ hψ 0 r n 0
      ⟨-(m : ℤ), by rw [hr, zpow_neg, zpow_natCast]⟩ hn
    rwa [mul_zero] at h
  set p := crossProb P ψ m 0 with hp
  have hp0 : 0 ≤ p := crossProb_nonneg P ψ m 0
  have hE : P.real {ω | ψ ω ∈ crossingAt 0 r 1 0} = p := by
    have h := hscale m hm
    rwa [show (3 : ℝ) ^ m * r = 1 from mul_inv_cancel₀ h3m.ne'] at h
  have hT : P.real {ω | ψ ω ∈ crossingAt 0 r (3 ^ k) 0} = crossProb P ψ (m + k) 0 := by
    rw [← hscale (m + k) (by lia), show (3 : ℝ) ^ (m + k) * r = 3 ^ k by
      rw [hr, pow_add]; field_simp]
  -- the three bad events
  have hbad : ∀ B : Set C(Plane, ℝ), MeasurableSet B →
      DependsOnInc 0 {x | 1 / 3 ≤ ‖x‖} (· ∈ B) → P {ω | ψ ω ∈ B} ≤ ENNReal.ofReal η →
      P.real ({ω | ψ ω ∈ B} ∩ {ω | ψ ω ∈ crossingAt 0 r 1 0}) ≤ p / 6 := by
    intro B hB hBd hBP
    refine (hend γ hγ Ω P ψ hψ m hm (fun j hj => (hmax j hj).trans ?_) B hB hBd).trans ?_
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) hp0
    · have h1 := Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hη0.le hBP)
      have h2 := mul_le_mul_of_nonneg_left h1 hCe.le
      rw [hηs] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hp0
      exact h3.trans_eq (by ring)
  have hnorm : ∀ J : Finset ℤ, (∀ j ∈ J, 1 ≤ j) →
      P.real ({ω | ψ ω ∈ badNorms γ (Cn * J.card + v) J} ∩ {ω | ψ ω ∈ crossingAt 0 r 1 0}) ≤
        p / 6 := fun J hJ =>
    hbad _ (measurableSet_badNorms hγ0 _ _) (dependsOnInc_badNorms hγ0 _ hJ)
      ((htail γ hγ Ω P ψ hψ J v hv0).trans (ENNReal.ofReal_le_ofReal hvη))
  have hbG := hbad Gᶜ hGm.compl (fun f g hfg => congrArg Not (hGd f g fun x hx => hfg x (by
    have h := hx.1
    rwa [sub_zero] at h))) (hGP Ω P ψ hψ)
  have hhalf := half_le hE hbG (hnorm {1} (by simp)) (hnorm (indices k) fun j => mem_indices)
  rw [card_indices, Finset.card_singleton, Nat.cast_one, mul_one] at hhalf
  -- the choice of the points and of the integers
  set U := Cn * k + v with hU
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨W, hW, hWc⟩ := exists_families k hU0
  have hcard : (((Fintype.piFinset fun _ : ℤˣ => Z) ×ˢ W).card : ℝ) ≤ L * Real.exp U := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_units_int]
    push_cast
    exact mul_le_mul (by rw [hL]; linarith) hWc (by positivity) (by positivity)
  rcases hp0.eq_or_lt with hp1 | hp1
  · rw [← hp1, mul_zero]
    exact crossProb_nonneg P ψ (m + k) 0
  obtain ⟨q, hq, hqP⟩ := exists_large (P := P) ((Fintype.piFinset fun _ : ℤˣ => Z) ×ˢ W)
    (B := fun q => {ω | ψ ω ∈ goodEvent γ κ r M q}) (fun ω hω => by
      obtain ⟨hω, ⟨h1, h2⟩, h3⟩ := hω
      obtain ⟨z, hz, hz'⟩ := exists_end hκ hr3 (fun σ h hh x y hx hy hxy =>
        (hGl (ψ ω) (not_not.1 h1) σ h hh x y hx hy hxy).1) hω
      obtain ⟨w, hw, hw'⟩ := exists_family hU0 (not_lt.1 h3)
      exact mem_iUnion₂.2 ⟨(z, w), Finset.mem_product.2
        ⟨Fintype.mem_piFinset.2 hz, (hW w).2 hw⟩, hz',
        norm_le_of_not_bad hM0.le (by nlinarith) h2, hw'⟩)
    (half_pos hp1) hhalf (by positivity) hcard
  obtain ⟨z, w⟩ := q
  obtain ⟨hz, hw⟩ := Finset.mem_product.1 hq
  have hz1 : ∀ σ, ‖z σ‖ = 1 := fun σ => hZ _ (Fintype.mem_piFinset.1 hz σ)
  obtain ⟨hw1, hwV⟩ := (hW w).1 hw
  have hsize := sq_goodEvent_le ha hb hCc hC' hρ hcurve hγ hκ hM0 hU0 hMρ hr0 hr1
    (hshift γ hγ Ω P ψ hψ) hk hw1 hwV hz1 (lt_of_lt_of_le (by positivity) hqP)
  rw [hE, hT] at hsize
  have h := final_bound hp0 (crossProb_nonneg P ψ (m + k) 0) hqP (by positivity) fun _ => hsize
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [hU]
  ring

end PlanarASD
