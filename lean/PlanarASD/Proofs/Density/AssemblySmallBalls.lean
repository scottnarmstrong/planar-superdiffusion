module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Statements.Density.RandomTime
public import PlanarASD.Statements.Density.SmallBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The assembly of Proposition 12.10: the reduction to `ν ≤ 1` and `1/9 ≤ t ≤ 1`, and the first
bound of (12.31). Every hypothesis is a statement by name. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- With the smallest power `L` of three that is at least `R = t^{1/(2-γ)}`, the diffusivity becomes
at most one and the time lies in `[1/9, 1]`, proof of Proposition 12.10. -/
theorem exists_unit_scale {γ ν t : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (ht : ν ^ ((2 - γ) / γ) ≤ t) : ∃ n : ℤ, t ^ (1 / (2 - γ)) ≤ (3 : ℝ) ^ n ∧
      ν * ((3 : ℝ) ^ n) ^ (-γ) ∈ Ioc (0 : ℝ) 1 ∧ t ≤ ((3 : ℝ) ^ n) ^ (2 - γ) ∧
      ((3 : ℝ) ^ n) ^ (2 - γ) ≤ 9 * t := by
  have h2 : 0 < 2 - γ := by linarith [hγ.2]
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  have hR : 0 < t ^ (1 / (2 - γ)) := by positivity
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hR (by norm_num : (1 : ℝ) < 3)
  refine ⟨m + 1, hm2, ?_⟩
  set L : ℝ := (3 : ℝ) ^ (m + 1) with hL
  have hL0 : 0 < L := by positivity
  have hL3 : L ≤ 3 * t ^ (1 / (2 - γ)) := by
    rw [hL, zpow_add₀ (by norm_num), zpow_one]; linarith
  have e : (t ^ (1 / (2 - γ))) ^ (2 - γ) = t := by
    rw [← Real.rpow_mul ht0.le, one_div_mul_cancel h2.ne', Real.rpow_one]
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc ν = (ν ^ ((2 - γ) / γ)) ^ (1 / (2 - γ) * γ) := by
          rw [← Real.rpow_mul hν.le]
          have : (2 - γ) / γ * (1 / (2 - γ) * γ) = 1 := by field_simp [hγ.1.ne']
          rw [this, Real.rpow_one]
      _ ≤ t ^ (1 / (2 - γ) * γ) :=
          Real.rpow_le_rpow (by positivity) ht (by have := hγ.1; positivity)
      _ = (t ^ (1 / (2 - γ))) ^ γ := Real.rpow_mul ht0.le _ _
      _ ≤ L ^ γ := Real.rpow_le_rpow hR.le hm2 hγ.1.le
  · calc t = (t ^ (1 / (2 - γ))) ^ (2 - γ) := e.symm
      _ ≤ L ^ (2 - γ) := Real.rpow_le_rpow hR.le hm2 h2.le
  · calc L ^ (2 - γ) ≤ (3 * t ^ (1 / (2 - γ))) ^ (2 - γ) :=
          Real.rpow_le_rpow hL0.le hL3 h2.le
      _ = 3 ^ (2 - γ) * t := by rw [Real.mul_rpow (by norm_num) hR.le, e]
      _ ≤ 3 ^ (2 : ℝ) * t := by
          gcongr
          · norm_num
          · linarith [hγ.1]
      _ = 9 * t := by norm_num

/-- **Proposition 12.10(ii)** from the case `ν ≤ 1`, `1/9 ≤ t ≤ 1`. -/
theorem SmallBalls.proof_of (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (h : SmallBallsUnit.Stmt) : SmallBalls.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb q hq
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ hb q hq
  refine ⟨C, hC, fun Ω _ P _ ψ hψ ν t hν ht => ?_⟩
  obtain ⟨n, h1, h2, h3, h4⟩ := exists_unit_scale hγ hν ht
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL0 : 0 < L := by positivity
  have hc0 : 0 < L ^ (2 - γ) := by positivity
  have ht0 : (0 : ℝ) < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  have hc : (0 : ℝ≥0) < (L ^ (2 - γ)).toNNReal := Real.toNNReal_pos.2 hc0
  have hct : (L ^ (2 - γ)).toNNReal * (t / (L ^ (2 - γ)).toNNReal) = t := by
    field_simp
  obtain ⟨A, hA, hA1, hAC, hAb⟩ := h Ω P _ ((hR φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 n) _ h2
    (t / (L ^ (2 - γ)).toNNReal) (by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hc0.le, le_div_iff₀ hc0]; linarith) (by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hc0.le, div_le_one hc0]; exact h3)
  refine ⟨A, hA, hA1, hAC, ?_⟩
  filter_upwards [hAb] with ω hω Q hQ y b hb
  refine le_trans ?_ (hω _ (hQ.rebase hs hν hL0 0) (L⁻¹ • y) b hb)
  have hm : MeasurableSet {X : Path | ‖X (t / (L ^ (2 - γ)).toNNReal) - L⁻¹ • y‖ ≤ b} :=
    measurableSet_le ((measurable_eval_path _).sub_const _).norm measurable_const
  rw [rebaseLaw_zero 0 L Q hm]
  refine measure_mono fun X hX => ?_
  have hX : ‖X t - y‖ ≤ b * (t : ℝ) ^ (1 / (2 - γ)) := hX
  simp only [mem_preimage, mem_ofPred_eq, rebasePath_apply]
  rw [hct, sub_zero, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le,
    inv_mul_le_iff₀ hL0, mul_comm]
  exact hX.trans (mul_le_mul_of_nonneg_left h1 hb.1.le)

theorem lintegral_Icc_mul {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ s in Icc (c * a) (c * b), F s = ENNReal.ofReal c * ∫⁻ s in Icc a b, F (c * s) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have h1 : volume = ENNReal.ofReal c • Measure.map e volume := by
    have h := Real.smul_map_volume_mul_left hc.ne'
    rw [abs_of_pos hc] at h
    exact h.symm
  have h2 : ∀ s, (Icc (c * a) (c * b)).indicator F (e s) = (Icc a b).indicator
      (fun s => F (c * s)) s := by
    intro s
    have : e s = c * s := rfl
    simp only [indicator, this, mem_Icc, mul_le_mul_iff_right₀ hc]
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  conv_lhs => rw [h1]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  simp only [h2, smul_eq_mul]

/-- The first bound of (12.31), proof of Proposition 12.10. -/
theorem occupation_unit (hE : DiffusionDensity.Stmt) (hS : StreamSublinear.Stmt)
    (hT : TwoTimesMoments.Stmt) (hO : TwoTimesOccupation.Stmt) :
    ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
      ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
        ∀ t ∈ Icc (1 / 9 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
        ∀ Q : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) →
          ∫⁻ ω, (∫⁻ s in Icc t (4 * t), Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ}) ∂Pr ≤
            ENNReal.ofReal (C * ρ ^ 2) := by
  intro φ μ _ hφ hμ γ hγ hb
  obtain ⟨C₁, hC₁, hT⟩ := hT φ μ hφ hμ γ hγ hb 1 one_pos
  obtain ⟨C₂, hC₂, hO⟩ := hO
  obtain ⟨_, _, hE⟩ := hE
  refine ⟨C₂ * (C₁ * Real.pi), by positivity, fun Ω _ P _ ψ hψ ν hν t ht ρ hρ Q hQ => ?_⟩
  have hS := hS φ μ hφ hμ γ hγ Ω P ψ hψ
  classical
  have hex : ∀ ω, ∃ p, IsSublinear (ψ ω) → IsDiffusion ν (ψ ω) (Q ω) →
      IsTransitionDensity (Q ω) p := fun ω => by
    by_cases h : IsSublinear (ψ ω) ∧ IsDiffusion ν (ψ ω) (Q ω)
    · obtain ⟨p, hp, -⟩ := hE ν _ _ hν.1 h.1 h.2
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨fun _ _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p hp using hex
  obtain ⟨hm, hmom⟩ := hT Ω P ψ hψ ν hν Q p (by
    filter_upwards [hS, hQ] with ω h1 h2 using ⟨h2, hp ω h1 h2⟩) 0
  set θ := (timeLaw ν).conv (timeLaw ν)
  set B := Metric.closedBall (0 : Plane) ρ with hB
  have hle : ∀ᵐ ω ∂P, ∫⁻ s in Icc t (4 * t), Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ} ≤
      ENNReal.ofReal C₂ * ∫⁻ v in B, timeDensity (p ω) θ 0 v := by
    filter_upwards [hS, hQ] with ω h1 h2
    refine le_trans ?_ (hO ν hν (ψ ω) (Q ω) (p ω) h1 h2 (hp ω h1 h2) 0 B
      Metric.isClosed_closedBall.measurableSet)
    refine (lintegral_mono fun s => ?_).trans (lintegral_mono_set (Icc_subset_Icc ht.1
      (by linarith [ht.2])))
    refine measure_mono fun X hX => ?_
    simpa [hB] using hX
  refine (lintegral_mono_ae hle).trans ?_
  have hm' : AEMeasurable (Function.uncurry fun ω v => timeDensity (p ω) θ 0 v)
      (P.prod (volume.restrict B)) := by
    refine hm.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hm']
  have h1 : ∀ v, ∫⁻ ω, timeDensity (p ω) θ 0 v ∂P ≤ ENNReal.ofReal C₁ := fun v => by
    simpa only [ENNReal.rpow_one] using hmom v
  calc _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * volume B) := by
        gcongr
        refine (lintegral_mono h1).trans (le_of_eq ?_)
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by
        rw [hB, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hρ.le,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul hC₂.le]
        congr 1
        ring

/-- **Proposition 12.10(i)** from Lemma 12.9. -/
theorem SmallBallsOccupation.proof_of (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hE : DiffusionDensity.Stmt) (hS : StreamSublinear.Stmt) (hR : StreamRebase.Stmt)
    (hs : DiffusionScaling.Stmt) (hT : TwoTimesMoments.Stmt) (hO : TwoTimesOccupation.Stmt) :
    SmallBallsOccupation.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb
  obtain ⟨C, hC, h⟩ := occupation_unit hE hS hT hO φ μ hφ hμ γ hγ hb
  refine ⟨9 * C, by positivity, fun Ω _ P _ ψ hψ ν t ρ hν ht hρ Q hQ => ⟨?_, ?_⟩⟩
  · have := aemeasurable_occupation hK hU hν hψ.measurable (hS φ μ hφ hμ γ hγ Ω P ψ hψ) hQ
      (Metric.isClosed_closedBall (x := (0 : Plane)) (ε := ρ)).measurableSet (Icc t (4 * t)) 0
    simpa only [mem_closedBall_zero_iff] using this
  obtain ⟨n, h1, h2, h3, h4⟩ := exists_unit_scale hγ hν ht
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL0 : 0 < L := by positivity
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  set c := L ^ (2 - γ) with hc
  have hc0 : 0 < c := by positivity
  have hct : c * (t / c) = t := by field_simp
  have key := h Ω P _ ((hR φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 n) _ h2 (t / c)
    ⟨by rw [le_div_iff₀ hc0]; linarith, by rw [div_le_one hc0]; exact h3⟩ (ρ / L) (by positivity)
    (fun ω => rebaseLaw γ 0 L (Q ω)) (by
      filter_upwards [hQ] with ω hω using hω.rebase hs hν hL0 0)
  have e : ∀ ω, ∫⁻ s in Icc t (4 * t), Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ} =
      ENNReal.ofReal c * ∫⁻ s in Icc (t / c) (4 * (t / c)),
        rebaseLaw γ 0 L (Q ω) 0 {X | ‖X s.toNNReal‖ ≤ ρ / L} := by
    intro ω
    have := lintegral_Icc_mul hc0 (fun s => Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ}) (t / c) (4 * (t / c))
    rw [hct, show c * (4 * (t / c)) = 4 * t by field_simp] at this
    rw [this]
    congr 1
    refine lintegral_congr fun s => ?_
    have hm : MeasurableSet {X : Path | ‖X s.toNNReal‖ ≤ ρ / L} :=
      measurableSet_le (measurable_eval_path _).norm measurable_const
    rw [rebaseLaw_zero 0 L _ hm]
    congr 1
    ext X
    simp only [mem_preimage, mem_ofPred_eq, rebasePath_apply]
    rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_eq_div,
      div_le_div_iff_of_pos_right hL0, Real.toNNReal_mul hc0.le]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right key _).trans ?_
  rw [← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR0 : 0 < t ^ (1 / (2 - γ)) := by positivity
  have h5 : (ρ / L) ^ 2 ≤ (ρ / t ^ (1 / (2 - γ))) ^ 2 := by gcongr
  calc c * (C * (ρ / L) ^ 2) ≤ (9 * t) * (C * (ρ / t ^ (1 / (2 - γ))) ^ 2) := by gcongr
    _ = _ := by ring

end PlanarASD
