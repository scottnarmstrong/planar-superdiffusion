module

public import PlanarASD.Statements.Density.RandomTime
public import PlanarASD.Statements.Density.SmallBalls
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.Spread.Rebase

/-! # Fast streams are rare

Proof of `FastRare.Stmt`, (12.33), proof of Proposition 12.10, from (12.22).
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- (12.33), proof of Proposition 12.10: the stream seen from the particle is rarely fast. -/
theorem FastRare.proof_of (hE : ExitOne.Stmt) : FastRare.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb N hN
  have hγ0 := hγ.1
  obtain ⟨C, hC, hexit⟩ := hE φ μ hφ hμ γ hγ hb (8 * N / γ) (by positivity)
  refine ⟨2 * C, by positivity, fun ν hν b hbt hνb hb1 => ?_⟩
  obtain ⟨n, hn⟩ := hbt
  have hb0 : 0 < b := by rw [hn]; positivity
  obtain ⟨K, hK⟩ := StreamKernelExists.proof ν hν.1
  have := hK.isMarkovKernel
  set ρ := b ^ (1 - γ / 8) with hρ
  set T := (b ^ (2 - γ)).toNNReal with hT
  have hT0 : 0 < b ^ (2 - γ) := Real.rpow_pos_of_pos hb0 _
  have hRm := measurableSet_reaches 0 ρ T
  have hKm : Measurable fun f : C(Plane, ℝ) => K (f, 0) (reaches 0 ρ T) :=
    (K.measurable_coe hRm).comp (measurable_id.prodMk measurable_const)
  set F : Set C(Plane, ℝ) := {f | IsSublinear f} ∩ {f | 2⁻¹ < K (f, 0) (reaches 0 ρ T)} with hF
  have hFm : MeasurableSet F :=
    SublinearMeasurable.proof.inter (measurableSet_lt measurable_const hKm)
  refine ⟨F, hFm, fun f hf hfF L hL => ?_, fun Ω _ Pr _ ψ hψ t Q hQ => ?_⟩
  · have h1 : ¬ 2⁻¹ < K (f, 0) (reaches 0 ρ T) := fun h => hfF ⟨hf, h⟩
    rw [DiffusionUnique.proof ν f L _ hν.1 f.continuous hL (hK.isDiffusion f hf)]
    exact not_lt.1 h1
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  have hEm : MeasurableSet {a : Ω × Path | recentre (a.2 t) (ψ a.1) ∈ F} :=
    (continuous_recentre.measurable.comp (((measurable_eval_path t).comp measurable_snd).prodMk
      (hψ.measurable.comp measurable_fst))) hFm
  refine ⟨aemeasurable_prob StreamKernelExists.proof DiffusionUnique.proof hν.1 hψ.measurable hS hQ
    hEm 0, ?_⟩
  have henv := DiffusionEnvironment.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ ν hν.1 Q hQ t
    (F.indicator 1) (measurable_one.indicator hFm)
  have e1 : ∀ ω, ∫⁻ X, F.indicator 1 (recentre (X t) (ψ ω)) ∂(Q ω 0) =
      Q ω 0 {X | recentre (X t) (ψ ω) ∈ F} := fun ω => by
    exact lintegral_indicator_one (hEm.preimage measurable_prodMk_left)
  have e2 : ∫⁻ ω, F.indicator 1 (ψ ω) ∂Pr = Pr (ψ ⁻¹' F) :=
    lintegral_indicator_one (hψ.measurable hFm)
  simp only [e1] at henv
  rw [henv, e2]
  -- (12.22) in the units of `b`
  have hν' : ν * b ^ (-γ) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hν.1 (Real.rpow_pos_of_pos hb0 _), ?_⟩
    rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hb0 _)]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hν.1.le _) hνb.le hγ0.le
    rwa [← Real.rpow_mul hν.1.le, one_div_mul_cancel hγ0.ne', Real.rpow_one] at h1
  have hR1 : 1 ≤ b ^ (-(γ / 8)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb0 hb1 (by linarith)
  have hst := (StreamRebase.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ).1 0 n
  rw [← hn] at hst
  have h1 := hexit Ω Pr _ hst (ν * b ^ (-γ)) hν' (b ^ (-(γ / 8))) hR1
  have hset : reaches 0 ρ T = rebasePath γ 0 b ⁻¹' reaches 0 (b ^ (-(γ / 8))) 1 := by
    have e : b ^ (-(γ / 8)) = b⁻¹ * ρ := by
      rw [hρ, ← Real.rpow_neg_one, ← Real.rpow_add hb0]
      congr 1; ring
    ext X
    change (∃ s ≤ T, ρ ≤ ‖X s - 0‖) ↔ ∃ s ≤ 1, b ^ (-(γ / 8)) ≤ ‖rebasePath γ 0 b X s - 0‖
    simp only [rebasePath_apply, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hb0.le, e,
      mul_le_mul_iff_right₀ (inv_pos.2 hb0)]
    have hT' : 0 < T := Real.toNNReal_pos.2 hT0
    constructor
    · rintro ⟨s, hs, h2⟩
      refine ⟨s / T, (div_le_one hT').2 hs, ?_⟩
      rwa [mul_div_cancel₀ _ hT'.ne']
    · rintro ⟨s, hs, h2⟩
      exact ⟨T * s, mul_le_of_le_one_right zero_le hs, h2⟩
  have h2 := (MeanProbLE.of_rebase DiffusionScaling.proof hν.1 hb0 0
    (measurableSet_reaches 0 _ 1) hset h1) (fun ω => streamLaw K (ψ ω))
    (hS.mono fun ω h => hK.isDiffusion _ h)
  have e3 : C * (b ^ (-(γ / 8))) ^ (-(8 * N / γ)) = C * b ^ N := by
    rw [← Real.rpow_mul hb0.le]
    congr 2
    field_simp
  rw [e3] at h2
  -- Markov's inequality
  have h3 := (mul_meas_ge_le_lintegral₀ h2.1 2⁻¹).trans h2.2
  have h4 : Pr (ψ ⁻¹' F) ≤ Pr {ω | 2⁻¹ ≤ streamLaw K (ψ ω) 0 (reaches 0 ρ T)} :=
    measure_mono fun ω hω => (show 2⁻¹ < K (ψ ω, 0) (reaches 0 ρ T) from hω.2).le
  calc Pr (ψ ⁻¹' F) = 2 * (2⁻¹ * Pr (ψ ⁻¹' F)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * ENNReal.ofReal (C * b ^ N) :=
        mul_le_mul_right ((mul_le_mul_right h4 _).trans h3) _
    _ = _ := by
        rw [mul_assoc 2 C, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]

end PlanarASD
