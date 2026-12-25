module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Exits.Spreading
public import PlanarASD.Statements.Exits.Units
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Exits.Spread.Band
import PlanarASD.Proofs.Exits.UnitsTools
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Process.ExitTimes

/-! # The exit from the large square

Proof of `FarExit.Stmt`, (13.34), §13.6, from Lemma 13.1 with
`ζ = 1/4` in physical units. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- A path that leaves the large square reaches the distance `r^{-2}`. -/
theorem stays_compl_subset (r : ℝ) (t : ℝ≥0) :
    (stays (bigSquare r) t)ᶜ ⊆ reaches 0 (r ^ 2)⁻¹ t := by
  intro X hX
  simp only [stays, mem_compl_iff, mem_ofPred_eq, not_forall] at hX
  obtain ⟨s, hs, h⟩ := hX
  simp only [bigSquare, openSquare, mem_ofPred_eq, not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨s, hs, ?_⟩
  have h1 := PiLp.norm_apply_le (X s - 0) i
  rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
  linarith

/-- The event in the units `(0, R)`, seen from the original particle. -/
theorem rebase_preimage_subset {γ R a : ℝ} (hR : 0 < R) {t T : ℝ≥0}
    (hT : R ^ (2 - γ) * t ≤ (T : ℝ)) :
    rebasePath γ 0 R ⁻¹' reaches 0 a t ⊆ reaches 0 (R * a) T := by
  rintro X ⟨s, hst, hX⟩
  have hc0 : 0 < R ^ (2 - γ) := by positivity
  refine ⟨(R ^ (2 - γ)).toNNReal * s, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hc0.le]
    exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) hc0.le).trans hT
  · rw [rebasePath_apply, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_eq_div, le_div_iff₀ hR] at hX
    linarith

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **(13.34)**, §13.6: the particle rarely leaves the large square up to the time `C₀ H_n`. -/
theorem FarExit.proof_of (hE : ExitCrude.Stmt) (hD : DimensionGtOne.Stmt) : FarExit.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα _ ν C₀ N hν hC₀ hN
  have hF0 : 0 ≤ max (excess γ α) 0 := le_max_right _ _
  have hFγ := max_excess_lt hγ (hD φ μ hφ hμ γ hγ α hα)
  have hz : walkExponent γ α = 2 - γ + max (excess γ α) 0 := rfl
  have hz0 : 0 < walkExponent γ α := by rw [hz]; linarith [hγ.2]
  obtain ⟨C, hC, h⟩ := hE φ μ hφ hμ γ hγ α hα ν (1 / 4) N hν (by norm_num) hN
  have hpow := fun n => pow_eq_unitTime γ α ν n
  set F := max (excess γ α) 0
  set z := walkExponent γ α
  set rs := physicalScale γ ν with hrs
  have hrs0 : 0 < rs := physicalScale_pos γ ν
  set M := max 1 (C₀ * rs ^ (-F)) with hM
  have hM0 : 0 < M := by positivity
  set e := (1 + F) / z + 1 / 4 with he
  have he0 : 0 < e := by positivity
  refine ⟨C * (M ^ e * rs ^ 2) ^ N, by positivity, fun Ω _ P _ ψ hψ n Q hQ => ?_⟩
  have hsub := StreamSublinear.proof φ μ hφ hμ γ hγ Ω P ψ hψ
  obtain ⟨K, hK⟩ := StreamKernelExists.proof ν hν
  set x : ℝ := (3 : ℝ) ^ n with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by positivity
  set H := unitTime γ α (unitScale γ ν n) with hH
  set t : ℝ≥0 := (C₀ * H).toNNReal with ht
  have hxa : 0 < x ^ (2 - γ) := by positivity
  have hL : ∀ᵐ ω ∂P, IsDiffusion ν (ψ ω) (streamLaw K (ψ ω)) := by
    filter_upwards [hsub] with ω hω using hK.isDiffusion _ hω
  have hE' : MeasurableSet (stays (bigSquare (unitScale γ ν n)) t)ᶜ :=
    (measurableSet_stays (InverseAsm.isOpen_openSquare _ _) t).compl
  have hQL : (fun ω => Q ω 0 (stays (bigSquare (unitScale γ ν n)) t)ᶜ) =ᵐ[P] fun ω =>
      streamLaw K (ψ ω) 0 (rebasePath γ 0 x ⁻¹' (stays (bigSquare (unitScale γ ν n)) t)ᶜ) := by
    filter_upwards [hQ, hL] with ω h1 h2
    rw [DiffusionUnique.proof _ _ _ _ (unitVisc_pos γ hν n) (rebase γ 0 x (ψ ω)).continuous h1
      (h2.rebase DiffusionScaling.proof hν hx0 0), rebaseLaw_zero 0 x _ hE']
  have hpre := measurable_rebasePath γ 0 x hE'
  refine ⟨(aemeasurable_prob StreamKernelExists.proof DiffusionUnique.proof hν hψ.measurable hsub hL
    (E := {q | q.2 ∈ rebasePath γ 0 x ⁻¹' (stays (bigSquare (unitScale γ ν n)) t)ᶜ})
    (measurable_snd hpre) 0).congr hQL.symm, ?_⟩
  rw [lintegral_congr_ae hQL]
  -- the time and the distance in physical units
  set T : ℝ≥0 := (M * x ^ z).toNNReal with hT
  have hTc : (T : ℝ) = M * x ^ z := Real.coe_toNNReal _ (by positivity)
  have hT1 : 1 ≤ T := by
    rw [← NNReal.coe_le_coe, hTc]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hx1 hz0.le)
  have hH0 : 0 < H := by rw [hH, unitTime]; exact Real.rpow_pos_of_pos (unitScale_pos γ ν n) _
  have htT : x ^ (2 - γ) * (t : ℝ) ≤ T := by
    have h1 : H = rs ^ (-F) * x ^ F := by
      rw [hpow n, ← mul_assoc, ← Real.rpow_add hrs0, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hTc, ht, Real.coe_toNNReal _ (by positivity), h1, hz, Real.rpow_add hx0]
    calc _ = C₀ * rs ^ (-F) * (x ^ (2 - γ) * x ^ F) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hr0 := unitScale_pos γ ν n
  have hincl := (preimage_mono (stays_compl_subset (unitScale γ ν n) t)).trans
    (rebase_preimage_subset (a := (unitScale γ ν n ^ 2)⁻¹) hx0 htT)
  refine ((lintegral_mono fun ω => measure_mono hincl).trans
    (h Ω P ψ hψ T (x * (unitScale γ ν n ^ 2)⁻¹) 0 hT1 (by positivity) _ hL).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have e1 : x * (unitScale γ ν n ^ 2)⁻¹ = x ^ (3 : ℝ) * (rs ^ 2)⁻¹ := by
    rw [unitScale, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [← hx, ← hrs]
    field_simp
  have e2 : (T : ℝ) ^ e = M ^ e * x ^ (z * e) := by
    rw [hTc, Real.mul_rpow hM0.le (by positivity), ← Real.rpow_mul hx0.le]
  have e3 : (T : ℝ) ^ e / (x * (unitScale γ ν n ^ 2)⁻¹) ≤ M ^ e * rs ^ 2 * x ^ (-(1 / 2) : ℝ) := by
    have e4 : x ^ (z * e) ≤ x ^ (-(1 / 2) : ℝ) * x ^ (3 : ℝ) := by
      rw [← Real.rpow_add hx0]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have : z * e = 1 + F + z / 4 := by rw [he]; field_simp
      rw [this, hz]
      linarith [hγ.1, hγ.2]
    rw [e1, e2, div_le_iff₀ (by positivity)]
    calc M ^ e * x ^ (z * e) ≤ M ^ e * (x ^ (-(1 / 2) : ℝ) * x ^ (3 : ℝ)) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ (M ^ e * rs ^ 2 * x ^ (-(1 / 2) : ℝ)) ^ N := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le, hx,
        ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num)]
      congr 2
      ring

end PlanarASD
