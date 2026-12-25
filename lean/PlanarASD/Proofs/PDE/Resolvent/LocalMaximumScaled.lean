module

public import PlanarASD.Statements.Background.Process.Estimates
public import PlanarASD.Statements.Background.PDE.Regularity
import PlanarASD.Proofs.PDE.Spaces.Affine
import PlanarASD.Proofs.PDE.Resolvent.Equation

/-! # The local maximum at every radius

Proof of `LocalMaximumScaled.Stmt` (§13.1), from the
statement at radius one, `LocalMaximum.Stmt`, by the change of variables `X = x + ρ y`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open Resolvent

/-- The local maximum at every radius, from radius one. -/
theorem LocalMaximumScaled.proof_of (h : LocalMaximum.Stmt) : LocalMaximumScaled.Stmt := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun x ν D ρ ψ w p hν hρ hψ hosc hw hwc hw0 hsub => ?_⟩
  set A : Plane → Plane := fun y => x + ρ • y with hA
  have hAc : Continuous A := by fun_prop
  have hpre : A ⁻¹' Metric.ball x ρ = Metric.ball 0 1 := by
    ext y
    simp only [hA, mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
      norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_iff_lt_one_right hρ
  have hmaps : MapsTo A (Metric.ball 0 1) (Metric.ball x ρ) := fun y hy => by
    rw [← hpre] at hy; exact hy
  have hw' := hw.comp_affine x hρ.ne'
  rw [hpre] at hw'
  have hsub' : ∀ η r, IsH10 (Metric.ball 0 1) η r →
      0 ≤ᵐ[volume.restrict (Metric.ball (0 : Plane) 1)] η →
      ∫ y in Metric.ball (0 : Plane) 1,
        ⟪flux ν (fun y => ψ (A y)) (fun y => ρ • p (A y)) y, r y⟫ ≤ 0 := by
    intro η r hη hη0
    -- the inverse change of variables
    set B : Plane → Plane := fun X => (-(ρ⁻¹ • x)) + ρ⁻¹ • X with hB
    have hBA y : B (A y) = y := by
      simp only [hB, hA, smul_add, inv_smul_smul₀ hρ.ne', neg_add_cancel_left]
    have hAB X : A (B X) = X := by
      simp only [hB, hA, smul_add, smul_neg, smul_inv_smul₀ hρ.ne', add_neg_cancel_left]
    have hpreB : B ⁻¹' Metric.ball 0 1 = Metric.ball x ρ := by
      rw [← hpre, ← preimage_comp]
      have : A ∘ B = id := funext hAB
      rw [this, preimage_id]
    have hη' := hη.comp_affine (-(ρ⁻¹ • x)) (inv_ne_zero hρ.ne')
    change IsH10 (B ⁻¹' _) (fun X => η (B X)) (fun X => ρ⁻¹ • r (B X)) at hη'
    rw [hpreB] at hη'
    have hη0' : 0 ≤ᵐ[volume.restrict (Metric.ball x ρ)] fun X => η (B X) := by
      have hm := Spaces.map_affine_restrict (-(ρ⁻¹ • x)) (inv_ne_zero hρ.ne') (Metric.ball 0 1)
      change Measure.map B (volume.restrict (B ⁻¹' _)) = _ at hm
      rw [hpreB] at hm
      have hBm : AEMeasurable B (volume.restrict (Metric.ball x ρ)) :=
        (by fun_prop : Continuous B).aemeasurable
      refine ae_of_ae_map (p := fun y => 0 ≤ η y) hBm ?_
      rw [hm]
      exact Measure.ae_smul_measure hη0 _
    have key := hsub _ _ hη' hη0'
    have hint := Spaces.setIntegral_affine x hρ.ne' (Metric.ball x ρ)
      (fun X => ⟪flux ν ψ p X, ρ⁻¹ • r (B X)⟫)
    change ∫ y in A ⁻¹' _, ⟪flux ν ψ p (A y), ρ⁻¹ • r (B (A y))⟫ = _ at hint
    rw [hpre] at hint
    have e : ∫ y in Metric.ball (0 : Plane) 1,
        ⟪flux ν (fun y => ψ (A y)) (fun y => ρ • p (A y)) y, r y⟫ =
        ρ ^ 2 * ∫ y in Metric.ball (0 : Plane) 1, ⟪flux ν ψ p (A y), ρ⁻¹ • r (B (A y))⟫ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hf : flux ν (fun y => ψ (A y)) (fun y => ρ • p (A y)) y = ρ • flux ν ψ p (A y) := by
        simp only [flux, rot_smul, smul_add]
        rw [smul_comm ν ρ, smul_comm (ψ (A y)) ρ]
      dsimp only
      rw [hf, hBA, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [e, hint, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact key
  have hmain := h 0 ν D (fun y => ψ (A y)) (fun y => w (A y)) (fun y => ρ • p (A y)) hν
    (hψ.comp hAc.continuousOn hmaps) (fun y hy y' hy' => hosc _ (hmaps hy) _ (hmaps hy')) hw'
    (hwc.comp hAc.continuousOn hmaps) (fun y hy => hw0 _ (hmaps hy)) hsub'
  have hint := Spaces.setIntegral_affine x hρ.ne' (Metric.ball x ρ) (fun X => w X ^ 2)
  change ∫ y in A ⁻¹' _, w (A y) ^ 2 = _ at hint
  rw [hpre] at hint
  have h0 : A 0 = x := by simp [hA]
  rw [hint, h0, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hρ.le] at hmain
  refine hmain.trans (le_of_eq ?_)
  ring

end PlanarASD
