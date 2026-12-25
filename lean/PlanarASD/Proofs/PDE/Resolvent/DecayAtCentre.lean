module

public import PlanarASD.Statements.Background.Process.Estimates
import PlanarASD.Proofs.PDE.Resolvent.Decay
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Resolvent.Skew
import PlanarASD.Proofs.PDE.Spaces.Facts
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The exit function at the centre of a square

Proof of `ExitDecayAtCentre.Stmt` (proof of Lemma 12.3), from the local maximum at every radius,
`LocalMaximumScaled.Stmt`, and the energy decay. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open Resolvent

private theorem integral_partial_eq_zero {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (v : Plane) : ∫ x in U, fderiv ℝ φ x v = 0 := by
  have h1 := setIntegral_isTest (g := fun _ => 1) (isTest_partial hφ v)
  simp only [one_mul] at h1
  have i1 := memLp_one_iff_integrable.1 (memLp_of_isTest (isTest_partial hφ v) 1 volume)
  have i2 := memLp_one_iff_integrable.1 (memLp_of_isTest hφ 1 volume)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun _ => (1 : ℝ)) (g := φ) (v := v) (by simp) (by simpa using i1) (by simpa using i2)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.contDiff.differentiable (by simp) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] at h2
  rw [h1, h2]

/-- The decay at the centre of the square, from the local maximum at every radius. -/
theorem ExitDecayAtCentre.proof_of (h : LocalMaximumScaled.Stmt) : ExitDecayAtCentre.Stmt := by
  obtain ⟨C, hC, hloc⟩ := h
  obtain ⟨C', hC', hdec⟩ := ExitEnergyDecay.proof
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨16 * C ^ 2 * (C' * k ^ 2) ^ k, by positivity,
    fun ν ω lam L ψ u z hν hlam hL hψ hω huc hu => ?_⟩
  have hdec := hdec ν ω lam L ψ u z k hν hlam hL hk hψ hω hu
  have hmax := ResolventMaximum.proof ν lam (2 * L) ψ (fun _ => 1) u z hν hψ hlam measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hu
  obtain ⟨p, hp, heq⟩ := hu
  set B := Metric.ball z (L / 2) with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBS : B ⊆ openSquare z L := fun x hx i => by
    rw [hB, Metric.mem_ball, dist_eq_norm] at hx
    exact (PiLp.norm_apply_le (x - z) i).trans_lt hx
  have hSS : openSquare z L ⊆ openSquare z (2 * L) := fun x hx i =>
    (hx i).trans_le (by linarith)
  have hBQ := hBS.trans hSS
  have hzQ : z ∈ openSquare z (2 * L) := fun i => by simpa using hL
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω z hzQ z hzQ)
  have hfin : IsFiniteMeasure (volume.restrict (openSquare z (2 * L))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openSquare_ne_top z _).lt_top⟩
  have hfinB : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hpB := H1Restrict.proof _ _ hBo hBQ _ _ hp.toIsH1
  have mw : MemLp (fun x => 1 - lam * u x) 2 (volume.restrict B) :=
    (memLp_const 1).sub (hpB.memLp.const_mul lam)
  -- `w = 1 - λu` is in `H¹` of the disk
  have hw : IsH1 B (fun x => 1 - lam * u x) (fun x => -(lam • p x)) := by
    refine ⟨mw, (hpB.gradMemLp.const_smul lam).neg, fun φ hφ i => ?_⟩
    have hd := isTest_partial hφ (EuclideanSpace.single i 1)
    have i1 := (memLp_of_isTest hd 1 (volume.restrict B)).integrable le_rfl
    have i2 := (integrable_mul_of_memLp hpB.memLp (memLp_of_isTest hd 2 _)).const_mul lam
    have e1 : ∫ x in B, (1 - lam * u x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        (∫ x in B, fderiv ℝ φ x (EuclideanSpace.single i 1)) -
          ∫ x in B, lam * (u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1, integral_partial_eq_zero hφ, integral_const_mul, hpB.weakGrad φ hφ i,
      zero_sub, mul_neg, neg_neg, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [mul_assoc]
  have hwc : ContinuousOn (fun x => 1 - lam * u x) B :=
    continuousOn_const.sub (continuousOn_const.mul (huc.mono hBQ))
  -- `w ≥ 0`, first almost everywhere and then by continuity
  have hw0 : ∀ y ∈ B, 0 ≤ 1 - lam * u y := by
    have hae : (fun x => max (1 - lam * u x) 0) =ᵐ[volume.restrict B]
        fun x => 1 - lam * u x := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hBQ) hmax] with x hx
      exact max_eq_left (by linarith [hx.2])
    have := Measure.eqOn_open_of_ae_eq hae hBo (hwc.sup continuousOn_const) hwc
    exact fun y hy => (le_max_right _ _).trans_eq (this hy)
  have mψ : MemLp ψ ∞ (volume.restrict B) :=
    (memLp_top_of_continuous hψ z (2 * L)).mono_measure (Measure.restrict_mono_set volume hBQ)
  have hsub : ∀ η r, IsH10 B η r → 0 ≤ᵐ[volume.restrict B] η →
      ∫ y in B, ⟪flux ν ψ (fun x => -(lam • p x)) y, r y⟫ ≤ 0 := by
    intro η r hη hη0
    have e := eq_of_isTest (lam := lam) hpB.memLp (memLp_flux (ν := ν) mψ hpB.gradMemLp)
      (memLp_const 1) (fun φ hφ => eqn_restrict hBQ heq hφ) hη
    have e1 : ∫ y in B, ⟪flux ν ψ (fun x => -(lam • p x)) y, r y⟫ =
        -(lam * ∫ y in B, ⟪flux ν ψ p y, r y⟫) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [flux_neg, inner_neg_left, inner_flux, inner_flux, rot_smul, real_inner_smul_left,
        real_inner_smul_left]
      ring
    have e2 : 0 ≤ ∫ y in B, (1 - lam * u y) * η y := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hη0, ae_restrict_mem hBo.measurableSet] with x h1 h2
      exact mul_nonneg (hw0 x h2) h1
    have e3 : ∫ y in B, (1 - lam * u y) * η y =
        (∫ y in B, 1 * η y) - lam * ∫ y in B, u y * η y := by
      rw [← integral_const_mul, ← integral_sub (integrable_mul_of_memLp (memLp_const 1) hη.memLp)
        ((integrable_mul_of_memLp hpB.memLp hη.memLp).const_mul lam)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have e4 : 0 ≤ ∫ y in B, ⟪flux ν ψ p y, r y⟫ := by linarith
    rw [e1]
    exact neg_nonpos.2 (mul_nonneg hlam.le e4)
  have hm := hloc z ν ω (L / 2) ψ _ _ hν (by positivity) hψ.continuousOn
    (fun y hy y' hy' => hω y (hBQ hy) y' (hBQ hy')) hw hwc hw0 hsub
  have hz0 := hw0 z (Metric.mem_ball_self (by positivity))
  have hI : ∫ x in B, (1 - lam * u x) ^ 2 ≤ ∫ x in openSquare z L, (1 - lam * u x) ^ 2 := by
    have mS : MemLp (fun x => 1 - lam * u x) 2 (volume.restrict (openSquare z (2 * L))) :=
      (memLp_const 1).sub (hp.memLp.const_mul lam)
    exact setIntegral_mono_set (IntegrableOn.mono_set mS.integrable_sq hSS)
      (ae_of_all _ fun x => sq_nonneg _) hBS.eventuallyLE
  calc (1 - lam * u z) ^ 2
      ≤ (C * (1 + ω / ν) / (L / 2) * √(∫ y in B, (1 - lam * u y) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hz0 hm 2
    _ = (C * (1 + ω / ν) / (L / 2)) ^ 2 * ∫ y in B, (1 - lam * u y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    _ ≤ (C * (1 + ω / ν) / (L / 2)) ^ 2 *
          (4 * L ^ 2 * (C' * k ^ 2 * (ν + ω) ^ 2 / (ν * lam * L ^ 2)) ^ k) := by
        gcongr
        exact hI.trans hdec
    _ = _ := by
        rw [mul_div_assoc (C' * (k : ℝ) ^ 2), mul_pow (C' * (k : ℝ) ^ 2)]
        field_simp
        ring

end PlanarASD
