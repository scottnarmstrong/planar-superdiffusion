module

public import PlanarASD.Statements.Background.Process.DensityAndExit
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.KilledResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Laplace transform of the exit time

Proofs of `ExitLaplace.Stmt` ((12.6), §12.1, Proposition 12.4) and `ExitChebyshev.Stmt`
((12.7)).
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace Gradient

namespace PlanarASD

namespace Process

variable {P : Kernel Plane Path} {U : Set Plane} {lam : ℝ} {x : Plane}

/-- `e^{-λ τ_U}`, with the value `0` if the path never leaves `U`. -/
private noncomputable def exitWeight (U : Set Plane) (lam : ℝ) (ω : Path) : ℝ :=
  open scoped Classical in
  if exitTime U ω = ⊤ then 0 else Real.exp (-lam * (exitTime U ω).toReal)

private theorem exitLaplace_eq (P : Kernel Plane Path) :
    exitLaplace P U lam x = ∫ ω, exitWeight U lam ω ∂(P x) := rfl

private theorem measurable_exitWeight (hU : IsOpen U) : Measurable (exitWeight U lam) := by
  classical
  have h := measurable_exitTime hU
  exact Measurable.ite (h (measurableSet_singleton ⊤)) measurable_const
    (Real.measurable_exp.comp (h.ennreal_toReal.const_mul _))

private theorem exitWeight_nonneg (ω : Path) : 0 ≤ exitWeight U lam ω := by
  unfold exitWeight
  split
  exacts [le_rfl, (Real.exp_pos _).le]

private theorem exitWeight_le_one (hlam : 0 ≤ lam) (ω : Path) : exitWeight U lam ω ≤ 1 := by
  unfold exitWeight
  split
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg hlam ENNReal.toReal_nonneg)

private theorem integrable_exitWeight [IsFiniteKernel P] (hU : IsOpen U) (hlam : 0 ≤ lam) :
    Integrable (exitWeight U lam) (P x) :=
  Integrable.of_bound (measurable_exitWeight hU).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (exitWeight_nonneg ω)]
      exact exitWeight_le_one hlam ω)

/-- `∫₀^∞ e^{-λt} 1_{t < τ} dt = (1 - e^{-λτ}) / λ`. -/
private theorem integral_exp_stays (hU : IsOpen U) (hlam : 0 < lam) (ω : Path) :
    ∫ t in Ioi (0 : ℝ), (stays U t.toNNReal).indicator (fun _ => Real.exp (-lam * t)) ω =
      (1 - exitWeight U lam ω) / lam := by
  have h : ∀ t : ℝ, 0 < t → (ω ∈ stays U t.toNNReal ↔ ENNReal.ofReal t < exitTime U ω) :=
    fun t _ => (lt_exitTime_iff hU).symm
  unfold exitWeight
  split
  · rename_i htop
    rw [sub_zero, setIntegral_congr_fun measurableSet_Ioi (g := fun t => Real.exp (-lam * t))
      fun t ht => indicator_of_mem ((h t ht).2 (htop ▸ ENNReal.ofReal_lt_top)) _,
      integral_exp_mul_Ioi (neg_lt_zero.2 hlam), mul_zero, Real.exp_zero, neg_div_neg_eq]
  · rename_i htop
    set T := (exitTime U ω).toReal with hT
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hτ : exitTime U ω = ENNReal.ofReal T := (ENNReal.ofReal_toReal htop).symm
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        (stays U t.toNNReal).indicator (fun _ => Real.exp (-lam * t)) ω =
        (Iio T).indicator (fun t => Real.exp (-lam * t)) t := by
      intro t ht
      have h2 : ω ∈ stays U t.toNNReal ↔ t ∈ Iio T := by
        rw [h t ht, hτ, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht), mem_Iio]
      by_cases h3 : t ∈ Iio T
      · rw [indicator_of_mem (h2.2 h3), indicator_of_mem h3]
      · rw [indicator_of_notMem (mt h2.1 h3), indicator_of_notMem h3]
    rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT0,
      intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) (neg_ne_zero.2 hlam.ne'),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
    ring

private theorem killedResolvent_one [IsMarkovKernel P] (hU : IsOpen U) (hlam : 0 < lam)
    (x : Plane) : lam * killedResolvent P U lam (fun _ => 1) x = 1 - exitLaplace P U lam x := by
  set F : ℝ → Path → ℝ := fun t ω =>
    (stays U t.toNNReal).indicator (fun _ => Real.exp (-lam * t)) ω with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Function.uncurry F = {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal}.indicator
        (fun q => Real.exp (-lam * q.1)) := rfl
    rw [h1]
    exact (Real.measurable_exp.comp (measurable_fst.const_mul _)).indicator
      (measurableSet_stays_time hU)
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (P x)) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul hlam).comp_fst (P x))
      hFm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    change ‖(stays U q.1.toNNReal).indicator (fun _ => Real.exp (-lam * q.1)) q.2‖ ≤
      Real.exp (-lam * q.1)
    by_cases hq : q.2 ∈ stays U q.1.toNNReal
    · rw [indicator_of_mem hq, Real.norm_eq_abs, Real.abs_exp]
    · rw [indicator_of_notMem hq, norm_zero]
      exact (Real.exp_pos _).le
  have h1 : killedResolvent P U lam (fun _ => 1) x = ∫ t in Ioi (0 : ℝ), ∫ ω, F t ω ∂(P x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    change Real.exp (-lam * t) * ∫ _ in stays U t.toNNReal, (1 : ℝ) ∂(P x) = ∫ ω, F t ω ∂(P x)
    rw [hF]
    simp only
    rw [integral_indicator_const _ (measurableSet_stays hU _), setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  rw [h1, integral_integral_swap hFi]
  simp only [hF, integral_exp_stays hU hlam]
  rw [integral_div, integral_sub (integrable_const _) (integrable_exitWeight hU hlam.le),
    integral_const, probReal_univ, one_smul, mul_div_cancel₀ _ hlam.ne', exitLaplace_eq]

end Process

open Process

/-- The Laplace transform of the exit time, (12.6), §12.1. -/
theorem ExitLaplace.proof : ExitLaplace.Stmt := by
  intro ν l lam ψ P z _ _ hP hl hlam
  have := hP.isMarkovKernel
  set U := openSquare z l with hUdef
  have hU : IsOpen U := Spaces.isOpen_openSquare z l
  have hw : ∀ x, exitLaplace P U lam x = 1 - lam * killedResolvent P U lam (fun _ => 1) x := by
    intro x
    rw [killedResolvent_one hU hlam, sub_sub_cancel]
  obtain ⟨hcont, p, hp, heq⟩ := hP.generator z l hl lam hlam (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  have h1w : (fun x => 1 - exitLaplace P U lam x) =
      fun x => lam * killedResolvent P U lam (fun _ => 1) x := by
    funext x
    rw [hw, sub_sub_cancel]
  refine ⟨?_, fun x => ⟨?_, ?_⟩, hw, ?_⟩
  · refine (continuousOn_const.sub (continuousOn_const.mul hcont)).congr fun x _ => hw x
  · exact integral_nonneg fun ω => exitWeight_nonneg (U := U) (lam := lam) ω
  · have h := integral_mono (integrable_exitWeight (P := P) (x := x) hU hlam.le)
      (integrable_const (1 : ℝ)) fun ω => exitWeight_le_one hlam.le ω
    rwa [integral_const, probReal_univ, one_smul] at h
  · rw [h1w]
    refine ⟨fun x => lam • p x, Resolvent.isH10_const_mul hp lam, fun φ hφ => ?_⟩
    have h := congrArg (fun a => lam * a) (heq φ hφ)
    have hflux : ∀ y, flux ν ψ (fun x => lam • p x) y = lam • flux ν ψ p y := by
      intro y
      have hrot : rot (lam • p y) = lam • rot (p y) := by
        ext i
        fin_cases i <;> simp [rot]
      simp only [flux, hrot, smul_add, smul_comm lam]
    simp only [hflux, real_inner_smul_left, integral_const_mul, mul_assoc, one_mul] at h ⊢
    rw [mul_add] at h
    exact h

/-- The bound (12.7) of `𝐏^x[τ_U ≤ t]` by the Laplace transform, §12.1. -/
theorem ExitChebyshev.proof : ExitChebyshev.Stmt := by
  intro P hP U hU t ht x
  have := hP
  have hlam : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.2 t.coe_nonneg
  set S : Set Path := {ω | exitTime U ω ≤ t} with hS
  have hSm : MeasurableSet S := measurable_exitTime hU measurableSet_Iic
  have hge : ∀ ω ∈ S, Real.exp (-1) ≤ exitWeight U (t : ℝ)⁻¹ ω := by
    intro ω hω
    have htop : exitTime U ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hω
    have h1 : (exitTime U ω).toReal ≤ t := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hω
    unfold exitWeight
    rw [ite_eq_right htop, Real.exp_le_exp, neg_mul, neg_le_neg_iff,
      inv_mul_le_iff₀ (NNReal.coe_pos.2 ht), mul_one]
    exact h1
  have hint := integrable_exitWeight (P := P) (x := x) hU hlam
  have h2 : Real.exp (-1) * (P x).real S ≤ exitLaplace P U (t : ℝ)⁻¹ x := by
    have h3 : ∫ _ in S, Real.exp (-1) ∂(P x) ≤ ∫ ω in S, exitWeight U (t : ℝ)⁻¹ ω ∂(P x) :=
      setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hSm hge
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h3
    exact h3.trans (setIntegral_le_integral hint (Eventually.of_forall exitWeight_nonneg))
  have h4 : (P x).real S ≤ Real.exp 1 * exitLaplace P U (t : ℝ)⁻¹ x := by
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
  rw [← ofReal_measureReal (measure_ne_top (P x) S)]
  exact ENNReal.ofReal_le_ofReal h4

end PlanarASD
