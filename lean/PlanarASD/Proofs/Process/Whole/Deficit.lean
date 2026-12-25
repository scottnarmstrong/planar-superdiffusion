module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.Process.Whole.SquareResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The lost mass at the centre of a square

The analytic form of the proof of Lemma 12.3. The mass that the kernel of the square with
centre `x` loses until the time `h` is at most a high power of `h / L²`, with explicit dependence
on the oscillation of the stream. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

namespace IsSquareKernel

variable {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane} {K : ℝ → Kernel Plane Plane}

/-- The mass decreases in time. -/
theorem mass_anti (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (h : IsSquareKernel ν ψ (openSquare z l) K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : Plane) :
    K t x univ ≤ K s x univ := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have e : t = s + (t - s) := by ring
  rw [e, h.add H hν hψ hs (sub_pos.2 hlt), Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  refine (lintegral_mono fun y => h.le_one _ y).trans ?_
  simp

theorem mass_real_le_one (h : IsSquareKernel ν ψ (openSquare z l) K) (t : ℝ) (x : Plane) :
    (K t x univ).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.le_one t x)

end IsSquareKernel

/-- The bound of the lost mass (proof of Lemma 12.3) for the kernel of the square with centre
`x`. -/
theorem centre_deficit (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) {j : ℕ} (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν ω L h : ℝ) (ψ : Plane → ℝ) (x : Plane) (K : ℝ → Kernel Plane Plane),
      0 < ν → 0 < L → 0 < h → Continuous ψ →
      (∀ y ∈ openSquare x (2 * L), ∀ y' ∈ openSquare x (2 * L), |ψ y - ψ y'| ≤ ω) →
      IsSquareKernel ν ψ (openSquare x (2 * L)) K →
      1 - (K h x univ).toReal ≤ C * (1 + ω / ν) * ((ν + ω) ^ 2 * h / (ν * L ^ 2)) ^ j := by
  obtain ⟨A, hA, hE⟩ := hE (2 * j) (by omega)
  refine ⟨Real.exp 1 * √A, by positivity, fun ν ω L h ψ x K hν hL hh hψ hω hK => ?_⟩
  have hx : x ∈ openSquare x (2 * L) := fun i => by simpa using hL
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω x hx x hx)
  have hlam : 0 < h⁻¹ := inv_pos.2 hh
  have h1 := hE ν ω h⁻¹ L ψ (lap K h⁻¹ fun _ => 1) x hν hlam hL hψ hω
    (hK.continuousOn_lap hlam (BM.const 1))
    (hK.solution_lap H hν hψ (by positivity) hlam (BM.const 1))
  set d : ℝ := 1 - (K h x univ).toReal with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 (hK.mass_real_le_one h x)
  -- the lost mass is seen by the Laplace transform
  have h2 : h⁻¹ * lap K h⁻¹ (fun _ => 1) x ≤ 1 - Real.exp (-1) * d := by
    have i1 : IntegrableOn (fun t : ℝ => Real.exp (-h⁻¹ * t)) (Ioi 0) := by
      have := integrable_exp hlam 1
      simp only [mul_one] at this
      exact this
    have i2 : Integrable ((Ioi h).indicator fun t : ℝ => Real.exp (-h⁻¹ * t) * d)
        (volume.restrict (Ioi 0)) :=
      (i1.mul_const d).indicator measurableSet_Ioi
    have e1 : ∫ t in Ioi (0 : ℝ), Real.exp (-h⁻¹ * t) = h := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp
    have e2 : ∫ t in Ioi (0 : ℝ), (Ioi h).indicator (fun t => Real.exp (-h⁻¹ * t) * d) t =
        h * (Real.exp (-1) * d) := by
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hh.le),
        integral_mul_const, integral_exp_mul_Ioi (by linarith) h]
      have : -h⁻¹ * h = -1 := by field_simp
      rw [this]
      field_simp
    have h3 : lap K h⁻¹ (fun _ => 1) x ≤ h - h * (Real.exp (-1) * d) := by
      rw [← e2]
      nth_rw 2 [← e1]
      rw [← integral_sub i1 i2]
      refine integral_mono_ae (hK.integrable_lap hlam (BM.const 1) x) (i1.sub i2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hp := Real.exp_pos (-h⁻¹ * t)
      have em : ∫ _, (1 : ℝ) ∂(K t x) = (K t x univ).toReal := by simp [measureReal_def]
      simp only [em]
      by_cases hth : h < t
      · rw [indicator_of_mem (show t ∈ Ioi h from hth), ← mul_one_sub]
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        have := hK.isFiniteMeasure h x
        have h4 := ENNReal.toReal_mono (measure_ne_top (K h x) univ)
          (hK.mass_anti H hν hψ hh hth.le x)
        rw [hd]
        linarith
      · rw [indicator_of_notMem (show t ∉ Ioi h from hth), sub_zero]
        exact mul_le_of_le_one_right hp.le (hK.mass_real_le_one t x)
    calc h⁻¹ * lap K h⁻¹ (fun _ => 1) x ≤ h⁻¹ * (h - h * (Real.exp (-1) * d)) := by gcongr
      _ = _ := by field_simp
  set B : ℝ := (1 + ω / ν) * ((ν + ω) ^ 2 * h / (ν * L ^ 2)) ^ j with hB
  have hB0 : 0 ≤ B := by positivity
  have h3 : (1 - h⁻¹ * lap K h⁻¹ (fun _ => 1) x) ^ 2 ≤ (√A * B) ^ 2 := by
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hA.le, hB, mul_pow, ← pow_mul, mul_comm j 2]
    have : (ν + ω) ^ 2 / (ν * h⁻¹ * L ^ 2) = (ν + ω) ^ 2 * h / (ν * L ^ 2) := by field_simp
    rw [this]
    ring
  have h4 := (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have h5 : Real.exp (-1) * d ≤ √A * B := by linarith
  calc d = Real.exp 1 * (Real.exp (-1) * d) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp 1 * (√A * B) := by gcongr
    _ = _ := by rw [hB]; ring

end PlanarASD.Whole
