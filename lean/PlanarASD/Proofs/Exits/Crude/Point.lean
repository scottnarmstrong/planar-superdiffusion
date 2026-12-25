module

public import PlanarASD.Defs.Exit
public import PlanarASD.Defs.LocalConstants
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Density.Squares.Equation
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyFixed
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.ExitTransform
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Lemma 13.5 for `F ≤ 0`, the part for one stream: the exit transform in the square `Λ`, the two
ways in which it is compared with exit probabilities, its joint measurability, and the pointwise
bound (13.9) for all starting points. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD.CrudeRing

/-- The integrand of `exitLaplace`. -/
private noncomputable def weight (U : Set Plane) (lam : ℝ) (ω : Path) : ℝ :=
  open scoped Classical in
  if exitTime U ω = ⊤ then 0 else Real.exp (-lam * (exitTime U ω).toReal)

private theorem measurable_weight {U : Set Plane} (hU : IsOpen U) (lam : ℝ) :
    Measurable (weight U lam) := by
  classical
  have h := measurable_exitTime hU
  exact Measurable.ite (h (measurableSet_singleton ⊤)) measurable_const
    (Real.measurable_exp.comp (h.ennreal_toReal.const_mul _))

/-- The exit transform depends measurably on the stream and the starting point, proof of Lemma 13.5.
-/
theorem measurable_exitLaplace_stream (Q : Kernel (C(Plane, ℝ) × Plane) Path) [IsMarkovKernel Q]
    {U : Set Plane} (hU : IsOpen U) (lam : ℝ) :
    Measurable fun p : C(Plane, ℝ) × Plane => exitLaplace (streamLaw Q p.1) U lam p.2 :=
  (StronglyMeasurable.integral_kernel (κ := Q)
    (measurable_weight hU lam).stronglyMeasurable).measurable

/-- `w ≤ 𝐏[τ ≤ T] + e^{-λT}`, proof of Lemma 13.5. -/
theorem exitLaplace_le (P : Kernel Plane Path) [IsMarkovKernel P] {U : Set Plane} (hU : IsOpen U)
    {lam : ℝ} (hlam : 0 ≤ lam) (T : ℝ≥0) (y : Plane) {E : Set Path}
    (hE : {ω | exitTime U ω ≤ T} ⊆ E) :
    ENNReal.ofReal (exitLaplace P U lam y) ≤
      P y E + ENNReal.ofReal (Real.exp (-lam * T)) := by
  set A : Set Path := {ω | exitTime U ω ≤ T} with hA
  have hAm : MeasurableSet A := measurable_exitTime hU measurableSet_Iic
  have h01 : ∀ ω, 0 ≤ weight U lam ω ∧
      weight U lam ω ≤ A.indicator 1 ω + Real.exp (-lam * T) := by
    intro ω
    have hi : (0 : ℝ) ≤ A.indicator 1 ω := indicator_nonneg (fun _ _ => zero_le_one) _
    unfold weight
    split
    · exact ⟨le_rfl, add_nonneg hi (Real.exp_pos _).le⟩
    · rename_i htop
      refine ⟨(Real.exp_pos _).le, ?_⟩
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h, Pi.one_apply]
        have : Real.exp (-lam * (exitTime U ω).toReal) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul]
          exact neg_nonpos.2 (mul_nonneg hlam ENNReal.toReal_nonneg)
        linarith [(Real.exp_pos (-lam * T)).le]
      · have hlt : (T : ℝ≥0∞) < exitTime U ω := not_le.1 h
        have hT : (T : ℝ) ≤ (exitTime U ω).toReal := by
          simpa using ENNReal.toReal_mono htop hlt.le
        rw [indicator_of_notMem h, zero_add, Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hT hlam
  have hint : Integrable (A.indicator (1 : Path → ℝ)) (P y) :=
    (integrable_const (1 : ℝ)).indicator hAm
  have hw : Integrable (weight U lam) (P y) := by
    refine Integrable.of_bound (measurable_weight hU lam).aestronglyMeasurable
      (1 + Real.exp (-lam * T)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]
    refine (h01 ω).2.trans (add_le_add ?_ le_rfl)
    exact indicator_le_self' (fun _ _ => zero_le_one) ω
  have hle : exitLaplace P U lam y ≤ (P y A).toReal + Real.exp (-lam * T) := by
    change ∫ ω, weight U lam ω ∂(P y) ≤ _
    refine (integral_mono hw (hint.add (integrable_const _)) fun ω => (h01 ω).2).trans_eq ?_
    rw [integral_add' hint (integrable_const _), integral_indicator_one hAm, integral_const,
      probReal_univ, one_smul]
    rfl
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.exp_pos _).le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact add_le_add (measure_mono hE) le_rfl

/-- A point of the plane with norm less than half the side lies in the centred square. -/
private theorem mem_openSquare_of_norm {x : Plane} {l : ℝ} (h : ‖x‖ < l / 2) :
    x ∈ openSquare 0 l := by
  intro i
  have h1 := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h1
  rw [PiLp.zero_apply, sub_zero]
  exact h1.trans_lt h

private theorem le_norm_of_notMem_openSquare {x : Plane} {l : ℝ} (h : x ∉ openSquare 0 l) :
    l / 2 ≤ ‖x‖ := by
  by_contra hc
  exact h (mem_openSquare_of_norm (not_le.1 hc))

private theorem norm_lt_of_mem_openSquare {x : Plane} {l : ℝ} (h : x ∈ openSquare 0 l) :
    ‖x‖ < l := by
  have h0 := h 0
  have h1 := h 1
  rw [PiLp.zero_apply, sub_zero] at h0 h1
  have hl : 0 < l := by linarith [abs_nonneg (x 0)]
  refine lt_of_pow_lt_pow_left₀ 2 hl.le ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (x 0), ← sq_abs (x 1)]
  have a := pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have b := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  nlinarith [sq_nonneg l]

/-- A particle that leaves `Λ` has travelled far from a starting point near the centre, proof of
Lemma 13.5. -/
theorem exit_subset_reaches {l ρ : ℝ} {y : Plane} (h : ρ + ‖y‖ ≤ l / 2) (T : ℝ≥0) :
    {ω : Path | exitTime (openSquare 0 l) ω ≤ T} ⊆ reaches y ρ T := by
  intro ω hω
  have h1 := (exitTime_le_iff (InverseAsm.isOpen_openSquare 0 l)).1 hω
  simp only [stays, mem_ofPred_eq, not_forall] at h1
  obtain ⟨s, hs, hout⟩ := h1
  refine ⟨s, hs, ?_⟩
  have h2 := le_norm_of_notMem_openSquare hout
  have h3 := norm_sub_norm_le (ω s) y
  linarith

/-- `{sup |X_s| ≥ l}` implies `τ ≤ T` in the square with side `l`, proof of Lemma 13.5, and (12.7).
-/
theorem reaches_le_exitLaplace (P : Kernel Plane Path) [IsMarkovKernel P] {l : ℝ} {T : ℝ≥0}
    (hT : 0 < T) (y : Plane) :
    P y (reaches 0 l T) ≤
      ENNReal.ofReal (Real.exp 1 * exitLaplace P (openSquare 0 l) (T : ℝ)⁻¹ y) := by
  have hU := InverseAsm.isOpen_openSquare 0 l
  refine (measure_mono ?_).trans (ExitChebyshev.proof P inferInstance _ hU T hT y)
  rintro ω ⟨s, hs, hfar⟩
  refine (exitTime_le_iff hU).2 fun hstay => ?_
  have h1 := norm_lt_of_mem_openSquare (hstay s hs)
  rw [sub_zero] at hfar
  exact absurd hfar (not_le.2 h1)

/-- (13.9) for the exit transform in all disks `B_R(y)` with `|y| ≤ R`, proof of Lemma 13.5: it is
small everywhere in `B_R` if its integral over `B_{2R}` is small. -/
theorem point_bound : ∃ CM : ℝ, 0 < CM ∧ ∀ (ν : ℝ) (ψ : C(Plane, ℝ)) (P : Kernel Plane Path),
    0 < ν → IsDiffusion ν ψ P → ∀ R l lam X : ℝ, 1 ≤ R → 4 * R ≤ l → 0 < lam → 0 ≤ X →
    (∀ x ∈ Metric.ball (0 : Plane) (2 * R), |ψ x| ≤ R / 2) →
    ∫⁻ x in Metric.ball (0 : Plane) (2 * R),
      ENNReal.ofReal (exitLaplace P (openSquare 0 l) lam x) ≤ ENNReal.ofReal X →
    ∀ y : Plane, ‖y‖ ≤ R →
      exitLaplace P (openSquare 0 l) lam y ≤ CM * (1 + 1 / ν) * √X := by
  obtain ⟨CM, hCM0, hCM⟩ := LocalMaximumScaled.proof
  refine ⟨CM, hCM0, fun ν ψ P hν hP R l lam X hR hl hlam hX hψ hint y hy => ?_⟩
  have hl0 : 0 < l := by linarith
  have hΛ := InverseAsm.isOpen_openSquare 0 l
  obtain ⟨hwc, hw01, -, -⟩ := ExitLaplace.proof ν l lam ψ P 0 hν ψ.continuous hP hl0 hlam
  obtain ⟨p, hsol⟩ := ExitEquation.proof ν l lam ψ P 0 hν ψ.continuous hP hl0 hlam
  set w := exitLaplace P (openSquare 0 l) lam with hw
  set D := Metric.ball (0 : Plane) (2 * R) with hD
  set B := Metric.ball y R with hB
  have hDΛ : D ⊆ openSquare 0 l := fun x hx => by
    have : ‖x‖ < 2 * R := by simpa [hD] using hx
    exact mem_openSquare_of_norm (by linarith)
  have hBD : B ⊆ D := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith
  have hBΛ := hBD.trans hDΛ
  have hsolB := InverseAsm.sol_restrict H1Restrict.proof H10Extend.proof hΛ Metric.isOpen_ball
    hBΛ hsol
  have hpt := hCM y ν R R ψ w p hν (by linarith) ψ.continuous.continuousOn
    (fun x hx x' hx' => by
      have h1 := hψ x (hBD hx)
      have h2 := hψ x' (hBD hx')
      have h3 := abs_sub (ψ x) (ψ x')
      linarith)
    hsolB.toIsH1 (hwc.mono hBΛ) (fun x _ => (hw01 x).1) (fun η s hη hη0 => by
      rw [hsolB.eqn η s hη]
      refine integral_nonpos_of_ae (hη0.mono fun x hx => ?_)
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (mul_nonneg hlam.le (hw01 x).1)) hx)
  -- the integral of `w²` over the small disk
  have hwm : AEStronglyMeasurable w (volume.restrict D) :=
    (hwc.mono hDΛ).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hwi : IntegrableOn w D := by
    refine Integrable.of_bound hwm 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw01 x).1]
    exact (hw01 x).2
  have hwD : ∫ x in D, w x ≤ X := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hw01 x).1) hwm]
    exact ENNReal.toReal_le_of_le_ofReal hX hint
  have hsq : ∫ x in B, w x ^ 2 ≤ X := by
    have h1 : ∫ x in B, w x ^ 2 ≤ ∫ x in B, w x := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (hwi.mono_set hBD) (Filter.Eventually.of_forall fun x => ?_)
      change w x ^ 2 ≤ w x
      rw [sq]
      exact mul_le_of_le_one_left (hw01 x).1 (hw01 x).2
    exact h1.trans ((setIntegral_mono_set hwi (Filter.Eventually.of_forall fun x => (hw01 x).1)
      hBD.eventuallySubset).trans hwD)
  have hR0 : 0 < R := by linarith
  have hfac : CM * (1 + R / ν) / R ≤ CM * (1 + 1 / ν) := by
    have e : CM * (1 + R / ν) / R = CM * (1 / R + 1 / ν) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCM0.le
    exact (div_le_one hR0).2 hR
  exact hpt.trans (mul_le_mul hfac (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    (by positivity))

end PlanarASD.CrudeRing
