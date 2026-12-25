module

public import PlanarASD.Defs.Motion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Prod

/-! The moments of Theorem C, §3.4, for one family of laws: the bounds (3.12) and (3.13)
give the four quantities (1.15). -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

theorem tendsto_nnreal_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- Constants are absorbed by a small power of `t`. -/
theorem eventually_mul_rpow_le (c e e' : ℝ) (h : e < e') :
    ∀ᶠ t : ℝ≥0 in atTop, c * (t : ℝ) ^ e ≤ (t : ℝ) ^ e' := by
  filter_upwards [(tendsto_nnreal_rpow (sub_pos.2 h)).eventually_ge_atTop c, eventually_gt_atTop 0]
    with t h1 h0
  have h0 : (0 : ℝ) < t := h0
  calc c * (t : ℝ) ^ e ≤ (t : ℝ) ^ (e' - e) * (t : ℝ) ^ e := by gcongr
    _ = (t : ℝ) ^ e' := by rw [← Real.rpow_add h0]; congr 1; ring

/-- If `|f| ≤ a` has probability at most one half, then `E[|f|^p]^{1/p} ≥ 2^{-1/p} a`. -/
theorem le_eLpNorm_of_measure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Plane} (hf : Measurable f) {p : ℝ} (hp : 0 < p) {a : ℝ}
    (ha : 0 ≤ a) (h : μ {x | ‖f x‖ ≤ a} ≤ 2⁻¹) :
    ENNReal.ofReal ((2⁻¹ : ℝ) ^ (1 / p) * a) ≤ eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have h1 := mul_meas_ge_le_pow_eLpNorm' μ hp0 ENNReal.ofReal_ne_top (ENNReal.ofReal a)
    (f := f)
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have hm : MeasurableSet {x | ‖f x‖ ≤ a} := measurableSet_le hf.norm measurable_const
  have h2 : (2⁻¹ : ℝ≥0∞) ≤ μ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} := by
    have h3 : (2⁻¹ : ℝ≥0∞) ≤ μ {x | ‖f x‖ ≤ a}ᶜ := by
      rw [prob_compl_eq_one_sub hm, ← ENNReal.one_sub_inv_two]
      gcongr
    refine h3.trans (measure_mono fun x hx => ?_)
    have hx : ¬ ‖f x‖ ≤ a := hx
    change ENNReal.ofReal a ≤ ‖f x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (not_le.1 hx).le
  have h4 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (1 / p) * a) ^ p ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    refine le_trans ?_ h1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow (by positivity) ha,
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp.ne', Real.rpow_one,
      ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg ha hp.le, mul_comm]
    gcongr
    rw [ENNReal.ofReal_inv_of_pos two_pos]
    simpa using h2
  exact (ENNReal.rpow_le_rpow_iff hp).1 h4

theorem measurable_path_eval (t : ℝ≥0) : Measurable fun ω : Path => ω t :=
  ContinuousMap.measurable_eval t

theorem bddAbove_path (ω : Path) (t : ℝ≥0) : BddAbove (range fun s : Iic t => ‖ω s‖) := by
  have : IsCompact ((fun s => ‖ω s‖) '' Iic t) := by
    rw [← Icc_bot]
    exact isCompact_Icc.image (by fun_prop)
  refine this.bddAbove.mono ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨s, s.2, rfl⟩

/-- The running maximum is measurable. -/
theorem measurable_runningMax (t : ℝ≥0) : Measurable fun ω : Path => ⨆ s : Iic t, ‖ω s‖ := by
  have : CompactSpace (Iic t : Set ℝ≥0) := by
    rw [← isCompact_iff_compactSpace, ← Icc_bot]; exact isCompact_Icc
  have h : (fun ω : Path => ⨆ s : Iic t, ‖ω s‖) = fun ω : Path => ‖ω.restrict (Iic t)‖ := by
    funext ω; rw [ContinuousMap.norm_eq_iSup_norm]; rfl
  rw [h]
  exact (continuous_norm.comp (ContinuousMap.continuous_restrict (Iic t))).measurable

theorem displacement_le_maximal (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) :
    displacement P p t ≤ maximal P p t :=
  eLpNorm_mono_real (measurable_path_eval t).aestronglyMeasurable fun ω =>
    le_ciSup (bddAbove_path ω t) ⟨t, le_rfl⟩

theorem spread_le_displacement (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) :
    spread P p t ≤ displacement P p t :=
  (iInf_le _ 0).trans (by simp [displacement])

theorem separation_le (P : Kernel Plane Path) [IsMarkovKernel P] {p : ℝ} (t : ℝ≥0) :
    separation P p t ≤ 2 * displacement P (max p 1) t := by
  have hm := measurable_path_eval t
  have h1 : AEStronglyMeasurable (fun q : Path × Path => q.1 t) ((P 0).prod (P 0)) :=
    (hm.comp measurable_fst).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun q : Path × Path => q.2 t) ((P 0).prod (P 0)) :=
    (hm.comp measurable_snd).aestronglyMeasurable
  have e1 : eLpNorm (fun q : Path × Path => q.1 t) (ENNReal.ofReal (max p 1)) ((P 0).prod (P 0)) =
      displacement P (max p 1) t :=
    eLpNorm_comp_measurePreserving (g := fun ω : Path => ω t) hm.aestronglyMeasurable
      measurePreserving_fst
  have e2 : eLpNorm (fun q : Path × Path => q.2 t) (ENNReal.ofReal (max p 1)) ((P 0).prod (P 0)) =
      displacement P (max p 1) t :=
    eLpNorm_comp_measurePreserving (g := fun ω : Path => ω t) hm.aestronglyMeasurable
      measurePreserving_snd
  calc separation P p t
      ≤ eLpNorm (fun q : Path × Path => q.1 t - q.2 t) (ENNReal.ofReal (max p 1))
          ((P 0).prod (P 0)) :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ ≤ _ := eLpNorm_sub_le (by simp)
    _ = 2 * displacement P (max p 1) t := by rw [e1, e2, two_mul]

/-- **The moments in Theorem C**, §3.4, for one family of laws, with `β = 1/z`. -/
theorem quenched_moments {P : Kernel Plane Path} [IsMarkovKernel P] {β : ℝ}
    (hup : ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∀ᶠ t : ℝ≥0 in atTop,
      maximal P p t ≤ ENNReal.ofReal ((t : ℝ) ^ (β + ε)))
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane,
      P 0 {x | ‖x t - y‖ ≤ (t : ℝ) ^ (β - ε)} ≤ ENNReal.ofReal ((t : ℝ) ^ (-κ)))
    {p : ℝ} (hp : 0 < p) :
    IsPowerAt β (displacement P p) ∧ IsPowerAt β (spread P p) ∧
      IsPowerAt β (separation P p) ∧ IsPowerAt β (maximal P p) := by
  have low : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal ((t : ℝ) ^ (β - ε)) ≤ spread P p t ∧
      ENNReal.ofReal ((t : ℝ) ^ (β - ε)) ≤ separation P p t := by
    intro ε hε
    obtain ⟨κ, hκ, h⟩ := hlow (ε / 2) (by positivity)
    have hk : ∀ᶠ t : ℝ≥0 in atTop, 2 * (t : ℝ) ^ (-κ) ≤ (t : ℝ) ^ (0 : ℝ) :=
      eventually_mul_rpow_le 2 _ _ (by linarith)
    filter_upwards [h, hk, eventually_mul_rpow_le (((2⁻¹ : ℝ) ^ (1 / p))⁻¹) (β - ε) (β - ε / 2)
      (by linarith)] with t h1 h2 h3
    rw [inv_mul_le_iff₀ (by positivity)] at h3
    have h1 : ∀ y : Plane, P 0 {x | ‖x t - y‖ ≤ (t : ℝ) ^ (β - ε / 2)} ≤ 2⁻¹ := fun y => by
      refine (h1 y).trans ?_
      rw [Real.rpow_zero] at h2
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hm := measurable_path_eval t
    refine ⟨le_iInf fun y => (ENNReal.ofReal_le_ofReal h3).trans ?_,
      (ENNReal.ofReal_le_ofReal h3).trans ?_⟩
    · exact le_eLpNorm_of_measure_le (hm.sub_const y) hp (by positivity) (h1 y)
    · have hs : Measurable fun q : Path × Path => q.1 t - q.2 t :=
        (hm.comp measurable_fst).sub (hm.comp measurable_snd)
      refine le_eLpNorm_of_measure_le hs hp (by positivity) ?_
      rw [Measure.prod_apply_symm (measurableSet_le hs.norm measurable_const)]
      calc _ ≤ ∫⁻ _ : Path, (2⁻¹ : ℝ≥0∞) ∂(P 0) := lintegral_mono fun x' => h1 (x' t)
        _ = 2⁻¹ := by simp
  have up : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      maximal P p t ≤ ENNReal.ofReal ((t : ℝ) ^ (β + ε)) ∧
      separation P p t ≤ ENNReal.ofReal ((t : ℝ) ^ (β + ε)) := by
    intro ε hε
    filter_upwards [hup ε hε p hp, hup (ε / 2) (by positivity) (max p 1) (by positivity),
      eventually_mul_rpow_le 2 (β + ε / 2) (β + ε) (by linarith)] with t h1 h2 h3
    refine ⟨h1, (separation_le P t).trans ?_⟩
    calc 2 * displacement P (max p 1) t ≤ 2 * ENNReal.ofReal ((t : ℝ) ^ (β + ε / 2)) := by
          gcongr
          exact (displacement_le_maximal _ _ _).trans h2
      _ = ENNReal.ofReal (2 * (t : ℝ) ^ (β + ε / 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h3
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩ <;>
    filter_upwards [low ε hε, up ε hε] with t h1 h2
  · exact ⟨h1.1.trans (spread_le_displacement _ _ _), (displacement_le_maximal _ _ _).trans h2.1⟩
  · exact ⟨h1.1, (spread_le_displacement _ _ _).trans ((displacement_le_maximal _ _ _).trans h2.1)⟩
  · exact ⟨h1.2, h2.2⟩
  · exact ⟨h1.1.trans ((spread_le_displacement _ _ _).trans (displacement_le_maximal _ _ _)), h2.1⟩

end PlanarASD
