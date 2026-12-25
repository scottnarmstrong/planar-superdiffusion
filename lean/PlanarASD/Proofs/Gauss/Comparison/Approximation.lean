module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import PlanarASD.Proofs.Gauss.Comparison.TwoMeasures

/-! # From finitely many variables to all variables

Tool for `Comparison`, the step "All variables" of the proof of Lemma 6.6. The paper uses a
martingale limit of the densities. We approximate the event by events of finitely many variables;
this needs neither a basis of the whole space nor the density of the whole law. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal symmDiff

namespace PlanarASD.Comparison

/-- If the two bounds hold for events of finitely many variables, they hold for all events. The
law `ν` is compared with `m + m'`, and the event is a null set of `m'`. -/
theorem bounds_of_cylinders {ι : Type*} (ν m m' : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    [IsFiniteMeasure m] [IsFiniteMeasure m'] {M M' : ℝ≥0∞} (hM : M ≠ ∞) (hM' : M' ≠ ∞)
    (h : ∀ U ∈ measurableCylinders fun _ : ι => ℝ, m U ^ 2 ≤ M * ν U ∧
      ν U ≤ (M * m U) ^ (1 / 2 : ℝ) + (M' * m' U) ^ (1 / 2 : ℝ))
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (hB' : m' B = 0) :
    m B ^ 2 ≤ M * ν B ∧ ν B ^ 2 ≤ M * m B := by
  have key : ∀ ε : ℝ≥0∞, 0 < ε → m B ≤ (M * (ν B + ε)) ^ (1 / 2 : ℝ) + ε ∧
      ν B ≤ (M * (m B + ε)) ^ (1 / 2 : ℝ) + (M' * ε) ^ (1 / 2 : ℝ) + ε := by
    intro ε hε
    obtain ⟨U, hU, hUB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := ν + m + m') (C := measurableCylinders fun _ : ι => ℝ) isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      (generateFrom_measurableCylinders (α := fun _ : ι => ℝ)).symm hB hε
    simp only [Measure.add_apply] at hUB
    have d1 : ν (U ∆ B) ≤ ε := le_trans (by rw [add_assoc]; exact le_self_add) hUB.le
    have d2 : m (U ∆ B) ≤ ε := le_trans (le_add_self.trans le_self_add) hUB.le
    have d3 : m' (U ∆ B) ≤ ε := le_trans le_add_self hUB.le
    have a1 : ∀ μ : Measure (ι → ℝ), μ U ≤ μ B + μ (U ∆ B) := fun μ =>
      (measure_mono (by intro x hx; by_cases hb : x ∈ B; exacts [.inl hb, .inr (.inl ⟨hx, hb⟩)])
        ).trans (measure_union_le _ _)
    have a2 : ∀ μ : Measure (ι → ℝ), μ B ≤ μ U + μ (U ∆ B) := fun μ =>
      (measure_mono (by intro x hx; by_cases hb : x ∈ U; exacts [.inl hb, .inr (.inr ⟨hx, hb⟩)])
        ).trans (measure_union_le _ _)
    obtain ⟨h1, h2⟩ := h U hU
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    constructor
    · refine (a2 m).trans (add_le_add ?_ d2)
      have : m U = (m U ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [this]
      refine ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_right ?_ _)) hhalf
      exact (a1 ν).trans (add_le_add le_rfl d1)
    · refine (a2 ν).trans (add_le_add (h2.trans (add_le_add ?_ ?_)) d1)
      · exact ENNReal.rpow_le_rpow (mul_le_mul_right ((a1 m).trans (add_le_add le_rfl d2)) _) hhalf
      · refine ENNReal.rpow_le_rpow (mul_le_mul_right ((a1 m').trans ?_) _) hhalf
        rw [hB', zero_add]; exact d3
  have lim : ∀ x K : ℝ≥0∞, K ≠ ∞ → Tendsto (fun ε : ℝ≥0∞ => (K * (x + ε)) ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 ((K * x) ^ (1 / 2 : ℝ))) := fun x K hK => by
    have hc : Continuous fun ε : ℝ≥0∞ => (K * (x + ε)) ^ (1 / 2 : ℝ) :=
      ENNReal.continuous_rpow_const.comp
        ((ENNReal.continuous_const_mul hK).comp (continuous_const.add continuous_id))
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lid : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ev : ∀ᶠ ε : ℝ≥0∞ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have l0 := lim 0 M' hM'
  simp only [zero_add, mul_zero] at l0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at l0
  have r1 : m B ≤ (M * ν B) ^ (1 / 2 : ℝ) := by
    have := (lim (ν B) M hM).add lid
    rw [add_zero] at this
    exact ge_of_tendsto this (ev.mono fun ε hε => (key ε hε).1)
  have r2 : ν B ≤ (M * m B) ^ (1 / 2 : ℝ) := by
    have := ((lim (m B) M hM).add l0).add lid
    rw [add_zero, add_zero] at this
    exact ge_of_tendsto this (ev.mono fun ε hε => (key ε hε).2)
  constructor
  · calc _ ≤ ((M * ν B) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = _ := rpow_half_sq _
  · calc _ ≤ ((M * m B) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = _ := rpow_half_sq _

end PlanarASD.Comparison
