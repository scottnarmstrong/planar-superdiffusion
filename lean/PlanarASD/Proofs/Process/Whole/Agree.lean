module

public import PlanarASD.Defs.Particle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Sub

/-! # Two killed semigroups with the same resolvent agree at every point

Tool for the proof of Proposition 12.4. Let `A_t ≤ B_t` be kernels, `B` with the semigroup
property and `A` superadditive. If the masses agree for almost every starting point and time, if
`B_t x` is absolutely continuous and `A_s x` has a mass close to one for small `s`, then
`A_t x = B_t x`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD.Whole

/-- The integral of a function with values in `[0,1]` changes at most by the difference of the
masses. -/
theorem lintegral_le_add_sub {μ η : Measure Plane} [IsFiniteMeasure μ] (h : μ ≤ η)
    (hη : η univ ≤ 1) {f : Plane → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂η ≤ ∫⁻ y, f y ∂μ + (1 - μ univ) := by
  have e : η = η - μ + μ := (Measure.sub_add_cancel_of_le h).symm
  have h1 : (η - μ) univ = η univ - μ univ := Measure.sub_apply MeasurableSet.univ h
  calc ∫⁻ y, f y ∂η = ∫⁻ y, f y ∂(η - μ) + ∫⁻ y, f y ∂μ := by
        nth_rw 1 [e]
        exact lintegral_add_measure _ _ _
    _ ≤ (1 - μ univ) + ∫⁻ y, f y ∂μ := by
        gcongr
        calc ∫⁻ y, f y ∂(η - μ) ≤ ∫⁻ _, 1 ∂(η - μ) := lintegral_mono hf
          _ = η univ - μ univ := by rw [lintegral_one, h1]
          _ ≤ _ := tsub_le_tsub_right hη _
    _ = _ := add_comm _ _

theorem agree {U : Set Plane} {A B : ℝ → Plane → Measure Plane}
    (hAB : ∀ t, 0 < t → ∀ x, A t x ≤ B t x) (hB1 : ∀ t, 0 < t → ∀ x, B t x univ ≤ 1)
    (hBU : ∀ t, 0 < t → ∀ x, B t x Uᶜ = 0) (hBac : ∀ t, 0 < t → ∀ x, B t x ≪ volume)
    (hUm : MeasurableSet U)
    (hBadd : ∀ s t, 0 < s → 0 < t → ∀ x, B (s + t) x univ = ∫⁻ y, B t y univ ∂(B s x))
    (hAadd : ∀ s t, 0 < s → 0 < t → ∀ x, ∫⁻ y, A t y univ ∂(A s x) ≤ A (s + t) x univ)
    (hAm : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => A q.1 q.2 univ))
    (hBm : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => B q.1 q.2 univ))
    (hae : ∀ᵐ y ∂(volume.restrict U), ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      A t y univ = B t y univ)
    {x : Plane} (hx : Tendsto (fun s => A s x univ) (𝓝[>] 0) (𝓝 1)) {τ : ℝ} (hτ : 0 < τ) :
    A τ x = B τ x := by
  -- exchange of the null sets
  have hS : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ y ∂(volume.restrict U),
      A t y univ = B t y univ := by
    have h1 : ∀ᵐ y ∂(volume.restrict U), ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => A q.1 q.2 univ) (t, y) =
          (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => B q.1 q.2 univ) (t, y) := by
      filter_upwards [hae] with y hy
      filter_upwards [hy] with t ht
      by_cases h : 0 < t <;> simp [h, ht]
    have h2 := (Measure.ae_ae_comm (p := fun (y : Plane) (t : ℝ) =>
      (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => A q.1 q.2 univ) (t, y) =
        (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => B q.1 q.2 univ) (t, y))
      (measurableSet_eq_fun (hAm.comp measurable_swap) (hBm.comp measurable_swap))).1 h1
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    filter_upwards [ht] with y hy
    have ht0' : 0 < t := ht0
    simpa [ht0'] using hy
  have hfinB : ∀ t, 0 < t → ∀ y, IsFiniteMeasure (B t y) := fun t ht y =>
    ⟨(hB1 t ht y).trans_lt ENNReal.one_lt_top⟩
  have hfinA : ∀ t, 0 < t → ∀ y, IsFiniteMeasure (A t y) := fun t ht y =>
    ⟨((hAB t ht y univ).trans (hB1 t ht y)).trans_lt ENNReal.one_lt_top⟩
  -- the main step
  have key : ∀ s t, 0 < s → 0 < t → (∀ᵐ y ∂(volume.restrict U), A t y univ = B t y univ) →
      B (s + t) x univ ≤ A (s + t) x univ + (1 - A s x univ) := by
    intro s t hs ht h
    have := hfinA s hs x
    have h1 : ∀ᵐ y ∂(B s x), A t y univ = B t y univ := by
      have h2 := (hBac s hs x).ae_le ((ae_restrict_iff' hUm).1 h)
      have h3 : ∀ᵐ y ∂(B s x), y ∈ U := hBU s hs x
      filter_upwards [h2, h3] with y h4 h5 using h4 h5
    calc B (s + t) x univ = ∫⁻ y, A t y univ ∂(B s x) := by
          rw [hBadd s t hs ht x]
          exact lintegral_congr_ae (h1.mono fun y hy => hy.symm)
      _ ≤ ∫⁻ y, A t y univ ∂(A s x) + (1 - A s x univ) :=
          lintegral_le_add_sub (hAB s hs x) (hB1 s hs x) fun y =>
            (hAB t ht y univ).trans (hB1 t ht y)
      _ ≤ _ := by gcongr; exact hAadd s t hs ht x
  -- small times
  have hmass : B τ x univ ≤ A τ x univ := by
    have hlim : Tendsto (fun s => A τ x univ + (1 - A s x univ)) (𝓝[>] 0) (𝓝 (A τ x univ)) := by
      have h1 := (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hx
        (Or.inl ENNReal.one_ne_top)).const_add (A τ x univ)
      simpa using h1
    refine ge_of_tendsto_of_frequently hlim ?_
    have hG : ∀ᵐ s ∂(volume.restrict (Ioo 0 τ)), ∀ᵐ y ∂(volume.restrict U),
        A (τ - s) y univ = B (τ - s) y univ := by
      have mp : MeasurePreserving (fun s : ℝ => τ - s) volume volume :=
        Measure.measurePreserving_sub_left volume τ
      have h1 := mp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioi).1 hS)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h1] with s hs hs'
      exact hs (show 0 < τ - s by linarith [hs'.2])
    rw [frequently_iff]
    intro W hW
    obtain ⟨δ, hδ, hδW⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hW
    have hδ' : (0 : ℝ) < δ := hδ
    have hpos : volume.restrict (Ioo 0 τ) (Ioo 0 (min δ τ)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2
        (Ioo_subset_Ioo_right (min_le_right _ _)), Real.volume_Ioo]
      simp [hδ', hτ]
    obtain ⟨s, hs, hs'⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually hG).exists
    refine ⟨s, hδW ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hsτ : s < τ := hs.2.trans_le (min_le_right _ _)
    have := key s (τ - s) hs.1 (sub_pos.2 hsτ) hs'
    rwa [add_sub_cancel] at this
  have := hfinB τ hτ x
  have := hfinA τ hτ x
  exact Measure.eq_of_le_of_measure_univ_eq (hAB τ hτ x) (le_antisymm (hAB τ hτ x univ) hmass)

end PlanarASD.Whole
