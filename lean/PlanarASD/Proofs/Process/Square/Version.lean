module

public import PlanarASD.Proofs.Process.Square.Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.Floor

/-! # Curves in `L²(U; ℝ²)` and jointly measurable fields

The solution class of §12.1 asks for a jointly
measurable gradient: a curve which is continuous in `L²(U; ℝ²)` has a jointly measurable version,
and a jointly measurable field is a measurable curve. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PlanarASD.SquareSemi

variable {U : Set Plane}

theorem sq_eLpNorm_eq (f : Plane → Plane) (μ : Measure Plane)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero hf
  simpa using this

/-- A curve which is continuous on `(0, ∞)` has a jointly measurable version. -/
theorem exists_version (q : ℝ → KU U) (hq : ContinuousOn q (Ioi 0)) :
    ∃ p : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry p) ∧
      ∀ t, 0 < t → p t =ᵐ[volume.restrict U] q t := by
  set c : ℕ → ℝ → ℝ := fun k t => (⌈(2 : ℝ) ^ k * t⌉ : ℝ) / 2 ^ k with hc
  have hc1 : ∀ k t, t ≤ c k t := fun k t => by
    rw [hc, le_div_iff₀ (by positivity), mul_comm]
    exact Int.le_ceil _
  have hc2 : ∀ k t, c k t ≤ t + (1 / 2) ^ k := fun k t => by
    rw [hc, div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    norm_num
    rw [mul_comm t]
    exact (Int.ceil_lt_add_one _).le
  have H : ∀ j : ℕ, ∃ k : ℕ, ∀ t ∈ Icc ((j : ℝ) + 1)⁻¹ (j + 1),
      dist (q (c k t)) (q t) < (1 / 2) ^ j := by
    intro j
    have hsub : Icc ((j : ℝ) + 1)⁻¹ (j + 2) ⊆ Ioi 0 := fun x hx =>
      lt_of_lt_of_le (by positivity) hx.1
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hq.mono hsub)
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu ((1 / 2) ^ j) (by positivity)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hδ one_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, fun t ht => hd _ ⟨ht.1.trans (hc1 k t), ?_⟩ _ ⟨ht.1, by linarith [ht.2]⟩ ?_⟩
    · have := hc2 k t
      linarith [ht.2, hk.le.trans (min_le_right _ _)]
    · rw [Real.dist_eq, abs_of_nonneg (by linarith [hc1 k t])]
      have := hc2 k t
      linarith [hk.trans_le (min_le_left _ _)]
  choose k hk using H
  set F : ℕ → ℝ × Plane → Plane := fun j z => q (c (k j) z.1) z.2 with hF
  have hFm : ∀ j, StronglyMeasurable (F j) := by
    intro j
    have h0 : Measurable fun w : ℤ × Plane => q ((w.1 : ℝ) / 2 ^ k j) w.2 :=
      measurable_from_prod_countable_right fun n =>
        (Lp.stronglyMeasurable (q ((n : ℝ) / 2 ^ k j))).measurable
    have h1 : Measurable fun z : ℝ × Plane => (⌈(2 : ℝ) ^ k j * z.1⌉, z.2) :=
      (Int.measurable_ceil.comp (measurable_fst.const_mul _)).prodMk measurable_snd
    exact (h0.comp h1).stronglyMeasurable
  have hlim : StronglyMeasurable fun z : ℝ × Plane => limUnder atTop fun j => F j z :=
    StronglyMeasurable.limUnder hFm
  refine ⟨fun t x => limUnder atTop fun j => F j (t, x), hlim, fun t ht => ?_⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, ∀ j, j0 ≤ j → t ∈ Icc ((j : ℝ) + 1)⁻¹ (j + 1) := by
    obtain ⟨j0, hj0⟩ := exists_nat_ge (max t t⁻¹)
    refine ⟨j0, fun j hj => ?_⟩
    have hj' : (j0 : ℝ) ≤ j := by exact_mod_cast hj
    refine ⟨inv_le_of_inv_le₀ ht ?_, ?_⟩
    · linarith [le_max_right t t⁻¹]
    · linarith [le_max_left t t⁻¹]
  have hae : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun i => F (i + j0) (t, x)) atTop (𝓝 (q t x)) := by
    set G : ℕ → Plane → ℝ≥0∞ := fun i x => ‖F (i + j0) (t, x) - q t x‖ₑ ^ (2 : ℝ) with hG
    have hGm : ∀ i, Measurable (G i) := fun i =>
      (((hFm _).comp_measurable measurable_prodMk_left).sub
        (Lp.stronglyMeasurable _)).enorm.pow_const _
    have hGi : ∀ i, ∫⁻ x in U, G i x ≤ (2 : ℝ≥0∞)⁻¹ ^ i := by
      intro i
      have hm : AEStronglyMeasurable (fun x => q (c (k (i + j0)) t) x - q t x)
          (volume.restrict U) :=
        (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
      have e := sq_eLpNorm_eq _ _ hm
      rw [show ∫⁻ x in U, G i x =
        eLpNorm (fun x => q (c (k (i + j0)) t) x - q t x) 2 (volume.restrict U) ^ (2 : ℝ) from
        e.symm]
      have hb : eLpNorm (fun x => q (c (k (i + j0)) t) x - q t x) 2 (volume.restrict U) ≤
          (2 : ℝ≥0∞)⁻¹ ^ i := by
        have h1 : edist (q (c (k (i + j0)) t)) (q t) ≤ (2 : ℝ≥0∞)⁻¹ ^ i := by
          rw [edist_dist]
          have h2 := (hk (i + j0) t (hj0 _ (Nat.le_add_left _ _))).le
          have h3 : ((1 : ℝ) / 2) ^ (i + j0) ≤ (1 / 2) ^ i :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
          refine (ENNReal.ofReal_le_ofReal (h2.trans h3)).trans_eq ?_
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]
        rwa [Lp.edist_def] at h1
      refine (ENNReal.rpow_le_rpow hb zero_le_two).trans ?_
      rw [ENNReal.rpow_two, sq]
      refine mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le ?_)
      exact ENNReal.inv_le_one.2 one_le_two
    have hsum : ∫⁻ x in U, ∑' i, G i x ≠ ⊤ := by
      rw [lintegral_tsum fun i => (hGm i).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hGi)
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum hGm) hsum] with x hx
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have h1 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp h0
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    refine tendsto_iff_edist_tendsto_0.2 (h1.congr fun i => ?_)
    rw [Function.comp, hG, ← ENNReal.rpow_mul, edist_eq_enorm_sub]
    norm_num
  filter_upwards [hae] with x hx
  exact ((tendsto_add_atTop_iff_nat (f := fun j => F j (t, x)) j0).1 hx).limUnder_eq

/-- A jointly measurable field is a measurable curve in `L²(U; ℝ²)`. -/
theorem exists_curve (F : ℝ × Plane → Plane) (hF : StronglyMeasurable F) :
    ∃ κ : ℝ → KU U, StronglyMeasurable κ ∧
      ∀ s, MemLp (fun x => F (s, x)) 2 (volume.restrict U) →
        κ s =ᵐ[volume.restrict U] fun x => F (s, x) := by
  classical
  set μ : Measure Plane := volume.restrict U with hμ
  have hsec : ∀ s, AEStronglyMeasurable (fun x => F (s, x)) μ := fun s =>
    (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  set κ : ℝ → KU U := fun s =>
    if hs : MemLp (fun x => F (s, x)) 2 μ then hs.toLp _ else 0 with hκ
  have hnorm : ∀ g : ℝ × Plane → Plane, StronglyMeasurable g →
      Measurable fun s => eLpNorm (fun x => g (s, x)) 2 μ := by
    intro g hg
    have e : (fun s => eLpNorm (fun x => g (s, x)) 2 μ) =
        fun s => (∫⁻ x, ‖g (s, x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      funext s
      have hs := sq_eLpNorm_eq (fun x => g (s, x)) μ
        (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      rw [← hs, ← ENNReal.rpow_mul]
      norm_num
    rw [e]
    exact (Measurable.lintegral_prod_right' (f := fun w => ‖g w‖ₑ ^ (2 : ℝ))
      (hg.enorm.pow_const _)).pow_const _
  have hS : MeasurableSet {s | MemLp (fun x => F (s, x)) 2 μ} := by
    have e : {s | MemLp (fun x => F (s, x)) 2 μ} =
        {s | eLpNorm (fun x => F (s, x)) 2 μ < ⊤} := rfl
    rw [e]
    exact measurableSet_lt (hnorm F hF) measurable_const
  have hdist : ∀ c : KU U, Measurable fun s => edist (κ s) c := by
    intro c
    have e : (fun s => edist (κ s) c) = fun s =>
        if MemLp (fun x => F (s, x)) 2 μ then eLpNorm (fun x => F (s, x) - c x) 2 μ
        else edist 0 c := by
      funext s
      by_cases hs : MemLp (fun x => F (s, x)) 2 μ
      · rw [ite_eq_left hs, show κ s = hs.toLp _ from dite_eq_left hs, Lp.edist_def]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hs.coeFn_toLp] with x hx
        rw [Pi.sub_apply, hx]
      · rw [ite_eq_right hs, show κ s = 0 from dite_eq_right hs]
    rw [e]
    exact Measurable.ite hS (hnorm (fun w => F w - c w.2)
      (hF.sub ((Lp.stronglyMeasurable c).comp_measurable measurable_snd))) measurable_const
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : MeasurableSpace (KU U) := borel _
  have : BorelSpace (KU U) := ⟨rfl⟩
  have hm : Measurable κ := by
    refine measurable_of_isOpen fun O hO => ?_
    have hr : ∀ y : O, ∃ r : ℝ≥0∞, 0 < r ∧ Metric.eball (y : KU U) r ⊆ O := fun y =>
      EMetric.isOpen_iff.1 hO y y.2
    choose r hr0 hrO using hr
    obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : O => Metric.eball (y : KU U) (r y)) fun _ => Metric.isOpen_eball
    have hO' : O = ⋃ y ∈ T, Metric.eball (y : KU U) (r y) := by
      rw [hTu]
      refine subset_antisymm (fun w hw => ?_) (iUnion_subset hrO)
      exact mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_eball_self (hr0 _)⟩
    rw [hO', preimage_iUnion₂]
    exact MeasurableSet.biUnion hT fun y _ => measurableSet_lt (hdist _) measurable_const
  refine ⟨κ, hm.stronglyMeasurable, fun s hs => ?_⟩
  rw [show κ s = hs.toLp _ from dite_eq_left hs]
  exact hs.coeFn_toLp

end PlanarASD.SquareSemi
