module

public import PlanarASD.Proofs.PDE.Spaces.Cutoff
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PlanarASD.Bridge.Square

/-! The positive part in `H¹(U)` and in `H¹₀(U)` (used in §12.1 and for the maximum
principle `WeakMaximum.Stmt`). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

open Spaces

/-- The positive part of an `H¹` function of an open set is in `H¹`, with the gradient `p` where
`u > 0` and `0` elsewhere. -/
theorem IsH1.posPart {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 U u p) : IsH1 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p) := by
  have hm : NullMeasurableSet {x | 0 < u x} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const h.memLp.aemeasurable
  have hu : MemLp (fun x => max (u x) 0) 2 (volume.restrict U) := by
    refine h.memLp.of_le
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        h.memLp.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hp : MemLp ({x | 0 < u x}.indicator p) 2 (volume.restrict U) :=
    h.gradMemLp.of_le (h.gradMemLp.aestronglyMeasurable.indicator₀ hm)
      (Eventually.of_forall fun x => norm_indicator_le_norm_self p x)
  refine ⟨hu, hp, fun φ hφ i => ?_⟩
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTest_one_nhds hφ.compact hU hφ.support
  obtain ⟨R, -, hRsub⟩ := exists_subset_openSquare hθ.compact.isBounded
  set B := openSquare 0 R with hB
  have hφB : IsTest B φ := by
    refine ⟨hφ.contDiff, hφ.compact, fun x hx => hRsub (subset_tsupport θ ?_)⟩
    have h1 : θ x = 1 := (hθ1 x hx).self_of_nhds
    simp [h1]
  have hw := h.mul_smooth (hθ.mono (subset_univ _))
  have hw0 : ∀ x ∉ tsupport θ, θ x * u x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hr0 : ∀ x ∉ tsupport θ, θ x • p x + u x • ∇ θ x = 0 := fun x hx => by
    have h0 : ∇ θ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, map_zero]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, h0, smul_zero, add_zero]
  have hw' := hw.indicator_of_compact hU hθ.compact hθ.support hw0 hr0 B
  have key := (Bridge.isH1_max_openSquare hw').weakGrad φ hφB i
  have one : ∀ x ∈ tsupport φ, U.indicator (fun x => θ x * u x) x = u x ∧
      U.indicator (fun x => θ x • p x + u x • ∇ θ x) x = p x := fun x hx => by
    have hxU := hφ.support hx
    have h1 : θ x = 1 := (hθ1 x hx).self_of_nhds
    have h0 : ∇ θ x = 0 := by
      rw [gradient, (hθ1 x hx).fderiv_eq, fderiv_const_apply, map_zero]
    simp [hxU, h1, h0]
  have reduce : ∀ f g : Plane → ℝ, (∀ x ∉ tsupport φ, f x = 0) → (∀ x ∉ tsupport φ, g x = 0) →
      (∀ x ∈ tsupport φ, f x = g x) → ∫ x in B, f x = ∫ x in U, g x := fun f g hf hg hfg => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hf x fun h => hx (hφB.support h),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hφ.support h)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · exact hfg x hx
    · rw [hf x hx, hg x hx]
  have hd : ∀ x ∉ tsupport φ, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]; rfl
  refine (reduce _ (fun x => max (u x) 0 * fderiv ℝ φ x (EuclideanSpace.single i 1))
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_).symm.trans (key.trans (congrArg Neg.neg
      (reduce _ (fun x => ({x | 0 < u x}.indicator p x) i * φ x) (fun x hx => ?_) (fun x hx => ?_)
        fun x hx => ?_)))
  · rw [hd x hx, mul_zero]
  · rw [hd x hx, mul_zero]
  · rw [(one x hx).1]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · have e : {x | 0 < U.indicator (fun x => θ x * u x) x}.indicator
        (U.indicator fun x => θ x • p x + u x • ∇ θ x) x = {x | 0 < u x}.indicator p x := by
      simp only [indicator_apply (s := {x | 0 < U.indicator (fun x => θ x * u x) x}),
        indicator_apply (s := {x | 0 < u x}), mem_ofPred_eq, (one x hx).1, (one x hx).2]
    rw [e]

/-- The gradient of an `H¹` function vanishes almost everywhere on its zero set. -/
theorem IsH1.grad_eq_zero_of_eq_zero {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U u p) : ∀ᵐ x ∂volume.restrict U, u x = 0 → p x = 0 := by
  have h1 := (h.posPart hU).sub (h.neg.posPart hU)
  have e : ((fun x => max (u x) 0) - fun x => max ((-u) x) 0) = u := by
    funext x
    rcases le_total (u x) 0 with hx | hx
    · simp [hx]
    · simp [hx]
  rw [e] at h1
  filter_upwards [h.grad_unique hU h1] with x hx h0
  rw [hx]
  simp [h0]

/-- The positive part of an `H¹₀` function of an open set is in `H¹₀`. -/
theorem IsH10.posPart {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 U u p) : IsH10 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  have hlim := h.toIsH1.posPart hU
  have hz := h.toIsH1.grad_eq_zero_of_eq_zero hU
  have hmeas : TendstoInMeasure (volume.restrict U) φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hH1 : ∀ n, IsH1 U (fun x => max (φ n x) 0) ({x | 0 < φ n x}.indicator (∇ (φ n))) :=
    fun n => ((hφ n).isH1 U Subset.rfl).posPart hU
  have hH10 : ∀ n, IsH10 U (fun x => max (φ n x) 0) ({x | 0 < φ n x}.indicator (∇ (φ n))) := by
    intro n
    refine IsH1.isH10_of_compact hU (hφ n).compact (hφ n).support (hH1 n) (fun x hx => ?_)
      fun x hx => ?_
    · rw [image_eq_zero_of_notMem_tsupport hx, max_self]
    · exact indicator_of_notMem (by simp [image_eq_zero_of_notMem_tsupport hx]) _
  refine IsH10.of_tendsto (fun n => hH10 (ns n)) hlim.memLp hlim.gradMemLp ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.comp hns.tendsto_atTop) (fun _ => zero_le) fun n => ?_
    refine eLpNorm_mono ((hH1 (ns n)).memLp.sub hlim.memLp).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ _
  · set a : ℕ → Plane → Plane := fun n =>
      {x | 0 < φ (ns n) x}.indicator fun x => ∇ (φ (ns n)) x - p x with ha
    set b : ℕ → Plane → Plane := fun n x =>
      {x | 0 < φ (ns n) x}.indicator p x - {x | 0 < u x}.indicator p x with hb
    have hmφ : ∀ n, MeasurableSet {x | 0 < φ (ns n) x} := fun n =>
      (isOpen_lt continuous_const (hφ (ns n)).continuous).measurableSet
    have ham : ∀ n, AEStronglyMeasurable (a n) (volume.restrict U) := fun n =>
      (((hφ (ns n)).memLp_gradient 2 _).aestronglyMeasurable.sub
        h.gradMemLp.aestronglyMeasurable).indicator (hmφ n)
    have hbm : ∀ n, AEStronglyMeasurable (b n) (volume.restrict U) := fun n =>
      (h.gradMemLp.aestronglyMeasurable.indicator (hmφ n)).sub hlim.gradMemLp.aestronglyMeasurable
    have ta : Tendsto (fun n => eLpNorm (a n) 2 (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.comp hns.tendsto_atTop)
        (fun _ => zero_le) fun n => eLpNorm_mono (ham n) fun x =>
          norm_indicator_le_norm_self (fun x => ∇ (φ (ns n)) x - p x) x
    have tb : Tendsto (fun n => eLpNorm (b n) 2 (volume.restrict U)) atTop (𝓝 0) := by
      have hbound : ∀ n x, ‖b n x‖ ≤ ‖p x‖ := fun n x => by
        simp only [hb, indicator_apply]
        split_ifs <;> simp
      have t : Tendsto (fun n => ∫⁻ x in U, ‖b n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 (∫⁻ _ in U, 0)) := by
        refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖p x‖ₑ ^ (2 : ℝ))
          (fun n => (hbm n).enorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) ?_ ?_
        · exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 (hbound n x)) (by norm_num)
        · have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
            ENNReal.ofNat_ne_top h.gradMemLp.eLpNorm_lt_top
          simpa using this.ne
        · filter_upwards [hae, hz] with x hx hx0
          have hb0 : Tendsto (fun n => b n x) atTop (𝓝 0) := by
            rcases lt_trichotomy (u x) 0 with hu | hu | hu
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [hx.eventually_lt_const hu] with n hn
              simp [hb, not_lt.2 hn.le, not_lt.2 hu.le]
            · refine tendsto_const_nhds.congr fun n => ?_
              simp [hb, indicator_apply, hx0 hu]
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [hx.eventually_const_lt hu] with n hn
              simp [hb, hn, hu]
          have := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp hb0.enorm
          simpa [Function.comp_def] using this
      rw [lintegral_zero] at t
      have t' := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp t
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at t'
      refine t'.congr fun n => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hbm n)]
      simp
    refine (tendsto_eLpNorm_add one_le_two ta tb).congr fun n => ?_
    congr 1
    funext x
    simp only [ha, hb, Pi.add_apply, indicator_apply]
    split_ifs <;> abel

end PlanarASD
