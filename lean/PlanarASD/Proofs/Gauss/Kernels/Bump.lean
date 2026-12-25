module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Translates of a smooth function with compact support, in `L²`

Tool for `KernelIncrement` ((4.6), proof of Lemma 4.2) and `LongShells` (Lemma 4.1). For smooth
`θ` with compact support, the norms in `L²(dy)` of `θ (a - y)`, of `θ (a + v - y) - θ (a - y)` and
of the remainder of the first order are bounded by `1`, `‖v‖` and `‖v‖²`, up to a constant. -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace PlanarASD.Kernels

private theorem lintegral_sq_le {G : Plane → ℝ} {r c : ℝ} {a b : Plane} (hc : 0 ≤ c)
    (h : ∀ y, |G y| ≤ c) (h0 : ∀ y, r < ‖a - y‖ → r < ‖b - y‖ → G y = 0) :
    ∫⁻ y, ENNReal.ofReal (G y ^ 2) ≤
      ENNReal.ofReal (2 * (volume (closedBall (0 : Plane) r)).toReal * c ^ 2) := by
  have hv : ∀ z : Plane, volume (closedBall z r) = volume (closedBall (0 : Plane) r) :=
    fun z => Measure.addHaar_closedBall_center _ _ _
  have hfin : volume (closedBall (0 : Plane) r) ≠ ∞ := measure_closedBall_lt_top.ne
  calc ∫⁻ y, ENNReal.ofReal (G y ^ 2)
      ≤ ∫⁻ y, (closedBall a r ∪ closedBall b r).indicator (fun _ => ENNReal.ofReal (c ^ 2)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ closedBall a r ∪ closedBall b r
        · rw [Set.indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (by rw [abs_of_nonneg hc]; exact h y))
        · simp only [Set.mem_union, mem_closedBall, dist_eq_norm, not_or, not_le] at hy
          rw [h0 y (by rw [norm_sub_rev]; exact hy.1) (by rw [norm_sub_rev]; exact hy.2)]
          simp
    _ = ENNReal.ofReal (c ^ 2) * volume (closedBall a r ∪ closedBall b r) :=
        lintegral_indicator_const (measurableSet_closedBall.union measurableSet_closedBall) _
    _ ≤ ENNReal.ofReal (c ^ 2) * (2 * volume (closedBall (0 : Plane) r)) := by
        gcongr
        refine (measure_union_le _ _).trans ?_
        rw [hv a, hv b, two_mul]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat, mul_comm]

private theorem exists_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h1 : ContDiff ℝ 1 f)
    (h2 : HasCompactSupport f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y, ‖f x - f y‖ ≤ c * ‖x - y‖ := by
  obtain ⟨c, hc⟩ := (h2.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv one_ne_zero)
  refine ⟨c, (norm_nonneg _).trans (hc 0), fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h1.differentiable one_ne_zero) z) (fun z _ => hc z) (Set.mem_univ y)
    (Set.mem_univ x)

private theorem taylor_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hd : Differentiable ℝ f) {c : ℝ}
    (hc : 0 ≤ c) (lip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) (x v : E) :
    ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ c * ‖v‖ ^ 2 := by
  have h := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := c * ‖v‖)
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (lip z x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hc))
    (mem_closedBall_self (norm_nonneg v)) (y := x + v) (by simp)
  rw [add_sub_cancel_left] at h
  exact h.trans (le_of_eq (by ring))

/-- The pointwise bounds: the function, its increments and its remainder of the first order. -/
private theorem exists_pointwise {θ : Plane → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) θ)
    (h2 : HasCompactSupport θ) :
    ∃ r c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ x : Plane, r < ‖x‖ → θ x = 0) ∧
      (∀ x : Plane, r < ‖x‖ → fderiv ℝ θ x = 0) ∧ (∀ x, ‖θ x‖ ≤ c₀) ∧
      (∀ x y, ‖θ x - θ y‖ ≤ c₁ * ‖x - y‖) ∧
      ∀ x v, ‖θ (x + v) - θ x - fderiv ℝ θ x v‖ ≤ c₂ * ‖v‖ ^ 2 := by
  obtain ⟨r, hr⟩ := h2.isCompact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨c₀, hc₀⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨c₁, p1, lip⟩ := exists_lipschitz (h1.of_le (by exact_mod_cast le_top)) h2
  obtain ⟨c₂, p2, lip'⟩ := exists_lipschitz
    ((h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).of_le (by exact_mod_cast le_top)) (h2.fderiv ℝ)
  refine ⟨r, c₀, c₁, c₂, (norm_nonneg _).trans (hc₀ 0), p1, p2, fun x hx => ?_, fun x hx => ?_,
    hc₀, lip, taylor_le (h1.differentiable (by simp)) p2 lip'⟩
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := mem_closedBall_zero_iff.1 (hr h)
    linarith
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := mem_closedBall_zero_iff.1 (hr (tsupport_fderiv_subset ℝ h))
    linarith

/-- The three bounds. -/
theorem exists_bump_bound {θ : Plane → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) θ) (h2 : HasCompactSupport θ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ a : Plane, ∫⁻ y, ENNReal.ofReal (θ (a - y) ^ 2) ≤ ENNReal.ofReal A) ∧
      (∀ a b : Plane, ∫⁻ y, ENNReal.ofReal ((θ (a - y) - θ (b - y)) ^ 2) ≤
        ENNReal.ofReal (A * ‖a - b‖ ^ 2)) ∧
      ∀ a v : Plane, ∫⁻ y, ENNReal.ofReal
        ((θ (a + v - y) - θ (a - y) - fderiv ℝ θ (a - y) v) ^ 2) ≤
          ENNReal.ofReal (A * ‖v‖ ^ 4) := by
  obtain ⟨r, c₀, c₁, c₂, p0, p1, p2, hz, hz', hc₀, lip, tay⟩ := exists_pointwise h1 h2
  set V := (volume (closedBall (0 : Plane) r)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 * V * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2), by positivity, fun a => ?_, fun a b => ?_,
    fun a v => ?_⟩
  · refine (lintegral_sq_le (a := a) (b := a) p0 (fun y => hc₀ _)
      fun y hy _ => hz _ hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 2 * V * (c₁ ^ 2 + c₂ ^ 2) := by positivity
    linarith
  · refine (lintegral_sq_le (a := a) (b := b) (c := c₁ * ‖a - b‖) (by positivity) (fun y => ?_)
      fun y hy hy' => by rw [hz _ hy, hz _ hy', sub_zero]).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := lip (a - y) (b - y)
      rwa [sub_sub_sub_cancel_right] at this
    · have : 0 ≤ 2 * V * (c₀ ^ 2 + c₂ ^ 2) * ‖a - b‖ ^ 2 := by positivity
      linarith
  · refine (lintegral_sq_le (a := a + v) (b := a) (c := c₂ * ‖v‖ ^ 2) (by positivity) (fun y => ?_)
      fun y hy hy' => by rw [hz _ hy, hz _ hy', hz' _ hy']; simp).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · have := tay (a - y) v
      rwa [show a - y + v = a + v - y by abel] at this
    · have : 0 ≤ 2 * V * (c₀ ^ 2 + c₁ ^ 2) * ‖v‖ ^ 4 := by positivity
      linarith

end PlanarASD.Kernels
