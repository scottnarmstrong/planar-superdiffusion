module

public import PlanarASD.Defs.Sites
public import PlanarASD.Defs.Shells
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # A measurable size of the first two derivatives

The bound of `HasSmoothBound` is a condition on derivatives. To have a measurable function on
`C(ℝ², ℝ)` we use the best constants of the first and second difference quotients on the disk of
radius `3/2`. -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace PlanarASD.Sites

/-- The pairs `(x, v)` of a first difference in the disk of radius `3/2`. -/
private def pairs1 : Set (Plane × Plane) :=
  {q | q.1 ∈ Metric.ball 0 (3 / 2) ∧ q.1 + q.2 ∈ Metric.ball 0 (3 / 2) ∧ q.2 ≠ 0}

/-- The triples `(x, u, v)` of a second difference in the disk of radius `3/2`. -/
private def pairs2 : Set (Plane × Plane × Plane) :=
  {q | q.1 ∈ Metric.ball 0 (3 / 2) ∧ q.1 + q.2.1 ∈ Metric.ball 0 (3 / 2) ∧
    q.1 + q.2.2 ∈ Metric.ball 0 (3 / 2) ∧ q.1 + q.2.1 + q.2.2 ∈ Metric.ball 0 (3 / 2) ∧
    q.2.1 ≠ 0 ∧ q.2.2 ≠ 0}

private noncomputable def quot1 (f : Plane → ℝ) (q : Plane × Plane) : ℝ :=
  |f (q.1 + q.2) - f q.1| / ‖q.2‖

private noncomputable def quot2 (f : Plane → ℝ) (q : Plane × Plane × Plane) : ℝ :=
  |f (q.1 + q.2.1 + q.2.2) - f (q.1 + q.2.1) - f (q.1 + q.2.2) + f q.1| / (‖q.2.1‖ * ‖q.2.2‖)

/-- The best constant of the first differences plus that of the second differences. -/
noncomputable def diffNorm (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  (⨆ q ∈ pairs1, ENNReal.ofReal (quot1 f q)) + ⨆ q ∈ pairs2, ENNReal.ofReal (quot2 f q)

theorem measurable_diffNorm : Measurable diffNorm := by
  refine Measurable.add ?_ ?_
  · refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun q _ => ?_)
    refine Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp ?_)
    exact (((continuous_eval_const _).sub (continuous_eval_const _)).abs).div_const _
  · refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun q _ => ?_)
    refine Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp ?_)
    exact (((((continuous_eval_const _).sub (continuous_eval_const _)).sub
      (continuous_eval_const _)).add (continuous_eval_const _)).abs).div_const _

theorem diffNorm_add_le (f g : C(Plane, ℝ)) : diffNorm (f + g) ≤ diffNorm f + diffNorm g := by
  unfold diffNorm
  rw [add_add_add_comm]
  refine add_le_add (iSup₂_le fun q hq => ?_) (iSup₂_le fun q hq => ?_)
  · have h : quot1 (f + g) q ≤ quot1 f q + quot1 g q := by
      unfold quot1
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      change |f (q.1 + q.2) + g (q.1 + q.2) - (f q.1 + g q.1)| = _
      congr 1; ring
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
    · exact le_iSup₂ (f := fun q (_ : q ∈ pairs1) => ENNReal.ofReal (quot1 f q)) q hq
    · exact le_iSup₂ (f := fun q (_ : q ∈ pairs1) => ENNReal.ofReal (quot1 g q)) q hq
  · have h : quot2 (f + g) q ≤ quot2 f q + quot2 g q := by
      unfold quot2
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      change |f (q.1 + q.2.1 + q.2.2) + g (q.1 + q.2.1 + q.2.2)
        - (f (q.1 + q.2.1) + g (q.1 + q.2.1))
        - (f (q.1 + q.2.2) + g (q.1 + q.2.2)) + (f q.1 + g q.1)| = _
      congr 1; ring
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
    · exact le_iSup₂ (f := fun q (_ : q ∈ pairs2) => ENNReal.ofReal (quot2 f q)) q hq
    · exact le_iSup₂ (f := fun q (_ : q ∈ pairs2) => ENNReal.ofReal (quot2 g q)) q hq

theorem diffNorm_neg (f : C(Plane, ℝ)) : diffNorm (-f) = diffNorm f := by
  have h1 : ∀ q, quot1 (-f : C(Plane, ℝ)) q = quot1 f q := by
    intro q
    unfold quot1
    simp only [ContinuousMap.coe_neg, Pi.neg_apply]
    rw [← abs_neg]
    congr 2; ring
  have h2 : ∀ q, quot2 (-f : C(Plane, ℝ)) q = quot2 f q := by
    intro q
    unfold quot2
    simp only [ContinuousMap.coe_neg, Pi.neg_apply]
    rw [← abs_neg]
    congr 2; ring
  simp only [diffNorm, h1, h2]

/-- The change of `diffNorm` when a function with `diffNorm ≤ B` is added. -/
theorem abs_diffNorm_sub_le (f g : C(Plane, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hg : diffNorm g ≤ ENNReal.ofReal B) :
    |(diffNorm (f + g)).toReal - (diffNorm f).toReal| ≤ B := by
  have h1 : diffNorm (f + g) ≤ diffNorm f + ENNReal.ofReal B :=
    (diffNorm_add_le f g).trans (add_le_add le_rfl hg)
  have h2 : diffNorm f ≤ diffNorm (f + g) + ENNReal.ofReal B := by
    have := diffNorm_add_le (f + g) (-g)
    rw [add_neg_cancel_right, diffNorm_neg] at this
    exact this.trans (add_le_add le_rfl hg)
  by_cases hf : diffNorm f = ∞
  · have : diffNorm (f + g) = ∞ := by
      rw [hf, top_le_iff, ENNReal.add_eq_top] at h2
      exact h2.resolve_right ENNReal.ofReal_ne_top
    rw [hf, this, sub_self, abs_zero]
    exact hB
  have hfg : diffNorm (f + g) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩) h1
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfg, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hB] at e1
  rw [ENNReal.toReal_add hfg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hB] at e2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- `diffNorm` from bounds of the two differences. -/
theorem diffNorm_le {f : C(Plane, ℝ)} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : ∀ x v : Plane, x ∈ Metric.ball 0 (3 / 2) → x + v ∈ Metric.ball 0 (3 / 2) →
      |f (x + v) - f x| ≤ K₁ * ‖v‖)
    (h₂ : ∀ x u v : Plane, x ∈ Metric.ball 0 (3 / 2) → x + u ∈ Metric.ball 0 (3 / 2) →
      x + v ∈ Metric.ball 0 (3 / 2) → x + u + v ∈ Metric.ball 0 (3 / 2) →
      |f (x + u + v) - f (x + u) - f (x + v) + f x| ≤ K₂ * (‖u‖ * ‖v‖)) :
    diffNorm f ≤ ENNReal.ofReal (K₁ + K₂) := by
  rw [ENNReal.ofReal_add hK₁ hK₂]
  refine add_le_add (iSup₂_le fun q hq => ?_) (iSup₂_le fun q hq => ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    unfold quot1
    rw [div_le_iff₀ (norm_pos_iff.2 hq.2.2)]
    exact h₁ _ _ hq.1 hq.2.1
  · obtain ⟨a, b, c, d, hu, hv⟩ := hq
    refine ENNReal.ofReal_le_ofReal ?_
    unfold quot2
    rw [div_le_iff₀ (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))]
    exact h₂ _ _ _ a b c d

private theorem fderiv_diff {g : Plane → ℝ} (hg : Differentiable ℝ g) (w z : Plane) :
    DifferentiableAt ℝ (fun z => g (z + w) - g z) z ∧
      fderiv ℝ (fun z => g (z + w) - g z) z = fderiv ℝ g (z + w) - fderiv ℝ g z := by
  have h : DifferentiableAt ℝ (fun z => g (z + w)) z := (differentiableAt_comp_add_right w).2 (hg _)
  refine ⟨h.sub (hg z), ?_⟩
  rw [fderiv_fun_sub h (hg z), fderiv_comp_add_right]

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
    {z : Plane} (hg : DifferentiableAt ℝ g z) (w : Plane) :
    HasDerivAt (fun t : ℝ => g (z + t • w)) (fderiv ℝ g z w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h2 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]; exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- The second difference of a function with a bounded second derivative. -/
private theorem abs_diff₂_le {g : Plane → ℝ} (h1 : Differentiable ℝ g)
    (h3 : Differentiable ℝ (fderiv ℝ g)) {K₂ : ℝ}
    (hK₂ : ∀ z ∈ Metric.ball (0 : Plane) (3 / 2), ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K₂)
    (x u v : Plane) (hx : x ∈ Metric.ball (0 : Plane) (3 / 2))
    (hxu : x + u ∈ Metric.ball (0 : Plane) (3 / 2)) (hxv : x + v ∈ Metric.ball (0 : Plane) (3 / 2))
    (hxuv : x + u + v ∈ Metric.ball (0 : Plane) (3 / 2)) :
    |g (x + u + v) - g (x + u) - g (x + v) + g x| ≤ K₂ * (‖u‖ * ‖v‖) := by
  set s : Set Plane := Metric.ball 0 (3 / 2) ∩ (fun z => u + z) ⁻¹' Metric.ball 0 (3 / 2) with hs
  have hsc : Convex ℝ s := (convex_ball _ _).inter ((convex_ball _ _).translate_preimage_right u)
  have hb : ∀ z ∈ s, ‖fderiv ℝ (fun z => g (z + u) - g z) z‖ ≤ K₂ * ‖u‖ := by
    intro z hz
    rw [(fderiv_diff h1 u z).2]
    have hzu : z + u ∈ Metric.ball (0 : Plane) (3 / 2) := by rw [add_comm]; exact hz.2
    have := (convex_ball (0 : Plane) (3 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => h3 w) hK₂ hz.1 hzu
    rwa [add_sub_cancel_left] at this
  have m1 : x ∈ s := by
    refine ⟨hx, ?_⟩
    change u + x ∈ Metric.ball (0 : Plane) (3 / 2)
    rwa [add_comm]
  have m2 : x + v ∈ s := by
    refine ⟨hxv, ?_⟩
    change u + (x + v) ∈ Metric.ball (0 : Plane) (3 / 2)
    rwa [add_comm, add_right_comm]
  have := hsc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (fderiv_diff h1 u z).1) hb m1 m2
  rw [Real.norm_eq_abs, add_sub_cancel_left, add_right_comm x v u] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq (mul_assoc _ _ _))
  congr 1; ring

/-- The second difference of a `C²` function with a bounded second derivative. -/
theorem abs_diff₂_le' {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) {K₂ : ℝ}
    (hK₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K₂) (x u v : Plane) :
    |g (x + u + v) - g (x + u) - g (x + v) + g x| ≤ K₂ * (‖u‖ * ‖v‖) := by
  have h1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h3 : Differentiable ℝ (fderiv ℝ g) := h2.differentiable one_ne_zero
  have hb : ∀ z, ‖fderiv ℝ (fun z => g (z + u) - g z) z‖ ≤ K₂ * ‖u‖ := by
    intro z
    rw [(fderiv_diff h1 u z).2]
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => h3 w) (fun w _ => hK₂ w) (mem_univ z) (mem_univ (z + u))
    rwa [add_sub_cancel_left] at this
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (fderiv_diff h1 u z).1) (fun z _ => hb z) (mem_univ x) (mem_univ (x + v))
  rw [Real.norm_eq_abs, add_sub_cancel_left, add_right_comm x v u] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq (mul_assoc _ _ _))
  congr 1; ring

/-- `diffNorm f` from bounds of the derivatives of `f - c` on the disk of radius `3/2`. -/
theorem diffNorm_le_of_deriv {f : C(Plane, ℝ)} {g : Plane → ℝ} {c : ℝ} (hfg : ∀ z, f z = g z + c)
    (hf : ContDiff ℝ 2 g) {K₁ K₂ : ℝ}
    (hK₁ : ∀ z ∈ Metric.closedBall (0 : Plane) (3 / 2), ‖iteratedFDeriv ℝ 1 g z‖ ≤ K₁)
    (hK₂ : ∀ z ∈ Metric.closedBall (0 : Plane) (3 / 2), ‖iteratedFDeriv ℝ 2 g z‖ ≤ K₂) :
    diffNorm f ≤ ENNReal.ofReal (K₁ + K₂) := by
  have h1 : Differentiable ℝ g := hf.differentiable two_ne_zero
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hf.fderiv_right (by norm_num)
  have h3 : Differentiable ℝ (fderiv ℝ g) := h2.differentiable one_ne_zero
  have h0 : (0 : Plane) ∈ Metric.closedBall (0 : Plane) (3 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  refine diffNorm_le ((norm_nonneg _).trans (hK₁ 0 h0)) ((norm_nonneg _).trans (hK₂ 0 h0)) ?_ ?_
  · intro x v hx hxv
    have := (convex_ball (0 : Plane) (3 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h1 z) (C := K₁) (fun z hz => by
        rw [← norm_iteratedFDeriv_one]
        exact hK₁ z (Metric.ball_subset_closedBall hz)) hx hxv
    rw [Real.norm_eq_abs, add_sub_cancel_left] at this
    rw [hfg, hfg, add_sub_add_right_eq_sub]
    exact this
  · intro x u v hx hxu hxv hxuv
    have e : f (x + u + v) - f (x + u) - f (x + v) + f x =
        g (x + u + v) - g (x + u) - g (x + v) + g x := by
      rw [hfg, hfg, hfg, hfg]; ring
    rw [e]
    refine abs_diff₂_le h1 h3 (fun z hz => ?_) x u v hx hxu hxv hxuv
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hK₂ z (Metric.ball_subset_closedBall hz)

/-- A `C²` function has a finite `diffNorm`. -/
theorem diffNorm_ne_top {f : C(Plane, ℝ)} (hf : ContDiff ℝ 2 f) : diffNorm f ≠ ∞ := by
  obtain ⟨g, hg⟩ : ∃ g : Plane → ℝ, g = f := ⟨_, rfl⟩
  have hfg : ∀ z, f z = g z + 0 := fun z => by rw [add_zero]; exact (congrFun hg z).symm
  rw [← hg] at hf
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : Plane) (3 / 2)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := 1) (by norm_num)).continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_closedBall (0 : Plane) (3 / 2)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (diffNorm_le_of_deriv hfg hf hK₁ hK₂)

/-- The first two derivatives on the unit disk are bounded by `diffNorm`. -/
theorem norm_fderiv_add_le_diffNorm {f : C(Plane, ℝ)} (hf : ContDiff ℝ 2 f) {x : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) 1) :
    ‖iteratedFDeriv ℝ 1 f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ ≤ (diffNorm f).toReal := by
  have h1 : Differentiable ℝ (f : Plane → ℝ) := hf.differentiable two_ne_zero
  have h2 : ContDiff ℝ 1 (fderiv ℝ (f : Plane → ℝ)) := hf.fderiv_right (by norm_num)
  have h3 : Differentiable ℝ (fderiv ℝ (f : Plane → ℝ)) := h2.differentiable one_ne_zero
  have hfin := diffNorm_ne_top hf
  set S₁ := ⨆ q ∈ pairs1, ENNReal.ofReal (quot1 f q) with hS₁
  set S₂ := ⨆ q ∈ pairs2, ENNReal.ofReal (quot2 f q) with hS₂
  obtain ⟨hf1, hf2⟩ := ENNReal.add_ne_top.1 (show S₁ + S₂ ≠ ∞ from hfin)
  have e : (diffNorm f).toReal = S₁.toReal + S₂.toReal := ENNReal.toReal_add hf1 hf2
  rw [e, norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [mem_closedBall_zero_iff] at hx
  -- points near `x` stay in the disk
  have near : ∀ w : Plane, ∀ᶠ t : ℝ in 𝓝 0, ‖t • w‖ < 1 / 4 := by
    intro w
    have : Filter.Tendsto (fun t : ℝ => ‖t • w‖) (𝓝 0) (𝓝 0) := by
      have := ((continuous_id.smul continuous_const).norm :
        Continuous fun t : ℝ => ‖t • w‖).tendsto 0
      simpa using this
    exact this.eventually_lt_const (by norm_num)
  have mem : ∀ z : Plane, ‖z - x‖ < 1 / 2 → z ∈ Metric.ball (0 : Plane) (3 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z x
    linarith
  have b1 : ∀ (z v : Plane), z ∈ Metric.ball (0 : Plane) (3 / 2) →
      z + v ∈ Metric.ball (0 : Plane) (3 / 2) → |f (z + v) - f z| ≤ S₁.toReal * ‖v‖ := by
    intro z v hz hzv
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h : ENNReal.ofReal (quot1 f (z, v)) ≤ S₁ :=
      le_iSup₂ (f := fun q (_ : q ∈ pairs1) => ENNReal.ofReal (quot1 f q)) (z, v) ⟨hz, hzv, hv⟩
    have := ENNReal.toReal_mono hf1 h
    rw [ENNReal.toReal_ofReal (by unfold quot1; positivity)] at this
    unfold quot1 at this
    rwa [div_le_iff₀ (norm_pos_iff.2 hv)] at this
  have b2 : ∀ (z u v : Plane), ‖z - x‖ < 1 / 4 → ‖u‖ < 1 / 8 → ‖v‖ < 1 / 8 →
      |f (z + u + v) - f (z + u) - f (z + v) + f z| ≤ S₂.toReal * (‖u‖ * ‖v‖) := by
    intro z u v hz hu hv
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have m1 : z ∈ Metric.ball (0 : Plane) (3 / 2) := mem z (by linarith)
    have m2 : z + u ∈ Metric.ball (0 : Plane) (3 / 2) := mem _ (by
      rw [add_sub_right_comm]; linarith [norm_add_le (z - x) u])
    have m3 : z + v ∈ Metric.ball (0 : Plane) (3 / 2) := mem _ (by
      rw [add_sub_right_comm]; linarith [norm_add_le (z - x) v])
    have m4 : z + u + v ∈ Metric.ball (0 : Plane) (3 / 2) := mem _ (by
      rw [show z + u + v - x = z - x + u + v by abel]
      linarith [norm_add₃_le (a := z - x) (b := u) (c := v)])
    have h : ENNReal.ofReal (quot2 f (z, u, v)) ≤ S₂ :=
      le_iSup₂ (f := fun q (_ : q ∈ pairs2) => ENNReal.ofReal (quot2 f q)) (z, u, v)
        ⟨m1, m2, m3, m4, hu0, hv0⟩
    have := ENNReal.toReal_mono hf2 h
    rw [ENNReal.toReal_ofReal (by unfold quot2; positivity)] at this
    unfold quot2 at this
    rwa [div_le_iff₀ (mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0))] at this
  have d1 : ∀ (z w : Plane) (K : ℝ), (∀ᶠ t : ℝ in 𝓝 0, |f (z + t • w) - f z| ≤ K * ‖t‖) →
      0 ≤ K → |fderiv ℝ f z w| ≤ K := by
    intro z w K h hK
    have hd := hasDerivAt_line (h1 z) w
    rw [← Real.norm_eq_abs]
    refine hd.le_of_lip' hK ?_
    filter_upwards [h] with t ht
    simpa using ht
  have hA : ‖fderiv ℝ f x‖ ≤ S₁.toReal := by
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v => ?_
    rw [Real.norm_eq_abs]
    refine d1 x v _ ?_ (by positivity)
    filter_upwards [near v] with t ht
    have := b1 x (t • v) (mem x (by simp)) (mem _ (by rw [add_sub_cancel_left]; linarith))
    refine this.trans_eq ?_
    rw [norm_smul]; ring
  have hB : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ S₂.toReal := by
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have key : ∀ u v : Plane, ‖u‖ < 1 / 8 → ‖v‖ < 1 / 8 →
        |fderiv ℝ (fderiv ℝ f) x u v| ≤ S₂.toReal * ‖u‖ * ‖v‖ := by
      intro u v hu hv
      -- the difference of the derivatives at `x + t u` and `x`
      have hD : ∀ᶠ t : ℝ in 𝓝 0, |fderiv ℝ f (x + t • u) v - fderiv ℝ f x v| ≤
          S₂.toReal * ‖u‖ * ‖v‖ * ‖t‖ := by
        have ht1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < 1 := by
          have := (continuous_norm (E := ℝ)).tendsto 0
          rw [norm_zero] at this
          exact this.eventually_lt_const one_pos
        filter_upwards [near u, ht1] with t ht ht1
        have htu : ‖t • u‖ < 1 / 8 := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht1.le).trans_lt hu
        have hz : ‖x + t • u - x‖ < 1 / 4 := by rw [add_sub_cancel_left]; linarith
        have hg := (fderiv_diff h1 (t • u) x).1
        have e : fderiv ℝ (fun z => f (z + t • u) - f z) x v =
            fderiv ℝ f (x + t • u) v - fderiv ℝ f x v := by
          rw [(fderiv_diff h1 (t • u) x).2]
          rfl
        rw [← e, ← Real.norm_eq_abs]
        refine (hasDerivAt_line hg v).le_of_lip' (by positivity) ?_
        have hs1 : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖ < 1 := by
          have := (continuous_norm (E := ℝ)).tendsto 0
          rw [norm_zero] at this
          exact this.eventually_lt_const one_pos
        filter_upwards [hs1] with s hs
        have hsv : ‖s • v‖ < 1 / 8 := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans_lt hv
        have := b2 x (t • u) (s • v) (by simp) htu hsv
        rw [Real.norm_eq_abs, zero_smul, add_zero, sub_zero]
        refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
        · congr 1
          rw [add_right_comm x (s • v)]
          ring
        · rw [norm_smul, norm_smul]; ring
      have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • u) v)
          (fderiv ℝ (fderiv ℝ f) x u v) 0 := by
        have h4 := hasDerivAt_line (h3 x) u
        exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h4
      rw [← Real.norm_eq_abs]
      refine hd2.le_of_lip' (by positivity) ?_
      filter_upwards [hD] with t ht
      simpa using ht
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hnu := norm_pos_iff.2 hu0
    have hnv := norm_pos_iff.2 hv0
    set a : ℝ := 1 / (16 * ‖u‖) with ha
    set b : ℝ := 1 / (16 * ‖v‖) with hb
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have na : ‖a • u‖ = 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg ha0.le, ha]; field_simp
    have nb : ‖b • v‖ = 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg hb0.le, hb]; field_simp
    have := key (a • u) (b • v) (by rw [na]; norm_num) (by rw [nb]; norm_num)
    have e : fderiv ℝ (fderiv ℝ f) x (a • u) (b • v) =
        a * b * fderiv ℝ (fderiv ℝ f) x u v := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e, abs_mul, abs_of_pos (mul_pos ha0 hb0), norm_smul, norm_smul,
      Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hb0.le] at this
    rw [Real.norm_eq_abs]
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (mul_pos ha0 hb0)
    ring
  exact add_le_add hA hB

end PlanarASD.Sites
