module

public import PlanarASD.Proofs.Barrier.AssemblyCost
public import PlanarASD.Proofs.Barrier.Flood.Height
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The mollified function `P_r` of §8.2: it is a convolution, so it is smooth; its
derivative is the integral of `P` against the derivative of the rescaled mollifier, which gives the
first bound of (8.5), proof of Proposition 3.3. -/

public section

open MeasureTheory Set
open scoped Gradient Convolution

namespace PlanarASD.Trial

/-- The function `P` of (8.2) of the stream `f - m`. -/
@[expose] noncomputable def height (f : C(Plane, ℝ)) : Plane → ℝ :=
  floodHeight fun y => f y - ringLevel f

/-- The rescaled mollifier `η_r`. -/
@[expose] noncomputable def kern (η : Plane → ℝ) (r : ℝ) (t : Plane) : ℝ := (r ^ 2)⁻¹ * η (r⁻¹ • t)

/-- The number `∫ |Dη|`, in which the constant of (8.5) is expressed. -/
@[expose] noncomputable def slope (η : Plane → ℝ) : ℝ := ∫ y, ‖fderiv ℝ η y‖

theorem slope_nonneg (η : Plane → ℝ) : 0 ≤ slope η := integral_nonneg fun _ => norm_nonneg _

theorem height_mem (f : C(Plane, ℝ)) (x : Plane) : height f x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
  Flood.floodHeight_mem_Icc _ x

theorem abs_height_le (f : C(Plane, ℝ)) (x : Plane) : |height f x| ≤ 1 / 2 :=
  abs_le.mpr (height_mem f x)

theorem continuous_height {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) : Continuous (height f) :=
  (FloodHeightOsc.proof _ (BarrierAsm.isLowHigh_sub hf)).1

variable {η : Plane → ℝ} {r : ℝ}

theorem hasCompactSupport_eta (hη : IsMollifier η) : HasCompactSupport η :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((subset_tsupport η).trans (hη.support.trans Metric.ball_subset_closedBall))

theorem eta_eq_zero (hη : IsMollifier η) {y : Plane} (hy : 1 ≤ ‖y‖) : η y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    not_lt.mpr hy (mem_ball_zero_iff.mp (hη.support h))

theorem integrable_eta (hη : IsMollifier η) : Integrable η :=
  hη.contDiff.continuous.integrable_of_hasCompactSupport (hasCompactSupport_eta hη)

theorem contDiff_kern (hη : IsMollifier η) : ContDiff ℝ (⊤ : ℕ∞) (kern η r) :=
  contDiff_const.mul (hη.contDiff.comp (contDiff_id.const_smul r⁻¹))

theorem tsupport_kern (hη : IsMollifier η) (hr : 0 < r) :
    tsupport (kern η r) ⊆ Metric.ball 0 r := by
  have h1 : IsClosed ((fun t : Plane => r⁻¹ • t) ⁻¹' tsupport η) :=
    (isClosed_tsupport η).preimage (continuous_const_smul _)
  have h2 : tsupport (kern η r) ⊆ (fun t : Plane => r⁻¹ • t) ⁻¹' tsupport η := by
    refine closure_minimal (fun t ht => subset_tsupport η ?_) h1
    exact right_ne_zero_of_mul ht
  intro t ht
  have h3 := mem_ball_zero_iff.mp (hη.support (h2 ht))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one] at h3
  exact mem_ball_zero_iff.mpr h3

theorem hasCompactSupport_kern (hη : IsMollifier η) (hr : 0 < r) :
    HasCompactSupport (kern η r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    ((subset_tsupport _).trans ((tsupport_kern hη hr).trans Metric.ball_subset_closedBall))

theorem fderiv_kern_eq_zero (hη : IsMollifier η) (hr : 0 < r) {t : Plane} (ht : r ≤ ‖t‖) :
    fderiv ℝ (kern η r) t = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h =>
    not_lt.mpr ht (mem_ball_zero_iff.mp (tsupport_kern hη hr h))

/-- The change of variables `t = r y`. -/
private theorem integral_comp_smul_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) (g : Plane → E) : ∫ y, g (r • y) = (r ^ 2)⁻¹ • ∫ t, g t := by
  have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  rwa [finrank_euclideanSpace_fin] at h

theorem integral_kern_mul (hr : 0 < r) (u : Plane → ℝ) (x : Plane) :
    ∫ y, η y * u (x - r • y) = ∫ t, kern η r t * u (x - t) := by
  have h := integral_comp_smul_plane hr fun t => η (r⁻¹ • t) * u (x - t)
  simp only [inv_smul_smul₀ hr.ne'] at h
  rw [h, smul_eq_mul, ← integral_const_mul]
  simp only [kern, mul_assoc]

theorem trialHeight_eq_conv (hr : 0 < r) (f : C(Plane, ℝ)) :
    trialHeight η r f =
      (kern η r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] height f) :=
  funext fun x => integral_kern_mul hr (height f) x

theorem contDiff_trialHeight (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) : ContDiff ℝ (⊤ : ℕ∞) (trialHeight η r f) := by
  rw [trialHeight_eq_conv hr]
  exact (hasCompactSupport_kern hη hr).contDiff_convolution_left _ (contDiff_kern hη)
    (continuous_height hf).locallyIntegrable

theorem contDiff_trialV (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) :
    ContDiff ℝ (⊤ : ℕ∞) (trialV η r f) :=
  contDiff_const.sub (contDiff_trialHeight hη hr hf)

/-- The derivative of a convolution with the rescaled mollifier. -/
private theorem hasFDerivAt_conv (hη : IsMollifier η) (hr : 0 < r) {u : Plane → ℝ}
    (hu : Continuous u) (x : Plane) :
    HasFDerivAt (kern η r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      (∫ t, u (x - t) • fderiv ℝ (kern η r) t) x := by
  have h := (hasCompactSupport_kern hη hr).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((contDiff_kern hη).of_le (by exact_mod_cast le_top))
    hu.locallyIntegrable x (μ := volume)
  refine h.congr_fderiv ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  ext v
  show fderiv ℝ (kern η r) t v * u (x - t) = u (x - t) * fderiv ℝ (kern η r) t v
  exact mul_comm _ _

theorem integrable_smul_fderiv_kern (hη : IsMollifier η) (hr : 0 < r) {u : Plane → ℝ}
    (hu : Continuous u) (x : Plane) :
    Integrable fun t => u (x - t) • fderiv ℝ (kern η r) t :=
  ((hu.comp (continuous_const.sub continuous_id)).smul
    ((contDiff_kern hη).continuous_fderiv (by simp))).integrable_of_hasCompactSupport
    ((hasCompactSupport_kern hη hr).fderiv ℝ).smul_left

theorem fderiv_trialHeight (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) (x : Plane) :
    fderiv ℝ (trialHeight η r f) x = ∫ t, height f (x - t) • fderiv ℝ (kern η r) t := by
  rw [trialHeight_eq_conv hr]
  exact (hasFDerivAt_conv hη hr (continuous_height hf) x).fderiv

/-- The derivative of the rescaled mollifier has integral zero. -/
theorem integral_fderiv_kern (hη : IsMollifier η) (hr : 0 < r) :
    ∫ t, fderiv ℝ (kern η r) t = 0 := by
  have h := hasFDerivAt_conv hη hr (u := fun _ => (1 : ℝ)) continuous_const 0
  have e : (kern η r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun _ => (1 : ℝ)) =
      fun _ => ∫ t, kern η r t := by
    funext x
    simp [convolution]
  rw [e] at h
  simpa using h.unique (hasFDerivAt_const _ _)

theorem norm_fderiv_kern (hr : 0 < r) (hη : IsMollifier η) (t : Plane) :
    ‖fderiv ℝ (kern η r) t‖ = (r ^ 3)⁻¹ * ‖fderiv ℝ η (r⁻¹ • t)‖ := by
  have h1 : HasFDerivAt (fun s : Plane => r⁻¹ • s) (r⁻¹ • ContinuousLinearMap.id ℝ Plane) t :=
    (hasFDerivAt_id t).const_smul r⁻¹
  have h2 : HasFDerivAt η (fderiv ℝ η (r⁻¹ • t)) (r⁻¹ • t) :=
    (hη.contDiff.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (kern η r)
      ((r ^ 2)⁻¹ • (fderiv ℝ η (r⁻¹ • t)).comp (r⁻¹ • ContinuousLinearMap.id ℝ Plane)) t :=
    (h2.comp t h1).const_mul ((r ^ 2)⁻¹)
  rw [h3.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hr.le))]
  congr 1
  rw [← mul_inv, ← pow_succ]

theorem integral_norm_fderiv_kern (hη : IsMollifier η) (hr : 0 < r) :
    ∫ t, ‖fderiv ℝ (kern η r) t‖ = r⁻¹ * slope η := by
  simp only [norm_fderiv_kern hr hη]
  rw [integral_const_mul]
  have h := integral_comp_smul_plane (inv_pos.mpr hr) fun y => ‖fderiv ℝ η y‖
  rw [h, inv_pow, inv_inv, smul_eq_mul, slope]
  field_simp

/-- The integral of a small function against the derivative of the rescaled mollifier. -/
theorem norm_integral_smul_fderiv_kern_le (hη : IsMollifier η) (hr : 0 < r) {u : Plane → ℝ}
    {M : ℝ} (h : ∀ t : Plane, ‖t‖ < r → |u t| ≤ M) :
    ‖∫ t, u t • fderiv ℝ (kern η r) t‖ ≤ r⁻¹ * slope η * M := by
  have hi : Integrable fun t => ‖fderiv ℝ (kern η r) t‖ :=
    (((contDiff_kern hη).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((hasCompactSupport_kern hη hr).fderiv ℝ)).norm
  rw [← integral_norm_fderiv_kern hη hr, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul M) (Filter.Eventually.of_forall fun t => ?_)
  rcases lt_or_ge ‖t‖ r with ht | ht
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)
  · rw [fderiv_kern_eq_zero hη hr ht, smul_zero, norm_zero, mul_zero]

theorem norm_gradient_eq (g : Plane → ℝ) (x : Plane) : ‖∇ g x‖ = ‖fderiv ℝ g x‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

/-- The first bound of (8.5), for any constant subtracted from `P`. -/
theorem norm_gradient_trialHeight_le (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) (x : Plane) {c M : ℝ}
    (h : ∀ y ∈ Metric.ball x r, |height f y - c| ≤ M) :
    ‖∇ (trialHeight η r f) x‖ ≤ r⁻¹ * slope η * M := by
  have hu := continuous_height hf
  have e : ∫ t, height f (x - t) • fderiv ℝ (kern η r) t =
      ∫ t, (height f (x - t) - c) • fderiv ℝ (kern η r) t := by
    have hi : Integrable fun t => fderiv ℝ (kern η r) t :=
      ((contDiff_kern hη).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
        ((hasCompactSupport_kern hη hr).fderiv ℝ)
    simp only [sub_smul]
    rw [integral_sub (integrable_smul_fderiv_kern hη hr hu x)
      (hi.fun_smul c), integral_smul, integral_fderiv_kern hη hr, smul_zero, sub_zero]
  rw [norm_gradient_eq, fderiv_trialHeight hη hr hf, e]
  refine norm_integral_smul_fderiv_kern_le hη hr fun t ht => h _ ?_
  rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]

theorem integrable_eta_mul (hη : IsMollifier η) {u : Plane → ℝ} (hu : Continuous u)
    (x : Plane) : Integrable fun y => η y * u (x - r • y) :=
  (hη.contDiff.continuous.mul (hu.comp (continuous_const.sub
    (continuous_id.const_smul r)))).integrable_of_hasCompactSupport
    (hasCompactSupport_eta hη).mul_right

/-- `P_r x` is an average of `P` over the disk of radius `r`. -/
theorem abs_trialHeight_sub_le (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) (x : Plane) {c M : ℝ}
    (h : ∀ y ∈ Metric.ball x r, |height f y - c| ≤ M) : |trialHeight η r f x - c| ≤ M := by
  have hu := continuous_height hf
  have e : trialHeight η r f x - c = ∫ y, η y * (height f (x - r • y) - c) := by
    simp only [mul_sub]
    rw [integral_sub (integrable_eta_mul hη hu x) ((integrable_eta hη).mul_const c),
      integral_mul_const, hη.integral_eq_one, one_mul]
    rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_eta hη).mul_const M)
    (Filter.Eventually.of_forall fun y => ?_)).trans
    (by rw [integral_mul_const, hη.integral_eq_one, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (hη.nonneg y), Real.norm_eq_abs]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · refine mul_le_mul_of_nonneg_left (h _ ?_) (hη.nonneg y)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hy
  · simp only [eta_eq_zero hη hy, zero_mul, le_refl]

theorem trialHeight_mem (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent)
    (x : Plane) : trialHeight η r f x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have h := abs_trialHeight_sub_le hη hr hf x (c := 0) (M := 1 / 2)
    fun y _ => by rw [sub_zero]; exact abs_height_le f y
  rw [sub_zero] at h
  exact abs_le.mp h

/-- If `P` is constant on the disk of radius `r`, then the gradient of `P_r` vanishes. -/
theorem exists_height_ne (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent)
    {x : Plane} (hx : ∇ (trialHeight η r f) x ≠ 0) :
    ∃ y ∈ Metric.ball x r, height f y ≠ height f x := by
  by_contra h
  push Not at h
  refine hx (norm_le_zero_iff.mp ?_)
  have := norm_gradient_trialHeight_le hη hr hf x (c := height f x) (M := 0)
    fun y hy => by rw [h y hy, sub_self, abs_zero]
  simpa using this

/-- If the gradient of `P_r` does not vanish, then the disk of radius `r` meets a shore, on which
`P` and `f - m` agree. -/
theorem exists_shore_point (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) {x : Plane} (hx : ∇ (trialHeight η r f) x ≠ 0) :
    ∃ w ∈ Metric.ball x r, w ∈ floodRing ∧ height f w = f w - ringLevel f := by
  have hL := BarrierAsm.isLowHigh_sub hf
  obtain ⟨y, hy, hne⟩ := exists_height_ne hη hr hf hx
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨h, a, ha, b, hb, h1, h2⟩ : ∃ h, ∃ a ∈ Metric.ball x r, ∃ b ∈ Metric.ball x r,
      height f a < h ∧ h < height f b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨h, h1, h2⟩ := exists_between hlt
      exact ⟨h, y, hy, x, hxb, h1, h2⟩
    · obtain ⟨h, h1, h2⟩ := exists_between hlt
      exact ⟨h, x, hxb, y, hy, h1, h2⟩
  have hh : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨(height_mem f a).1.trans_lt h1, h2.trans_le (height_mem f b).2⟩
  obtain ⟨w, hwb, hw⟩ := FloodHeightCross.proof _ hL _ h (convex_ball x r).isPreconnected
    ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
  have hh1 : h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hring := ((FloodShores.proof _ hL).2 h hh1).2.2.1 hw
  have hv := (FloodHeightValues.proof _ hL).2.2.2 h hh w hw
  exact ⟨w, hwb, hring, hv.1.trans hv.2.symm⟩

end PlanarASD.Trial
