module

public import PlanarASD.Statements.Section3.Barrier
public import PlanarASD.Proofs.Barrier.Trial.Pointwise
public import PlanarASD.Proofs.Barrier.AssemblyLocalTools
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The first two parts of Proposition 3.3: `BarrierValues.Stmt` (the pair is a barrier
pair) and `BarrierPlace.Stmt` (the cost sits near long level sets of the stream). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Trial

/-- A rotated gradient of a `C¹` function is orthogonal in `L²` to the gradients of the smooth
functions with compact support. -/
private theorem integral_rot_gradient {w φ : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∫ x, ⟪rot (∇ w x), ∇ φ x⟫ = 0 := by
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  set d : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ φ x (e i) with hd
  have hcomp : ∀ (g : Plane → ℝ) (x : Plane) (i : Fin 2), ∇ g x i = fderiv ℝ g x (e i) := by
    intro g x i
    have h : ⟪∇ g x, e i⟫ = fderiv ℝ g x (e i) := by
      rw [gradient]
      exact InnerProductSpace.toDual_symm_apply
    rw [← h, he, EuclideanSpace.inner_single_right]
    exact (one_mul _).symm
  have hd1 : ∀ i, ContDiff ℝ 1 (d i) := fun i =>
    ((hφ.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const
  have hdc : ∀ i, HasCompactSupport (d i) := fun i => hc.fderiv_apply ℝ (e i)
  have hwc : Continuous w := hw.continuous
  have hdw : ∀ v, Continuous fun x => fderiv ℝ w x v := fun v =>
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdd : ∀ i v, Continuous fun x => fderiv ℝ (d i) x v := fun i v =>
    ((hd1 i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcd : ∀ i v, HasCompactSupport fun x => fderiv ℝ (d i) x v := fun i v =>
    (hdc i).fderiv_apply ℝ v
  -- integration by parts
  have ibp : ∀ i j : Fin 2, ∫ x, fderiv ℝ w x (e j) * d i x =
      -∫ x, w x * fderiv ℝ (d i) x (e j) := by
    intro i j
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e j)
      (f := w) (g := d i)
      (((hdw (e j)).mul (hd1 i).continuous).integrable_of_hasCompactSupport (hdc i).mul_left)
      ((hwc.mul (hdd i (e j))).integrable_of_hasCompactSupport (hcd i (e j)).mul_left)
      ((hwc.mul (hd1 i).continuous).integrable_of_hasCompactSupport (hdc i).mul_left)
      (fun x _ => (hw.differentiable (by norm_num)) x)
      (fun x _ => ((hd1 i).differentiable (by norm_num)) x)
    rw [h, neg_neg]
  have hsymm : ∀ x, fderiv ℝ (d 0) x (e 1) = fderiv ℝ (d 1) x (e 0) := by
    intro x
    have h2 : IsSymmSndFDerivAt ℝ φ x :=
      hφ.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x
    have h3 : ∀ i v, fderiv ℝ (d i) x v = fderiv ℝ (fderiv ℝ φ) x v (e i) := by
      intro i v
      have h := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x)
      rw [hd, h.fderiv]
      simp
    rw [h3, h3]
    exact h2 _ _
  have key : ∀ x, ⟪rot (∇ w x), ∇ φ x⟫ =
      fderiv ℝ w x (e 0) * d 1 x - fderiv ℝ w x (e 1) * d 0 x := by
    intro x
    simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcomp, hd]
    ring
  simp only [key]
  have i1 : Integrable fun x => fderiv ℝ w x (e 0) * d 1 x :=
    ((hdw (e 0)).mul (hd1 1).continuous).integrable_of_hasCompactSupport (hdc 1).mul_left
  have i2 : Integrable fun x => fderiv ℝ w x (e 1) * d 0 x :=
    ((hdw (e 1)).mul (hd1 0).continuous).integrable_of_hasCompactSupport (hdc 0).mul_left
  rw [integral_sub i1 i2, ibp 1 0, ibp 0 1]
  simp only [hsymm, sub_self]

variable {η : Plane → ℝ} {r : ℝ}

/-- `V = 1` where `P = -1/2` on the disk of radius `r`, and `V = 0` where `P = 1/2`. -/
private theorem trialHeight_eq_of_const (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) {x : Plane} {c : ℝ} (h : ∀ y ∈ Metric.ball x r, height f y = c) :
    trialHeight η r f x = c := by
  have := abs_trialHeight_sub_le hη hr hf x (c := c) (M := 0)
    fun y hy => by rw [h y hy, sub_self, abs_zero]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

private theorem gradient_eq_zero_of_notMem {g : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport g) :
    ∇ g x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial

/-- The explicit pair is a barrier pair, proof of Proposition 3.3. -/
theorem BarrierValues.proof : BarrierValues.Stmt := by
  intro η hη r hr hr27 f hf
  have hL := BarrierAsm.isLowHigh_sub hf
  have hv := FloodHeightValues.proof _ hL
  have hVs := contDiff_trialV hη hr hf
  have hPs := contDiff_trialHeight hη hr hf
  have hgV : Continuous (∇ (trialV η r f)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hVs.continuous_fderiv (by simp))
  have hq : Continuous (trialQ η r f) :=
    (hPs.continuous.add continuous_const).smul (BarrierAsm.continuous_rot.comp hgV)
  -- `V` vanishes far from the origin
  have hfar : ∀ x : Plane, 5 / 4 + r < ‖x‖ → trialV η r f x = 0 := by
    intro x hx
    have h : trialHeight η r f x = 1 / 2 := by
      refine trialHeight_eq_of_const hη hr hf fun y hy => hv.2.2.1 y ?_
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
      linarith [norm_sub_norm_le x y]
    rw [trialV, h, sub_self]
  have hsupp : tsupport (trialV η r f) ⊆ Metric.closedBall 0 (5 / 4 + r) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h => hx (hfar x h)
  have hsq : Metric.closedBall (0 : Plane) (5 / 4 + r) ⊆ openSquare 0 3 := by
    intro x hx i
    rw [mem_closedBall_zero_iff] at hx
    have h := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h
    rw [PiLp.zero_apply, sub_zero]
    linarith
  have hsuppq : tsupport (trialQ η r f) ⊆ tsupport (trialV η r f) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra h
    refine hx ?_
    have hrot : rot (0 : Plane) = 0 := by
      have h := BarrierAsm.norm_rot (0 : Plane)
      rwa [norm_zero, norm_eq_zero] at h
    rw [trialQ, gradient_eq_zero_of_notMem h, hrot, smul_zero]
  have horth : ∀ a : Plane, ⟪rot a, a⟫ = 0 := by
    intro a
    simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨hVs, hq.measurable, ?_, hsupp.trans hsq, (hsuppq.trans hsupp).trans hsq, ?_, ?_, ?_, ?_⟩
  · have hcs : HasCompactSupport (trialQ η r f) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5 / 4 + r))
        ((subset_tsupport _).trans (hsuppq.trans hsupp))
    exact hcs.exists_bound_of_continuous hq
  · intro x
    have h := trialHeight_mem hη hr hf x
    rw [trialV]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro x hx
    have h : trialHeight η r f x = -(1 / 2) := by
      refine trialHeight_eq_of_const hη hr hf fun y hy => hv.2.1 y ?_
      have hx2 : ‖x‖ ^ 2 ≤ 1 / 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two]
        have h : ∀ i, ‖x i‖ ^ 2 ≤ (1 / 2) ^ 2 := fun i => by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have := hx i
          rwa [PiLp.zero_apply, sub_zero, ← Real.norm_eq_abs] at this
        refine (add_le_add (h 0) (h 1)).trans_eq ?_
        norm_num
      have hxn : ‖x‖ ≤ 71 / 100 := by
        nlinarith [norm_nonneg x]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith [norm_sub_norm_le y x]
    rw [trialV, h]
    norm_num
  · intro x
    rw [trialQ, real_inner_smul_left, horth, mul_zero]
  · intro g ⟨K, hg⟩ φ hφ
    have hgc : Continuous g := hg.continuous
    set m := ringLevel f with hm
    set a : ℝ → ℝ := fun t => g t * (1 / 2 - t + m) with ha
    have hac : Continuous a := hgc.mul ((continuous_const.sub continuous_id).add continuous_const)
    set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s with hG
    have hGd : ∀ t, HasDerivAt G (a t) t := fun t => hac.integral_hasStrictDerivAt 0 t |>.hasDerivAt
    have hG1 : ContDiff ℝ 1 G := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hGd t).differentiableAt, ?_⟩
      have : deriv G = a := funext fun t => (hGd t).deriv
      rwa [this]
    have hw : ContDiff ℝ 1 (G ∘ trialV η r f) :=
      hG1.comp (hVs.of_le (by exact_mod_cast le_top))
    have hgrad : ∀ x, ∇ (G ∘ trialV η r f) x = a (trialV η r f x) • ∇ (trialV η r f) x := by
      intro x
      have h := (hGd (trialV η r f x)).comp_hasFDerivAt x
        ((hVs.differentiable (by simp)) x).hasFDerivAt
      rw [gradient, gradient, h.fderiv, map_smul]
    have hrot : ∀ (c : ℝ) (v : Plane), rot (c • v) = c • rot v := by
      intro c v
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [rot]
    have e : ∀ x, g (trialV η r f x) * ⟪trialQ η r f x, ∇ φ x⟫ =
        ⟪rot (∇ (G ∘ trialV η r f) x), ∇ φ x⟫ := by
      intro x
      have hP : trialHeight η r f x + ringLevel f = 1 / 2 - trialV η r f x + m := by
        rw [trialV, hm]; ring
      rw [hgrad, hrot, trialQ, hP, real_inner_smul_left, real_inner_smul_left, ha]
      ring
    simp only [e]
    exact integral_rot_gradient hw hφ.contDiff hφ.compact

/-- The pair costs nothing away from the long level sets, proof of Proposition 3.3. -/
theorem BarrierPlace.proof : BarrierPlace.Stmt := by
  intro η hη r hr _ f hf x hx
  have hL := BarrierAsm.isLowHigh_sub hf
  have hg : ∇ (trialHeight η r f) x ≠ 0 := by
    intro h
    have h' : ∇ (trialV η r f) x = 0 := by rw [BarrierAsm.gradient_trialV, h, neg_zero]
    have hrot : rot (0 : Plane) = 0 := by
      have h := BarrierAsm.norm_rot (0 : Plane)
      rwa [norm_zero, norm_eq_zero] at h
    rcases hx with hx | hx
    · exact hx h'
    · exact hx (by rw [trialQ, h', hrot, smul_zero])
  obtain ⟨y, hy, hne⟩ := exists_height_ne hη hr hf hg
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨h, a, ha, b, hb, h1, h2⟩ : ∃ h, ∃ a ∈ Metric.ball x r, ∃ b ∈ Metric.ball x r,
      height f a < h ∧ h < height f b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨h, h1, h2⟩ := exists_between hlt
      exact ⟨h, y, hy, x, hxb, h1, h2⟩
    · obtain ⟨h, h1, h2⟩ := exists_between hlt
      exact ⟨h, x, hxb, y, hy, h1, h2⟩
  have hh : h ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [(height_mem f a).1], by linarith [(height_mem f b).2]⟩
  obtain ⟨-, hcon, hring, hval, hdiam⟩ := (FloodShores.proof _ hL).2 h hh
  obtain ⟨w, hwb, hw⟩ := FloodHeightCross.proof _ hL _ h (convex_ball x r).isPreconnected
    ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
  refine ⟨_, hcon, ⟨w, hwb, hw⟩, hdiam, fun z hz => hring hz, h + ringLevel f, fun z hz => ?_⟩
  have := hval z hz
  linarith

end PlanarASD
