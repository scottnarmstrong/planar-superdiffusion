module

public import PlanarASD.Statements.Background.PDE.Spaces
public import PlanarASD.Proofs.PDE.Spaces.Rot
public import PlanarASD.Proofs.PDE.Spaces.Basic
import PlanarASD.Proofs.PDE.Spaces.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Three facts: the gradient of an `H¹₀` function has mean zero (proof of Lemma 5.2), a constant in
the stream does not change the equation (proof of Lemma 5.3), and the integration by parts for the
smooth part of the stream (proof of Lemma 12.7). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

open Spaces

/-- The mean of the gradient of an `H¹₀` function on a bounded open set is zero. -/
theorem IsH10.integral_grad {U : Set Plane} (hb : Bornology.IsBounded U) {w : Plane → ℝ}
    {r : Plane → Plane} (h : IsH10 U w r) : ∫ x in U, r x = 0 := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨φ, hφ, -, h2⟩ := h.approx
  have key : ∀ i : Fin 2, ∫ x in U, r x i = 0 := by
    intro i
    have hn : ∀ n, MemLp (fun x => ∇ (φ n) x i) 2 (volume.restrict U) := fun n =>
      memLp_apply ((hφ n).memLp_gradient 2 _) i
    have h3 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x i - r x i) 2 (volume.restrict U))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => eLpNorm_apply_le
          (((hφ n).memLp_gradient 2 _).sub h.gradMemLp).aestronglyMeasurable i
    have a := tendsto_integral_mul (g := fun _ => (1 : ℝ)) hn (memLp_apply h.gradMemLp i)
      (memLp_const 1) h3
    simp only [mul_one] at a
    refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ n).gradient_eq_zero_of_notMem hx]; rfl]
    simp only [gradient_apply]
    exact ((hφ n).integral_fderiv_apply _).symm
  have hi : Integrable r (volume.restrict U) := h.gradMemLp.integrable one_le_two
  ext i
  have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
  simp only [PiLp.proj_apply] at this
  rw [← this, key i]
  rfl

/-- A partial derivative of a test function is a test function. -/
theorem IsTest.fderiv_apply {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) (v : Plane) :
    IsTest U fun x => fderiv ℝ φ x v :=
  ⟨(hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const,
    hφ.hasCompactSupport_fderiv_apply v, (tsupport_fderiv_apply_subset ℝ v).trans hφ.support⟩

/-- The mixed derivatives of a test function agree. -/
theorem IsTest.fderiv_fderiv_comm {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable (by simp) x
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiff.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have e : ∀ a b : Plane,
      fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a := fun a b => by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [e, e]
  exact hs.eq w v

/-- The gradient of an `H¹` function is rotation free against test functions, hence orthogonal to
the rotated gradients. -/
theorem IsH10.integral_inner_rot {U : Set Plane} {u w : Plane → ℝ} {p r : Plane → Plane}
    (hu : IsH1 U u p) (hw : IsH10 U w r) : ∫ x in U, ⟪rot (p x), r x⟫ = 0 := by
  obtain ⟨φ, hφ, -, h2⟩ := hw.approx
  have hr : ∀ i : Fin 2, ∀ n, MemLp (fun x => ∇ (φ n) x i) 2 (volume.restrict U) := fun i n =>
    memLp_apply ((hφ n).memLp_gradient 2 _) i
  have hlim : ∀ i : Fin 2,
      Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x i - r x i) 2 (volume.restrict U))
        atTop (𝓝 0) := fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_apply_le
        (((hφ n).memLp_gradient 2 _).sub hw.gradMemLp).aestronglyMeasurable i
  have t : ∀ i j : Fin 2, Tendsto (fun n => ∫ x in U, ∇ (φ n) x j * p x i) atTop
      (𝓝 (∫ x in U, r x j * p x i)) := fun i j =>
    tendsto_integral_mul (hr j) (memLp_apply hw.gradMemLp j) (memLp_apply hu.gradMemLp i) (hlim j)
  have swap : ∀ n, ∫ x in U, ∇ (φ n) x 1 * p x 0 = ∫ x in U, ∇ (φ n) x 0 * p x 1 := by
    intro n
    have a := hu.weakGrad _ ((hφ n).fderiv_apply (EuclideanSpace.single 1 1)) 0
    have b := hu.weakGrad _ ((hφ n).fderiv_apply (EuclideanSpace.single 0 1)) 1
    have c : ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ (φ n) y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 0 1) =
        ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ (φ n) y (EuclideanSpace.single 0 1)) x
          (EuclideanSpace.single 1 1) := by
      simp only [(hφ n).fderiv_fderiv_comm _ (EuclideanSpace.single 1 1)]
    rw [a, b, neg_inj] at c
    simp only [gradient_apply, mul_comm (fderiv ℝ (φ n) _ _)]
    exact c
  have e : ∫ x in U, r x 1 * p x 0 = ∫ x in U, r x 0 * p x 1 :=
    tendsto_nhds_unique (t 0 1) ((t 1 0).congr fun n => (swap n).symm)
  have i1 : Integrable (fun x => r x 1 * p x 0) (volume.restrict U) :=
    (memLp_apply hw.gradMemLp 1).integrable_mul (memLp_apply hu.gradMemLp 0)
  have i2 : Integrable (fun x => r x 0 * p x 1) (volume.restrict U) :=
    (memLp_apply hw.gradMemLp 0).integrable_mul (memLp_apply hu.gradMemLp 1)
  have : ∫ x in U, ⟪rot (p x), r x⟫ = ∫ x in U, (r x 1 * p x 0 - r x 0 * p x 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_rot]
    ring
  rw [this, integral_sub i1 i2, e, sub_self]

namespace Spaces

/-- The integration by parts of `SkewParts.Stmt` for a smooth function `φ`. -/
theorem integral_skew_parts_smooth {U : Set Plane} {φ k η : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hk : ContDiff ℝ 1 k) (hη : IsTest U η) :
    ∫ x, k x * φ x * ⟪rot (∇ φ x), ∇ η x⟫ =
      2⁻¹ * ∫ x, φ x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ := by
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  set F : Plane → ℝ := fun x => k x * φ x ^ 2 with hF
  have hFc : ContDiff ℝ 1 F := hk.mul (hφ.pow 2)
  have hdF : ∀ x v, fderiv ℝ F x v =
      φ x ^ 2 * fderiv ℝ k x v + 2 * k x * φ x * fderiv ℝ φ x v := fun x v => by
    have d1 := (hk.differentiable one_ne_zero x).hasFDerivAt
    have d2 := (hφ.differentiable one_ne_zero x).hasFDerivAt
    have d3 := d1.mul (d2.pow 2)
    change fderiv ℝ (k * fun y => φ y ^ 2) x v = _
    rw [d3.fderiv]
    simp
    ring
  have ibp : ∀ i j : Fin 2, ∫ x, F x * fderiv ℝ (fun y => fderiv ℝ η y (e i)) x (e j) =
      -∫ x, fderiv ℝ F x (e j) * fderiv ℝ η x (e i) := by
    intro i j
    have hg := hη.fderiv_apply (e i)
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
      (f := F) (g := fun y => fderiv ℝ η y (e i)) (v := e j) ?_ ?_ ?_
      (fun x _ => hFc.differentiable one_ne_zero x) (fun x _ => hg.differentiable x)
    · exact (((hFc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hg.continuous).integrable_of_hasCompactSupport hg.compact.mul_left
    · exact (hFc.continuous.mul (hg.continuous_fderiv_apply _)).integrable_of_hasCompactSupport
        (hg.hasCompactSupport_fderiv_apply _).mul_left
    · exact (hFc.continuous.mul hg.continuous).integrable_of_hasCompactSupport hg.compact.mul_left
  have main : ∫ x, fderiv ℝ F x (e 1) * fderiv ℝ η x (e 0) =
      ∫ x, fderiv ℝ F x (e 0) * fderiv ℝ η x (e 1) := by
    have a := ibp 0 1
    have b := ibp 1 0
    have c : ∫ x, F x * fderiv ℝ (fun y => fderiv ℝ η y (e 0)) x (e 1) =
        ∫ x, F x * fderiv ℝ (fun y => fderiv ℝ η y (e 1)) x (e 0) := by
      simp only [hη.fderiv_fderiv_comm _ (e 0) (e 1)]
    rw [a, b, neg_inj] at c
    exact c
  have hci : ∀ i j : Fin 2,
      Integrable fun x => fderiv ℝ F x (e j) * fderiv ℝ η x (e i) := fun i j =>
    (((hFc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hη.continuous_fderiv_apply _)).integrable_of_hasCompactSupport
      (hη.hasCompactSupport_fderiv_apply _).mul_left
  have hzero : ∫ x, (fderiv ℝ F x (e 1) * fderiv ℝ η x (e 0) -
      fderiv ℝ F x (e 0) * fderiv ℝ η x (e 1)) = 0 := by
    rw [integral_sub (hci 0 1) (hci 1 0), main, sub_self]
  set A : Plane → ℝ := fun x => k x * φ x * ⟪rot (∇ φ x), ∇ η x⟫ with hA
  set B : Plane → ℝ := fun x => φ x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ with hB
  have hcφ : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hck : Continuous (∇ k) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hk.continuous_fderiv one_ne_zero)
  have iA : Integrable A := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hk.continuous.mul hφ.continuous).mul
        ((continuous_rot.comp hcφ).inner hη.continuous_gradient)
    · refine hη.hasCompactSupport_gradient.mono fun x hx h0 => hx ?_
      change k x * φ x * ⟪rot (∇ φ x), ∇ η x⟫ = 0
      rw [h0, inner_zero_right, mul_zero]
  have iB : Integrable B := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hφ.continuous.pow 2).mul (hck.inner (continuous_rot.comp hη.continuous_gradient))
    · refine hη.hasCompactSupport_gradient.mono fun x hx h0 => hx ?_
      change φ x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ = 0
      rw [h0, rot_zero, inner_zero_right, mul_zero]
  have hpt : ∀ x, fderiv ℝ F x (e 1) * fderiv ℝ η x (e 0) -
      fderiv ℝ F x (e 0) * fderiv ℝ η x (e 1) = B x - 2 * A x := fun x => by
    have h1 : ⟪∇ k x, rot (∇ η x)⟫ = ∇ k x 1 * ∇ η x 0 - ∇ k x 0 * ∇ η x 1 := by
      rw [real_inner_comm, inner_rot]; ring
    simp only [hA, hB, h1, inner_rot, hdF, gradient_apply, he]
    ring
  simp only [hpt] at hzero
  rw [integral_sub iB (iA.const_mul 2), integral_const_mul] at hzero
  linarith

end Spaces

/-- Integration by parts for the smooth part `k` of the stream. -/
theorem IsH1.integral_skew_parts {U : Set Plane} (hU : IsOpen U) {u k η : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH1 U u p) (hk : ContDiff ℝ 1 k) (hη : IsTest U η) :
    ∫ x in U, k x * u x * ⟪rot (p x), ∇ η x⟫ =
      2⁻¹ * ∫ x in U, u x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ := by
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTest_one_nhds hη.compact hU hη.support
  have hw := hu.mul_cutoff hU hθ
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  obtain ⟨w, hwdef⟩ : ∃ w : Plane → ℝ, w = fun x => θ x * u x := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : Plane → Plane, r = fun x => θ x • p x + u x • ∇ θ x := ⟨_, rfl⟩
  rw [← hwdef, ← hrdef] at hw
  have h1' : Tendsto (fun n => eLpNorm (fun x => φ n x - w x) 2 (volume.restrict U)) atTop
      (𝓝 0) := by rw [hwdef]; exact h1
  have h2' : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - r x) 2 (volume.restrict U)) atTop
      (𝓝 0) := by rw [hrdef]; exact h2
  have hsupp : ∀ x ∉ tsupport η, ∇ η x = 0 := fun x hx => by
    rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, map_zero]
  have hon : ∀ x ∈ tsupport η, w x = u x ∧ r x = p x := fun x hx => by
    have a : θ x = 1 := (hθ1 x hx).self_of_nhds
    have b : ∇ θ x = 0 := by
      rw [gradient, (hθ1 x hx).fderiv_eq, fderiv_const_apply, map_zero]
    simp [hwdef, hrdef, a, b]
  have hck : Continuous (∇ k) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hk.continuous_fderiv one_ne_zero)
  obtain ⟨X, hX⟩ : ∃ X : Plane → Plane, X = fun x => k x • ∇ η x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Plane → ℝ, Y = fun x => ⟪∇ k x, rot (∇ η x)⟫ := ⟨_, rfl⟩
  have hXc : Continuous X := by
    rw [hX]; exact hk.continuous.smul hη.continuous_gradient
  have hXs : HasCompactSupport X := by
    refine hη.hasCompactSupport_gradient.mono fun x hx h0 => hx ?_
    rw [hX]
    change k x • ∇ η x = 0
    rw [h0, smul_zero]
  have hYc : Continuous Y := by
    rw [hY]; exact hck.inner (continuous_rot.comp hη.continuous_gradient)
  have hYs : HasCompactSupport Y := by
    refine hη.hasCompactSupport_gradient.mono fun x hx h0 => hx ?_
    rw [hY]
    change ⟪∇ k x, rot (∇ η x)⟫ = 0
    rw [h0, rot_zero, inner_zero_right]
  obtain ⟨MX, hMX⟩ := hXs.exists_bound_of_continuous hXc
  obtain ⟨MY, hMY⟩ := hYs.exists_bound_of_continuous hYc
  have mφ : ∀ n, MemLp (φ n) 2 (volume.restrict U) := fun n => (hφ n).memLp 2 _
  have mg : ∀ n, MemLp (∇ (φ n)) 2 (volume.restrict U) := fun n => (hφ n).memLp_gradient 2 _
  have left : Tendsto (fun n => ∫ x in U, φ n x * ⟪rot (∇ (φ n) x), X x⟫) atTop
      (𝓝 (∫ x in U, w x * ⟪rot (r x), X x⟫)) := by
    have m : ∀ g : Plane → Plane, MemLp g 2 (volume.restrict U) →
        MemLp (fun x => ⟪rot (g x), X x⟫) 2 (volume.restrict U) := fun g hg => by
      refine hg.of_le_mul (c := MX) ((continuous_rot.comp_aestronglyMeasurable
        hg.aestronglyMeasurable).inner hXc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [mul_comm]
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (by rw [norm_rot]; exact mul_le_mul_of_nonneg_left (hMX x) (norm_nonneg _))
    have t : Tendsto (fun n => eLpNorm (fun x => ⟪rot (∇ (φ n) x), X x⟫ - ⟪rot (r x), X x⟫) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_norm_le
        (f := fun n x => ⟪rot (∇ (φ n) x), X x⟫ - ⟪rot (r x), X x⟫)
        (g := fun n x => ∇ (φ n) x - r x) MX (fun n => ((m _ (mg n)).sub
        (m r hw.gradMemLp)).aestronglyMeasurable) (fun n x => ?_) h2'
      rw [← inner_sub_left, ← rot_sub, mul_comm]
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (by rw [norm_rot]; exact mul_le_mul_of_nonneg_left (hMX x) (norm_nonneg _))
    have l1 : Tendsto (fun n => (mφ n).toLp (φ n)) atTop (𝓝 (hw.memLp.toLp w)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ mφ w hw.memLp).2 h1'
    have l2 : Tendsto (fun n => (m _ (mg n)).toLp _) atTop
        (𝓝 ((m r hw.gradMemLp).toLp _)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => m _ (mg n)) _ (m r hw.gradMemLp)).2 t
    have l := Filter.Tendsto.inner (𝕜 := ℝ) l1 l2
    have key : ∀ (a b : Plane → ℝ) (ha : MemLp a 2 (volume.restrict U))
        (hb : MemLp b 2 (volume.restrict U)),
        ⟪ha.toLp a, hb.toLp b⟫ = ∫ x in U, a x * b x := fun a b ha hb => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x e1 e2
      simp [e1, e2, mul_comm]
    simpa only [key] using l
  have right : Tendsto (fun n => ∫ x in U, φ n x * (φ n x * Y x)) atTop
      (𝓝 (∫ x in U, w x * (w x * Y x))) := by
    have m : ∀ g : Plane → ℝ, MemLp g 2 (volume.restrict U) →
        MemLp (fun x => g x * Y x) 2 (volume.restrict U) := fun g hg => by
      refine hg.of_le_mul (c := MY) (hg.aestronglyMeasurable.mul hYc.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMY x) (norm_nonneg _)
    have t : Tendsto (fun n => eLpNorm (fun x => φ n x * Y x - w x * Y x) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_norm_le (f := fun n x => φ n x * Y x - w x * Y x)
        (g := fun n x => φ n x - w x) MY (fun n => ((m _ (mφ n)).sub
        (m w hw.memLp)).aestronglyMeasurable) (fun n x => ?_) h1'
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMY x) (norm_nonneg _)
    have l1 : Tendsto (fun n => (mφ n).toLp (φ n)) atTop (𝓝 (hw.memLp.toLp w)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ mφ w hw.memLp).2 h1'
    have l2 : Tendsto (fun n => (m _ (mφ n)).toLp _) atTop (𝓝 ((m w hw.memLp).toLp _)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => m _ (mφ n)) _ (m w hw.memLp)).2 t
    have l := Filter.Tendsto.inner (𝕜 := ℝ) l1 l2
    have key : ∀ (a b : Plane → ℝ) (ha : MemLp a 2 (volume.restrict U))
        (hb : MemLp b 2 (volume.restrict U)),
        ⟪ha.toLp a, hb.toLp b⟫ = ∫ x in U, a x * b x := fun a b ha hb => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x e1 e2
      simp [e1, e2, mul_comm]
    simpa only [key] using l
  have eq : ∀ n, ∫ x in U, φ n x * ⟪rot (∇ (φ n) x), X x⟫ =
      2⁻¹ * ∫ x in U, φ n x * (φ n x * Y x) := by
    intro n
    have s := integral_skew_parts_smooth (U := U)
      ((hφ n).contDiff.of_le (by exact_mod_cast le_top)) hk hη
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hφ n).eq_zero_of_notMem hx, zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hφ n).eq_zero_of_notMem hx, zero_mul]]
    have a : (fun x => φ n x * ⟪rot (∇ (φ n) x), X x⟫) =
        fun x => k x * φ n x * ⟪rot (∇ (φ n) x), ∇ η x⟫ := by
      funext x; simp only [hX, real_inner_smul_right]; ring
    have b : (fun x => φ n x * (φ n x * Y x)) =
        fun x => φ n x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ := by
      funext x; simp only [hY]; ring
    rw [a, b, s]
  have lim := tendsto_nhds_unique left ((right.const_mul 2⁻¹).congr fun n => (eq n).symm)
  have a : ∫ x in U, k x * u x * ⟪rot (p x), ∇ η x⟫ = ∫ x in U, w x * ⟪rot (r x), X x⟫ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hX, (hon x hx).1, (hon x hx).2, real_inner_smul_right]; ring
    · simp [hX, hsupp x hx]
  have b : ∫ x in U, u x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ = ∫ x in U, w x * (w x * Y x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hY, (hon x hx).1]; ring
    · simp [hY, hsupp x hx, rot_zero]
  rw [a, b, lim]

/-- The gradient of an `H¹₀` function has mean zero. -/
theorem H10MeanGrad.proof : H10MeanGrad.Stmt :=
  fun _ _ hb _ _ h => h.integral_grad hb

/-- A constant in the stream does not change the equation. -/
theorem ConstantSkew.proof : ConstantSkew.Stmt :=
  fun _ _ _ _ _ _ hu hw => hw.integral_inner_rot hu

/-- Integration by parts for the smooth part of the stream. -/
theorem SkewParts.proof : SkewParts.Stmt :=
  fun _ hU _ _ _ _ hu hk hη => hu.integral_skew_parts hU hk hη

end PlanarASD
