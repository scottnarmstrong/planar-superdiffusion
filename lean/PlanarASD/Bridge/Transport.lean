module

public import PlanarASD.Proofs.PDE.Spaces.Basic
public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The bridge between `H¹`, `H¹₀` of `PlanarASD` (on the Euclidean plane) and `H1Function`,
`H10Function` of CoarseGraining (on `Fin 2 → ℝ`), along `WithLp.toLp`. Only the files of
`PlanarASD/Bridge/` import that library. -/

@[expose] public section

open MeasureTheory Filter Topology Set Homogenization
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

open Spaces

namespace Bridge

/-- A set of the plane, seen in the carrier `Fin 2 → ℝ` of the library. -/
def vecSet (U : Set Plane) : Set (Vec 2) := WithLp.toLp 2 ⁻¹' U

theorem measurableEmbedding_toLp :
    MeasurableEmbedding (WithLp.toLp 2 : Vec 2 → Plane) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding

theorem measurableEmbedding_ofLp :
    MeasurableEmbedding (WithLp.ofLp : Plane → Vec 2) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding

theorem measurePreserving_toLp (U : Set Plane) :
    MeasurePreserving (WithLp.toLp 2 : Vec 2 → Plane) (volume.restrict (vecSet U))
      (volume.restrict U) :=
  (PiLp.volume_preserving_toLp (Fin 2)).restrict_preimage_emb measurableEmbedding_toLp U

theorem measurePreserving_ofLp (U : Set Plane) :
    MeasurePreserving (WithLp.ofLp : Plane → Vec 2) (volume.restrict U)
      (volume.restrict (vecSet U)) := by
  have h := (PiLp.volume_preserving_ofLp (Fin 2)).restrict_preimage_emb measurableEmbedding_ofLp
    (vecSet U)
  have e : (WithLp.ofLp : Plane → Vec 2) ⁻¹' vecSet U = U := by
    ext x; simp [vecSet]
  rwa [e] at h

theorem setIntegral_vecSet (U : Set Plane) (f : Plane → ℝ) :
    ∫ y in vecSet U, f (WithLp.toLp 2 y) = ∫ x in U, f x :=
  (measurePreserving_toLp U).integral_comp measurableEmbedding_toLp f

theorem eLpNorm_vecSet {U : Set Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm (fun y => f (WithLp.toLp 2 y)) 2 (volume.restrict (vecSet U)) =
      eLpNorm f 2 (volume.restrict U) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_toLp U)

/-- The linear identification `Fin 2 → ℝ ≃ Plane`. -/
noncomputable def toPlane : Vec 2 ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

theorem fderiv_comp_toLp (φ : Plane → ℝ) (y : Vec 2) (i : Fin 2) :
    fderiv ℝ (fun z : Vec 2 => φ (WithLp.toLp 2 z)) y (basisVec i) =
      fderiv ℝ φ (WithLp.toLp 2 y) (EuclideanSpace.single i 1) := by
  have h : fderiv ℝ (φ ∘ toPlane) y = (fderiv ℝ φ (toPlane y)).comp
      (toPlane : Vec 2 →L[ℝ] Plane) := toPlane.comp_right_fderiv
  exact congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (basisVec i)) h

/-- A test function of the plane, seen as a test function of the library. -/
theorem isTest_comp_toLp {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec 2 => φ (WithLp.toLp 2 y)) ∧
      HasCompactSupport (fun y : Vec 2 => φ (WithLp.toLp 2 y)) ∧
      tsupport (fun y : Vec 2 => φ (WithLp.toLp 2 y)) ⊆ vecSet U :=
  ⟨hφ.contDiff.comp toPlane.contDiff, hφ.compact.comp_homeomorph toPlane.toHomeomorph,
    fun _ hy => hφ.support (tsupport_comp_subset_preimage φ toPlane.continuous hy)⟩

/-- A test function of the library, seen as a test function of the plane. -/
theorem isTest_comp_ofLp {U : Set Plane} {φ : Vec 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ vecSet U) :
    IsTest U (fun x : Plane => φ (WithLp.ofLp x)) :=
  ⟨hφ.comp toPlane.symm.contDiff, hc.comp_homeomorph toPlane.symm.toHomeomorph,
    fun x hx => by
      have h : toPlane (toPlane.symm x) ∈ U :=
        hs (tsupport_comp_subset_preimage φ toPlane.symm.continuous hx)
      rwa [toPlane.apply_symm_apply] at h⟩

/-- `H¹` of the plane gives `H1Function` of the library. -/
noncomputable def toH1 {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p) :
    H1Function (vecSet U) where
  toFun y := u (WithLp.toLp 2 y)
  grad y i := p (WithLp.toLp 2 y) i
  memL2 := h.memLp.comp_measurePreserving (measurePreserving_toLp U)
  gradMemL2 i := (memLp_apply h.gradMemLp i).comp_measurePreserving (measurePreserving_toLp U)
  hasWeakGradient i φ hφ hc hs := by
    have ht := isTest_comp_ofLp (U := U) hφ hc hs
    have key := h.weakGrad _ ht i
    have e1 := setIntegral_vecSet U fun x =>
      u x * fderiv ℝ (fun x : Plane => φ (WithLp.ofLp x)) x (EuclideanSpace.single i 1)
    have e2 := setIntegral_vecSet U fun x => p x i * φ (WithLp.ofLp x)
    rw [key, ← e2] at e1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) e1
    simp only [← fderiv_comp_toLp]

/-- `H1Function` of the library gives `H¹` of the plane. -/
theorem isH1_of {U : Set Plane} (v : H1Function (vecSet U)) :
    IsH1 U (fun x => v.toFun (WithLp.ofLp x))
      (fun x => WithLp.toLp 2 (v.grad (WithLp.ofLp x))) where
  memLp := v.memL2.comp_measurePreserving (measurePreserving_ofLp U)
  gradMemLp := MemLp.of_eval_piLp fun i =>
    (v.gradMemL2 i).comp_measurePreserving (measurePreserving_ofLp U)
  weakGrad φ hφ i := by
    obtain ⟨h1, h2, h3⟩ := isTest_comp_toLp hφ
    have key := v.hasWeakGradient i _ h1 h2 h3
    simp only [fderiv_comp_toLp] at key
    rw [← setIntegral_vecSet U, ← setIntegral_vecSet U]
    exact key

/-- `H¹₀` of the plane gives `H10Function` of the library. -/
noncomputable def toH10 {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    H10Function (vecSet U) where
  toH1Function := toH1 h.toIsH1
  approx n y := h.approx.choose n (WithLp.toLp 2 y)
  approx_smooth n := (isTest_comp_toLp (h.approx.choose_spec.1 n)).1
  approx_hasCompactSupport n := (isTest_comp_toLp (h.approx.choose_spec.1 n)).2.1
  approx_support_subset n := (isTest_comp_toLp (h.approx.choose_spec.1 n)).2.2
  tendsto_approx := by
    refine h.approx.choose_spec.2.1.congr fun n => ?_
    have hm := ((h.approx.choose_spec.1 n).memLp 2 (volume.restrict U)).sub h.memLp
    exact (eLpNorm_vecSet hm.aestronglyMeasurable).symm
  tendsto_approx_grad i := by
    have hm : ∀ n, MemLp (fun x => ∇ (h.approx.choose n) x - p x) 2 (volume.restrict U) :=
      fun n => ((h.approx.choose_spec.1 n).memLp_gradient 2 (volume.restrict U)).sub h.gradMemLp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      h.approx.choose_spec.2.2 (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_apply_le (hm n).aestronglyMeasurable i)
    rw [← eLpNorm_vecSet (memLp_apply (hm n) i).aestronglyMeasurable]
    refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [PiLp.sub_apply, gradient_apply, fderiv_comp_toLp, toH1]

/-- `H10Function` of the library gives `H¹₀` of the plane. -/
theorem isH10_of {U : Set Plane} (v : H10Function (vecSet U)) :
    IsH10 U (fun x => v.toH1Function.toFun (WithLp.ofLp x))
      (fun x => WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x))) := by
  have h1 := isH1_of v.toH1Function
  have ht : ∀ n, IsTest U (fun x : Plane => v.approx n (WithLp.ofLp x)) := fun n =>
    isTest_comp_ofLp (v.approx_smooth n) (v.approx_hasCompactSupport n)
      (v.approx_support_subset n)
  refine IsH10.of_tendsto_test ht h1.memLp h1.gradMemLp ?_ ?_
  · refine v.tendsto_approx.congr fun n => ?_
    have hm := ((ht n).memLp 2 (volume.restrict U)).sub h1.memLp
    exact (eLpNorm_vecSet hm.aestronglyMeasurable)
  · have hm : ∀ n, MemLp (fun x => ∇ (fun x : Plane => v.approx n (WithLp.ofLp x)) x -
        WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x))) 2 (volume.restrict U) :=
      fun n => ((ht n).memLp_gradient 2 (volume.restrict U)).sub h1.gradMemLp
    have hi : ∀ i : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
        (∇ (fun x : Plane => v.approx n (WithLp.ofLp x)) x -
          WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x))) i) 2 (volume.restrict U))
        atTop (𝓝 0) := fun i => by
      refine (v.tendsto_approx_grad i).congr fun n => ?_
      rw [← eLpNorm_vecSet (memLp_apply (hm n) i).aestronglyMeasurable]
      refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [PiLp.sub_apply, gradient_apply, ← fderiv_comp_toLp]
    have hsum := (hi 0).add (hi 1)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => ?_
    have c0 := (memLp_apply (hm n) 0).norm
    have c1 := (memLp_apply (hm n) 1).norm
    refine le_trans (eLpNorm_mono_real (g := fun x =>
      ‖(∇ (fun x : Plane => v.approx n (WithLp.ofLp x)) x -
          WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x))) 0‖ +
      ‖(∇ (fun x : Plane => v.approx n (WithLp.ofLp x)) x -
          WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x))) 1‖)
      (hm n).aestronglyMeasurable fun x => ?_) ?_
    · generalize ∇ (fun x : Plane => v.approx n (WithLp.ofLp x)) x -
        WithLp.toLp 2 (v.toH1Function.grad (WithLp.ofLp x)) = z
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
    · refine le_trans (eLpNorm_add_le one_le_two) (le_of_eq ?_)
      rw [eLpNorm_norm _ (memLp_apply (hm n) 0).aestronglyMeasurable,
        eLpNorm_norm _ (memLp_apply (hm n) 1).aestronglyMeasurable]

end Bridge

end PlanarASD
