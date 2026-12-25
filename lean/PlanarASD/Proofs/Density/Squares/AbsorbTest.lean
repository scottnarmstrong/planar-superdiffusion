module

public import PlanarASD.Defs.LocalConstants
public import PlanarASD.Proofs.Density.Squares.CutOff
import PlanarASD.Proofs.PDE.Spaces.Cutoff
import PlanarASD.Proofs.PDE.Spaces.Skew
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Lemma 12.7: the equation tested with `χ² w`, and the bounds for its first two terms. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Squares

/-- The equation of `w` tested with `χ² w`, the short and the long part of the stream apart. -/
theorem absorb_test {m : ℕ} {a d ν H : ℝ} (hd0 : 0 < d) (ha0 : 0 ≤ a) (ham : a < m)
    (ψ : C(Plane, ℝ)) (w : Plane → ℝ) (p : Plane → Plane)
    (hw : IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p)
    (k Ys : Plane → ℝ) (hk : ContDiff ℝ 1 k) (hYs : Continuous Ys)
    (hsum : ∀ x, ψ x = k x + Ys x) :
    ∫ x in openSquare 0 (2 * m), cutOff a d x ^ 2 * (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) =
        -(2 * ν * ∫ x in openSquare 0 (2 * m), w x * ⟪p x, cutField a d x⟫) -
          (∫ x in openSquare 0 (2 * m), w x ^ 2 * ⟪∇ k x, rot (cutField a d x)⟫) +
          2 * ∫ x in openSquare 0 (2 * m), ⟪(Ys x * w x) • rot (cutField a d x), p x⟫ ∧
      IntegrableOn (fun x => cutOff a d x ^ 2 * (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2))
        (openSquare 0 (2 * m)) := by
  set Λm := openSquare (0 : Plane) (2 * m) with hΛm
  set V := cutField a d with hV
  have hΛo : IsOpen Λm := InverseAsm.isOpen_openSquare _ _
  have hm0 : (0 : ℝ) < 2 * m := by linarith
  have hΛfin : IsFiniteMeasure (volume.restrict Λm) := InverseAsm.isFiniteMeasure_square 0 hm0
  have hwL : MemLp w 2 (volume.restrict Λm) := hw.memLp
  have hpL : MemLp p 2 (volume.restrict Λm) := hw.gradMemLp
  obtain ⟨K1, K2, hK1, hK2, hcut⟩ := exists_cutField_bounds
  have hVb : ∀ x, ‖V x‖ ≤ K1 / d := (hcut a d hd0).1
  have hVc : Continuous V := continuous_cutField a d hd0
  set e : Plane → ℝ := fun x => H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2 with he
  have hwi : Integrable (fun x => w x ^ 2) (volume.restrict Λm) := hwL.integrable_sq
  have hpi : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict Λm) :=
    hpL.integrable_norm_pow two_ne_zero
  have hei : Integrable e (volume.restrict Λm) := (hwi.const_mul _).add (hpi.const_mul _)
  set η : Plane → ℝ := fun x => cutOff a d x ^ 2 with hη
  have hηt : IsTest Λm η := isTest_cutOff_sq hd0 ha0 ham
  have hgη : ∀ x, ∇ η x = (2 : ℝ) • V x := gradient_cutOff_sq a d
  have hcpt : IsCompact (closedSquare (0 : Plane) (2 * m)) :=
    InverseAsm.isCompact_closedSquare _ _
  have hbdd : ∀ g : Plane → ℝ, Continuous g → ∀ f : Plane → ℝ, Integrable f (volume.restrict Λm) →
      Integrable (fun x => g x * f x) (volume.restrict Λm) := by
    intro g hg f hf
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg.continuousOn
    refine hf.bdd_mul (c := C) hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)] with x hx
    exact hC x (InverseAsm.openSquare_subset_closed _ _ hx)
  have hVL : ∀ f : Plane → Plane, MemLp f 2 (volume.restrict Λm) →
      Integrable (fun x => w x * ⟪f x, V x⟫) (volume.restrict Λm) := by
    intro f hf
    have hwV : MemLp (fun x => w x • V x) 2 (volume.restrict Λm) := by
      refine MemLp.of_le_mul (g := w) (c := K1 / d) hwL
        (hwL.aestronglyMeasurable.smul hVc.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _)
    refine (InverseAsm.integrable_inner hf hwV).congr (.of_forall fun x => ?_)
    change ⟪f x, w x • V x⟫ = w x * ⟪f x, V x⟫
    rw [real_inner_smul_right]
  have hJp : MemLp (fun x => rot (p x)) 2 (volume.restrict Λm) := Resolvent.memLp_rot hpL
  have i1 := hVL p hpL
  have i2 := hbdd k hk.continuous _ (hVL _ hJp)
  have i3 := hbdd Ys hYs _ (hVL _ hJp)
  have i4 : Integrable (fun x => η x * e x) (volume.restrict Λm) :=
    hbdd η (hηt.contDiff.continuous) e hei
  have cut := hw.toIsH1.mul_cutoff hΛo hηt
  have heq := hw.eqn _ _ cut
  have eL : ∀ x, ⟪flux ν ψ p x, η x • p x + w x • ∇ η x⟫ =
      ν * (η x * ‖p x‖ ^ 2) + (2 * ν) * (w x * ⟪p x, V x⟫) +
        (2 * (k x * (w x * ⟪rot (p x), V x⟫)) + 2 * (Ys x * (w x * ⟪rot (p x), V x⟫))) := by
    intro x
    rw [inner_add_right, real_inner_smul_right, Resolvent.inner_flux_self, hgη, smul_smul,
      real_inner_smul_right, Resolvent.inner_flux, hsum x]
    ring
  have eR : ∀ x, -(H⁻¹ * w x) * (η x * w x) = -(H⁻¹ * (η x * w x ^ 2)) := fun x => by ring
  simp only [eL, eR] at heq
  have j1 : Integrable (fun x => ν * (η x * ‖p x‖ ^ 2)) (volume.restrict Λm) :=
    (hbdd η hηt.contDiff.continuous _ hpi).const_mul ν
  have j2 : Integrable (fun x => (2 * ν) * (w x * ⟪p x, V x⟫)) (volume.restrict Λm) :=
    i1.const_mul _
  have j3 : Integrable (fun x => 2 * (k x * (w x * ⟪rot (p x), V x⟫)))
      (volume.restrict Λm) := i2.const_mul _
  have j4 : Integrable (fun x => 2 * (Ys x * (w x * ⟪rot (p x), V x⟫)))
      (volume.restrict Λm) := i3.const_mul _
  have j5 : Integrable (fun x => H⁻¹ * (η x * w x ^ 2)) (volume.restrict Λm) :=
    (hbdd η hηt.contDiff.continuous _ hwi).const_mul _
  have j12 : Integrable (fun x => ν * (η x * ‖p x‖ ^ 2) + (2 * ν) * (w x * ⟪p x, V x⟫))
      (volume.restrict Λm) := j1.add j2
  have j34 : Integrable (fun x => 2 * (k x * (w x * ⟪rot (p x), V x⟫)) +
      2 * (Ys x * (w x * ⟪rot (p x), V x⟫))) (volume.restrict Λm) := j3.add j4
  rw [integral_add j12 j34, integral_add j1 j2, integral_add j3 j4, integral_neg] at heq
  have esum : ∫ x in Λm, η x * e x = (∫ x in Λm, H⁻¹ * (η x * w x ^ 2)) +
      ∫ x in Λm, ν * (η x * ‖p x‖ ^ 2) := by
    rw [← integral_add j5 j1]
    exact integral_congr_ae (.of_forall fun x => by simp only [he]; ring)
  have eskew : ∫ x in Λm, 2 * (k x * (w x * ⟪rot (p x), V x⟫)) =
      ∫ x in Λm, w x ^ 2 * ⟪∇ k x, rot (V x)⟫ := by
    have h := IsH1.integral_skew_parts hΛo hw.toIsH1 hk hηt
    have e1 : ∀ x, k x * w x * ⟪rot (p x), ∇ η x⟫ = 2 * (k x * (w x * ⟪rot (p x), V x⟫)) :=
      fun x => by rw [hgη, real_inner_smul_right]; ring
    have e2 : ∀ x, w x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ = 2 * (w x ^ 2 * ⟪∇ k x, rot (V x)⟫) :=
      fun x => by rw [hgη, Resolvent.rot_smul, real_inner_smul_right]; ring
    simp only [e1, e2] at h
    rw [h, integral_const_mul 2 fun x => w x ^ 2 * ⟪∇ k x, rot (V x)⟫]
    ring
  have eG : ∫ x in Λm, 2 * (Ys x * (w x * ⟪rot (p x), V x⟫)) =
      -(2 * ∫ x in Λm, ⟪(Ys x * w x) • rot (V x), p x⟫) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change 2 * (Ys x * (w x * ⟪rot (p x), V x⟫)) = -(2 * ⟪(Ys x * w x) • rot (V x), p x⟫)
    rw [real_inner_smul_left, Resolvent.inner_rot_left]
    ring
  rw [eskew, eG, integral_const_mul (2 * ν)] at heq
  refine ⟨?_, i4⟩
  change ∫ x in Λm, η x * e x = _
  rw [esum]
  linarith

/-- The first term of the right side. -/
theorem absorb_T1 {U : Set Plane} {ν b E : ℝ} {w : Plane → ℝ} {p V : Plane → Plane}
    (hwU : MemLp w 2 (volume.restrict U)) (hpU : MemLp p 2 (volume.restrict U))
    (hVc : Continuous V) (hVb : ∀ x, ‖V x‖ ≤ b) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hpE : ν * ∫ x in U, ‖p x‖ ^ 2 ≤ E) :
    |2 * ν * ∫ x in U, w x * ⟪p x, V x⟫| ≤ 2 * b * (√(∫ x in U, w x ^ 2) * √E) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hVb 0)
  set W := ∫ x in U, w x ^ 2 with hW
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hwV : MemLp (fun x => w x • V x) 2 (volume.restrict U) := by
    refine MemLp.of_le_mul (g := w) (c := b) hwU
      (hwU.aestronglyMeasurable.smul hVc.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _)
  have h1 := InverseAsm.abs_integral_inner_le hpU hwV
  have h2 : ∫ x in U, ⟪p x, w x • V x⟫ = ∫ x in U, w x * ⟪p x, V x⟫ :=
    integral_congr_ae (.of_forall fun x => real_inner_smul_right _ _ _)
  rw [h2] at h1
  have h3 : √(∫ x in U, ‖w x • V x‖ ^ 2) ≤ b * √W := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hb0 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hW0, hW, ← integral_const_mul]
    refine integral_mono (hwV.integrable_norm_pow two_ne_zero) (hwU.integrable_sq.const_mul _)
      fun x => ?_
    have h4 : ‖w x • V x‖ ≤ b * |w x| := by
      rw [norm_smul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hVb x) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans_eq ?_
    rw [mul_pow, sq_abs]
  have h5 : ν * √(∫ x in U, ‖p x‖ ^ 2) ≤ √E := by
    have h6 : 0 ≤ ∫ x in U, ‖p x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt h6, sq, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hν0.le h6) hν1).trans hpE
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν)]
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3
    (Real.sqrt_nonneg _))) (by positivity)).trans ?_
  have e1 : 2 * ν * (√(∫ x in U, ‖p x‖ ^ 2) * (b * √W)) =
      2 * b * (√W * (ν * √(∫ x in U, ‖p x‖ ^ 2))) := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _))
    (by positivity)

/-- The second term of the right side. -/
theorem absorb_T2 {U : Set Plane} (hU : MeasurableSet U) {w : Plane → ℝ} {g V : Plane → Plane}
    (hwU : MemLp w 2 (volume.restrict U)) {Bg b : ℝ} (hg : ∀ x ∈ U, ‖g x‖ ≤ Bg)
    (hVb : ∀ x, ‖V x‖ ≤ b) (hBg : 0 ≤ Bg) :
    |∫ x in U, w x ^ 2 * ⟪g x, rot (V x)⟫| ≤ Bg * b * ∫ x in U, w x ^ 2 := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hwU.integrable_sq.const_mul _) ?_
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  rw [Resolvent.norm_rot]
  exact mul_le_mul (hg x hx) (hVb x) (norm_nonneg _) hBg

end PlanarASD.Squares
