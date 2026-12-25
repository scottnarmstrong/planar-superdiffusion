module

public import PlanarASD.Defs.Sobolev
public import PlanarASD.Defs.Square
import Mathlib.Analysis.Calculus.MeanValue
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.SquareCutoff
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.PDE.Spaces.Product
import PlanarASD.Proofs.PDE.Spaces.Skew

/-! # The integration by parts of Lemma 11.2(ii)

For `CellNormSkew`: `∫_B H J∇w·∇v = ∫_B w ∇H·J∇v` if `v ∈ H¹₀(B)` or `H = 0` on `∂B`.
The function `H` is `C¹` inside `B` only. For a test function `v` the identity is the background
statement `SkewParts` for the two functions `w ± 1/2`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.BCells

open InverseAsm

variable {U : Set Plane}

private theorem memLp_bdd_smul {κ : Measure Plane} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : Plane → ℝ} {f : Plane → E} {c : ℝ} (hk : AEStronglyMeasurable k κ)
    (hf : MemLp f 2 κ) (hc : ∀ᵐ x ∂κ, |k x| ≤ c) : MemLp (fun x => k x • f x) 2 κ := by
  refine hf.of_le_mul (c := c) (hk.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hc] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem memLp_smul_bdd {κ : Measure Plane} {f : Plane → ℝ} {G : Plane → Plane} {c : ℝ}
    (hG : AEStronglyMeasurable G κ) (hf : MemLp f 2 κ) (hc : ∀ᵐ x ∂κ, ‖G x‖ ≤ c) :
    MemLp (fun x => f x • G x) 2 κ := by
  refine hf.of_le_mul (c := c) (hf.aestronglyMeasurable.smul hG) ?_
  filter_upwards [hc] with x hx
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem continuousOn_gradient {k : Plane → ℝ} (hU : IsOpen U) (hk : ContDiffOn ℝ 1 k U) :
    ContinuousOn (∇ k) U :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
    (hk.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- For a test function: `∫ k J∇f·∇η = ∫ f ∇k·J∇η`. -/
private theorem skew_test (hU : IsOpen U) (hb : Bornology.IsBounded U) {f k η : Plane → ℝ}
    {p : Plane → Plane} (hf : IsH1 U f p) (hk : ContDiff ℝ 1 k) (hη : IsTest U η) :
    ∫ x in U, k x * ⟪rot (p x), ∇ η x⟫ = ∫ x in U, f x * ⟪∇ k x, rot (∇ η x)⟫ := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have hc : ∀ c : ℝ, IsH1 U (fun x => f x + c) p := fun c => by
    have := hf.add (IsH1.const (U := U) c)
    simpa using! this
  have hdη : Continuous (∇ η) := Resolvent.continuous_gradient hη.contDiff
  have hcη := Resolvent.hasCompactSupport_gradient hη
  have hdk : Continuous (∇ k) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hk.continuous_fderiv one_ne_zero)
  -- the two weights are bounded
  have hX : Continuous fun x => k x • ∇ η x := hk.continuous.smul hdη
  obtain ⟨c₁, h1⟩ := (hcη.smul_left (f := k)).exists_bound_of_continuous hX
  have hY : Continuous fun x => ⟪∇ k x, rot (∇ η x)⟫ := hdk.inner (continuous_rot.comp hdη)
  have hYc : HasCompactSupport fun x => ⟪∇ k x, rot (∇ η x)⟫ :=
    hcη.mono fun x hx => by
      contrapose! hx
      simp only [Function.mem_support, not_not] at hx ⊢
      rw [hx]
      have : rot (0 : Plane) = 0 := by simpa using rot_smul 0 (0 : Plane)
      rw [this, inner_zero_right]
  obtain ⟨c₂, h2⟩ := hYc.exists_bound_of_continuous hY
  have m1 : MemLp (fun x => ⟪rot (p x), k x • ∇ η x⟫) 2 (volume.restrict U) := by
    refine (memLp_rot hf.gradMemLp).of_le_mul (c := c₁)
      ((memLp_rot hf.gradMemLp).aestronglyMeasurable.inner hX.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _))
  have i1 : ∀ c : ℝ, Integrable (fun x => (f x + c) * ⟪rot (p x), k x • ∇ η x⟫)
      (volume.restrict U) := fun c => (hc c).memLp.integrable_mul m1
  have i2 : ∀ c : ℝ, Integrable (fun x => (f x + c) ^ 2 * ⟪∇ k x, rot (∇ η x)⟫)
      (volume.restrict U) := fun c =>
    (hc c).memLp.integrable_sq.mul_bdd (c := c₂) hY.aestronglyMeasurable (.of_forall h2)
  have e := fun c : ℝ => IsH1.integral_skew_parts hU (hc c) hk hη
  have e1 : ∀ c : ℝ, ∫ x in U, k x * (f x + c) * ⟪rot (p x), ∇ η x⟫ =
      ∫ x in U, (f x + c) * ⟪rot (p x), k x • ∇ η x⟫ := fun c =>
    integral_congr_ae (.of_forall fun x => by simp only [inner_smul_right]; ring)
  have h3 := e (1 / 2)
  have h4 := e (-(1 / 2))
  rw [e1] at h3 h4
  have h5 : ∫ x in U, k x * ⟪rot (p x), ∇ η x⟫ =
      (∫ x in U, (f x + 1 / 2) * ⟪rot (p x), k x • ∇ η x⟫) -
        ∫ x in U, (f x + -(1 / 2)) * ⟪rot (p x), k x • ∇ η x⟫ := by
    rw [← integral_sub (i1 _) (i1 _)]
    exact integral_congr_ae (.of_forall fun x => by simp only [inner_smul_right]; ring)
  have h6 : 2 * ∫ x in U, f x * ⟪∇ k x, rot (∇ η x)⟫ =
      (∫ x in U, (f x + 1 / 2) ^ 2 * ⟪∇ k x, rot (∇ η x)⟫) -
        ∫ x in U, (f x + -(1 / 2)) ^ 2 * ⟪∇ k x, rot (∇ η x)⟫ := by
    rw [← integral_sub (i2 _) (i2 _), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [h5, h3, h4]
  linarith

/-- If `χ` is a test function in `U` and `H` is `C¹` in `U`, then `χ H` is `C¹` in the plane. -/
theorem contDiff_mul_cutoff (hU : IsOpen U) {χ H : Plane → ℝ} (hχ : IsTest U χ)
    (hH : ContDiffOn ℝ 1 H U) : ContDiff ℝ 1 fun x => χ x * H x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt.mul
      (hH.contDiffAt (hU.mem_nhds hx))
  · have h0 : (fun x => χ x * H x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hχ.support h)]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem gradient_congr {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[𝓝 x] g) : ∇ f x = ∇ g x := by
  rw [gradient, gradient, h.fderiv_eq]

/-- `∫_U H J∇f·∇v = ∫_U f ∇H·J∇v` for `v ∈ H¹₀(U)`. -/
theorem skew_parts_H10 (hU : IsOpen U) (hb : Bornology.IsBounded U) {f v H : Plane → ℝ}
    {p q : Plane → Plane} (hf : IsH1 U f p) (hv : IsH10 U v q) (hH : ContDiffOn ℝ 1 H U)
    {c₀ c₁ : ℝ} (h0 : ∀ x ∈ U, |H x| ≤ c₀) (h1 : ∀ x ∈ U, ‖∇ H x‖ ≤ c₁) :
    ∫ x in U, H x * ⟪rot (p x), q x⟫ = ∫ x in U, f x * ⟪∇ H x, rot (q x)⟫ := by
  have hm := hU.measurableSet
  have m1 : MemLp (fun x => H x • rot (p x)) 2 (volume.restrict U) :=
    memLp_bdd_smul (hH.continuousOn.aestronglyMeasurable hm) (memLp_rot hf.gradMemLp)
      ((ae_restrict_iff' hm).2 (.of_forall h0))
  have m2 : MemLp (fun x => f x • rot (∇ H x)) 2 (volume.restrict U) :=
    memLp_smul_bdd ((continuous_rot.comp_continuousOn
      (continuousOn_gradient hU hH)).aestronglyMeasurable hm) hf.memLp
      ((ae_restrict_iff' hm).2 (.of_forall fun x hx => by rw [norm_rot]; exact h1 x hx))
  have key : ∀ q' : Plane → Plane, MemLp q' 2 (volume.restrict U) →
      ∫ x in U, ⟪H x • rot (p x) + f x • rot (∇ H x), q' x⟫ =
        (∫ x in U, H x * ⟪rot (p x), q' x⟫) - ∫ x in U, f x * ⟪∇ H x, rot (q' x)⟫ := by
    intro q' hq
    have i1 := integrable_inner m1 hq
    have i2 := integrable_inner m2 hq
    simp only [inner_add_left]
    rw [integral_add i1 i2, sub_eq_add_neg, ← integral_neg]
    congr 1 <;> refine integral_congr_ae (.of_forall fun x => ?_)
    · simp only [real_inner_smul_left]
    · simp only [real_inner_smul_left]
      rw [inner_rot_left, real_inner_comm]; ring
  have h2 : ∀ φ, IsTest U φ →
      ∫ x in U, ⟪H x • rot (p x) + f x • rot (∇ H x), ∇ φ x⟫ = 0 := by
    intro φ hφ
    obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds hφ.compact hU hφ.support
    have h3 := skew_test hU hb hf (contDiff_mul_cutoff hU hχ hH) hφ
    rw [key _ (Resolvent.memLp_gradient_of_isTest hφ 2 _), sub_eq_zero]
    have hz : ∀ x, x ∉ tsupport φ → ∇ φ x = 0 := fun x hx => by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
    have rz : rot (0 : Plane) = 0 := by simpa using rot_smul 0 (0 : Plane)
    calc ∫ x in U, H x * ⟪rot (p x), ∇ φ x⟫
        = ∫ x in U, χ x * H x * ⟪rot (p x), ∇ φ x⟫ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          by_cases hx : x ∈ tsupport φ
          · simp only [(hχ1 x hx).self_of_nhds, one_mul]
          · simp only [hz x hx, inner_zero_right, mul_zero]
      _ = _ := h3
      _ = _ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          by_cases hx : x ∈ tsupport φ
          · have : (fun y => χ y * H y) =ᶠ[𝓝 x] H := by
              filter_upwards [hχ1 x hx] with y hy
              rw [hy, one_mul]
            simp only [gradient_congr this]
          · simp only [hz x hx, rz, inner_zero_right, mul_zero]
  have h4 := inner_H10_eq_zero (m1.add m2) h2 hv
  have h5 := key q hv.gradMemLp
  exact sub_eq_zero.1 (h5.symm.trans h4)

/-- `∫_U k J∇f·∇v = ∫_U f ∇k·J∇v` for `v ∈ H¹(U)`, if `k ∈ C¹` has compact support in `U`. -/
theorem skew_parts_compact (hU : IsOpen U) (hb : Bornology.IsBounded U) {f v k : Plane → ℝ}
    {p q : Plane → Plane} (hf : IsH1 U f p) (hv : IsH1 U v q) (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) (hkU : tsupport k ⊆ U) :
    ∫ x in U, k x * ⟪rot (p x), q x⟫ = ∫ x in U, f x * ⟪∇ k x, rot (q x)⟫ := by
  obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds hkc hU hkU
  obtain ⟨c₀, h0⟩ := hkc.exists_bound_of_continuous hk.continuous
  have hdk : Continuous (∇ k) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hk.continuous_fderiv one_ne_zero)
  have hdc : HasCompactSupport (∇ k) :=
    (hkc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (map_zero _)
  obtain ⟨c₁, h1⟩ := hdc.exists_bound_of_continuous hdk
  have h2 := skew_parts_H10 hU hb hf (H1Cutoff.proof U hU v q χ hv hχ) hk.contDiffOn
    (fun x _ => h0 x) (fun x _ => h1 x)
  have e : ∀ x ∈ tsupport k, χ x • q x + v x • ∇ χ x = q x := fun x hx => by
    rw [(hχ1 x hx).self_of_nhds, one_smul, gradient_congr (hχ1 x hx)]
    simp [gradient]
  have z0 : ∀ x ∉ tsupport k, k x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have z1 : ∀ x ∉ tsupport k, ∇ k x = 0 := fun x hx => by
    rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  calc _ = ∫ x in U, k x * ⟪rot (p x), χ x • q x + v x • ∇ χ x⟫ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport k
        · simp only [e x hx]
        · simp only [z0 x hx, zero_mul]
    _ = _ := h2
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport k
        · simp only [e x hx]
        · simp only [z1 x hx, inner_zero_left, mul_zero]

end PlanarASD.BCells
