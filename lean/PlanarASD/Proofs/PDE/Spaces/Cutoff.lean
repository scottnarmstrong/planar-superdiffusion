module

public import PlanarASD.Proofs.PDE.Spaces.Product
import PlanarASD.Bridge.Square

/-! An `H¹` function with compact support in `U` is in `H¹₀(U)`, and multiplication by a test
function maps `H¹(U)` into `H¹₀(U)`. Used in the proofs of Proposition 3.3 and of Lemmas 12.3 and
13.4. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

open Spaces

/-- An `H¹(U)` function that vanishes, with its gradient, outside a compact subset of `U` is in
`H¹₀(U)`. -/
theorem IsH1.isH10_of_compact {U K : Set Plane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {w : Plane → ℝ} {r : Plane → Plane} (h : IsH1 U w r) (hw : ∀ x ∉ K, w x = 0)
    (hr : ∀ x ∉ K, r x = 0) : IsH10 U w r := by
  obtain ⟨R, -, hKB⟩ := exists_subset_openSquare hK.isBounded
  set B := openSquare 0 R with hB
  have hBo : IsOpen B := isOpen_openSquare 0 R
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTest_one_nhds hK (hU.inter hBo) (subset_inter hKU hKB)
  have hθU : IsTest U θ := hθ.mono inter_subset_left
  have hθB : IsTest B θ := hθ.mono inter_subset_right
  set w' := U.indicator w with hw'
  set r' := U.indicator r with hr'
  have h' : IsH1 B w' r' := h.indicator_of_compact hU hK hKU hw hr B
  have hw0 : ∀ x ∉ K, w' x = 0 := fun x hx => by
    by_cases hxU : x ∈ U <;> simp [hw', hxU, hw x hx]
  have hr0 : ∀ x ∉ K, r' x = 0 := fun x hx => by
    by_cases hxU : x ∈ U <;> simp [hr', hxU, hr x hx]
  have e1 : (fun x => θ x * w' x) = w' := by
    funext x
    by_cases hx : x ∈ K
    · rw [show θ x = 1 from (hθ1 x hx).self_of_nhds, one_mul]
    · rw [hw0 x hx, mul_zero]
  have e2 : (fun x => θ x • r' x + w' x • ∇ θ x) = r' := by
    funext x
    by_cases hx : x ∈ K
    · have h0 : ∇ θ x = 0 := by
        rw [gradient, (hθ1 x hx).fderiv_eq, fderiv_const_apply, map_zero]
      rw [show θ x = 1 from (hθ1 x hx).self_of_nhds, one_smul, h0, smul_zero, add_zero]
    · rw [hw0 x hx, hr0 x hx, smul_zero, zero_smul, add_zero]
  have h10 : IsH10 B w' r' := by
    have := Bridge.isH10_mul_openSquare h' hθB
    rwa [e1, e2] at this
  have h11 : IsH10 (B ∩ U) w' r' := by
    have := h10.mul_test hθU
    rwa [e1, e2] at this
  have h12 := h11.extend (hBo.inter hU) hU inter_subset_right
  have hKsub : K ⊆ B ∩ U := subset_inter hKB hKU
  have f1 : (B ∩ U).indicator w' = w' :=
    indicator_eq_self.2 fun x hx => hKsub (by_contra fun h => hx (hw0 x h))
  have f2 : (B ∩ U).indicator r' = r' :=
    indicator_eq_self.2 fun x hx => hKsub (by_contra fun h => hx (hr0 x h))
  rw [f1, f2] at h12
  exact h12.congr_ae (indicator_ae_eq_restrict hU.measurableSet)
    (indicator_ae_eq_restrict hU.measurableSet)

/-- Multiplication by a test function maps `H¹(U)` into `H¹₀(U)`. -/
theorem IsH1.mul_cutoff {U : Set Plane} (hU : IsOpen U) {u χ : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 U u p) (hχ : IsTest U χ) :
    IsH10 U (fun x => χ x * u x) (fun x => χ x • p x + u x • ∇ χ x) := by
  refine IsH1.isH10_of_compact hU hχ.compact hχ.support
    (h.mul_smooth (hχ.mono (subset_univ _))) (fun x hx => ?_) fun x hx => ?_
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · have h0 : ∇ χ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, map_zero]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, h0, smul_zero, add_zero]

end PlanarASD
