module

public import PlanarASD.Proofs.PDE.Spaces.Product
import PlanarASD.Bridge.Transport
import Homogenization.Sobolev.H1.Algebra.Membership
import Homogenization.Sobolev.Truncation.Basic

/-! Two facts on open squares taken from CoarseGraining: the cut-off of an `H¹` function is in
`H¹₀`, and the positive part of an `H¹` function is in `H¹`. The statements use the notions of
`PlanarASD` only. -/

public section

open MeasureTheory Set Homogenization
open scoped Gradient

namespace PlanarASD

open Spaces

namespace Bridge

private theorem isOpenBoundedConvexDomain_openSquare (z : Plane) (l : ℝ) :
    IsOpenBoundedConvexDomain (vecSet (openSquare z l)) := by
  have h : vecSet (openSquare z l) =
      Set.univ.pi fun i => Ioo (z i - l / 2) (z i + l / 2) := by
    ext y
    rw [Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    change |y i - z i| < l / 2 ↔ y i ∈ Ioo (z i - l / 2) (z i + l / 2)
    rw [abs_lt, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [h]
  exact ⟨isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo,
    Homogenization.Bornology.IsBounded.isBoundedDomain
      (Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _),
    convex_pi fun _ _ => convex_Ioo _ _⟩

/-- On an open square, an `H¹` function times a test function of the square is in `H¹₀`. -/
theorem isH10_mul_openSquare {z : Plane} {l : ℝ} {u θ : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) u p) (hθ : IsTest (openSquare z l) θ) :
    IsH10 (openSquare z l) (fun x => θ x * u x) (fun x => θ x • p x + u x • ∇ θ x) := by
  have ht := isTest_comp_toLp hθ
  obtain ⟨v, hv⟩ := memH10_mul_of_contDiff_hasCompactSupport
    (isOpenBoundedConvexDomain_openSquare z l) ht.1 ht.2.1 ht.2.2 ⟨toH1 h, rfl⟩
  have h0 := isH10_of v
  have hfun : (fun x : Plane => v.toH1Function.toFun (WithLp.ofLp x)) = fun x => θ x * u x := by
    funext x
    rw [hv]
    rfl
  rw [hfun] at h0
  have h1 := h.mul_smooth (hθ.mono (subset_univ _))
  exact h0.congr_ae (Filter.EventuallyEq.refl _ _)
    (h0.toIsH1.grad_unique (isOpen_openSquare z l) h1)

/-- On an open square, the positive part of an `H¹` function is in `H¹`. -/
theorem isH1_max_openSquare {z : Plane} {l : ℝ} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) u p) :
    IsH1 (openSquare z l) (fun x => max (u x) 0) ({x | 0 < u x}.indicator p) := by
  obtain ⟨v, hv, hg⟩ := exists_h1_max_sub_const
    (isOpenBoundedConvexDomain_openSquare z l) (toH1 h) 0
  have h0 := isH1_of v
  refine h0.congr_ae (Filter.EventuallyEq.of_eq ?_) ?_
  · funext x
    rw [hv]
    change max (u x - 0) 0 = max (u x) 0
    rw [sub_zero]
  · have hg' := (measurePreserving_ofLp (openSquare z l)).quasiMeasurePreserving.ae hg
    filter_upwards [hg'] with x hx
    rw [hx]
    by_cases hu : 0 < u x
    · have hu' : WithLp.ofLp x ∈ {y : Vec 2 | 0 < (toH1 h).toFun y} := hu
      rw [indicator_of_mem hu', indicator_of_mem (s := {x | 0 < u x}) hu]
      rfl
    · have hu' : WithLp.ofLp x ∉ {y : Vec 2 | 0 < (toH1 h).toFun y} := hu
      rw [indicator_of_notMem hu', indicator_of_notMem (s := {x | 0 < u x}) hu]
      rfl

end Bridge

end PlanarASD
