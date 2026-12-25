module

public import PlanarASD.Defs.Cost
public import PlanarASD.Defs.Flood

/-! The explicit pair `(V,q)` of §8.2, for one function `f`, one length `r` and one mollifier
`η`. The functions of this file are read for `f ∈ ringEvent` and `0 < r ≤ 1/27`. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarASD

/-- `η ∈ C_c^∞(B₁)` is nonnegative and radial with integral one, §8.2. -/
structure IsMollifier (η : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) η
  support : tsupport η ⊆ Metric.ball 0 1
  nonneg : ∀ x, 0 ≤ η x
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → η x = η y
  integral_eq_one : ∫ x, η x = 1

/-- `m = (max_{|x| = 3/4} f + min_{|x| = 5/4} f) / 2`, §8.2. Both extrema are attained, since
`f` is continuous. If `f ∈ ringEvent`, then `f - m` satisfies (8.1). -/
noncomputable def ringLevel (f : C(Plane, ℝ)) : ℝ :=
  (sSup (f '' Metric.sphere 0 (3 / 4)) + sInf (f '' Metric.sphere 0 (5 / 4))) / 2

/-- `P_r = P * η_r`, §8.2, where `P` is the function (8.2) of `f - m`. The substitution `y ↦ r
y` has been made in the convolution. `P` is bounded, and continuous by Lemma 8.4 (iii). -/
noncomputable def trialHeight (η : Plane → ℝ) (r : ℝ) (f : C(Plane, ℝ)) (x : Plane) : ℝ :=
  ∫ y, η y * floodHeight (fun x' => f x' - ringLevel f) (x - r • y)

/-- `V = 1/2 - P_r`, §8.2. -/
noncomputable def trialV (η : Plane → ℝ) (r : ℝ) (f : C(Plane, ℝ)) (x : Plane) : ℝ :=
  1 / 2 - trialHeight η r f x

/-- `q = (P_r + m) J∇V`, §8.2. -/
noncomputable def trialQ (η : Plane → ℝ) (r : ℝ) (f : C(Plane, ℝ)) (x : Plane) : Plane :=
  (trialHeight η r f x + ringLevel f) • rot (∇ (trialV η r f) x)

end PlanarASD
