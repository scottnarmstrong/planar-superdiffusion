module

public import PlanarASD.Defs.Sobolev

/-! The interior Hölder estimate in elliptic form. Paper: §12.1. The parabolic estimate (12.2),
which the paper cites, is not needed: by `EvolutionSmoothing.Stmt` and `EvolutionNash.Stmt` the
function `u(t)` solves an elliptic equation with a bounded right side for each `t > 0`. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

/-- If `-𝓛_ν u = g` in the disk `B_r(x)`, `|u| ≤ K`, `|g| ≤ K`, and `|ψ - ψ(x)| ≤ m` there, then
`u` has a version on `B_{r/2}(x)` with `|u(y) - u(y')| ≤ C K |y - y'|^a`. The exponent depends on
`ν` and `m` only, the constant on `ν`, `m` and `r`; neither depends on the stream. The potential
term of `λ u - 𝓛_ν u = f` is part of `g = f - λ u`. -/
def InteriorHolder.Stmt : Prop :=
  ∀ ν m : ℝ, 0 < ν → ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
    ∀ (ψ g u : Plane → ℝ) (p : Plane → Plane) (x : Plane) (K : ℝ),
      ContinuousOn ψ (Metric.ball x r) → (∀ y ∈ Metric.ball x r, |ψ y - ψ x| ≤ m) →
      Measurable g → (∀ y ∈ Metric.ball x r, |g y| ≤ K) → IsH1 (Metric.ball x r) u p →
      (∀ φ, IsTest (Metric.ball x r) φ →
        ∫ y in Metric.ball x r, ⟪flux ν ψ p y, ∇ φ y⟫ = ∫ y in Metric.ball x r, g y * φ y) →
      (∀ᵐ y ∂(volume.restrict (Metric.ball x r)), |u y| ≤ K) →
      ∃ v : Plane → ℝ, u =ᵐ[volume.restrict (Metric.ball x (r / 2))] v ∧
        ∀ y ∈ Metric.ball x (r / 2), ∀ y' ∈ Metric.ball x (r / 2),
          |v y - v y'| ≤ C * K * dist y y' ^ a

end PlanarASD
