module

public import PlanarASD.Defs.Narrow
public import PlanarASD.Defs.Sobolev

/-! Proposition 9.2 and the steps of its proof, §9.2 and §9.4, along the shorter route of
`docs/differences.md`: connected parts of level sets instead of regular level curves, no Sard, no
coarea formula, no limits in the Hausdorff metric. Sets of levels are measured by the outer
Lebesgue measure, `volume`. The order of the constants: `C`, `M` come after `γ, a, s, β, λ, A` and
before the position of `Q`, the stream, `ν`, `u`, `d` and `K`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

/-- The parameters of Proposition 9.2. -/
structure IsNarrowData (γ a s β lam : ℝ) : Prop where
  gamma : γ ∈ Ioo (0 : ℝ) 1
  inset : a ∈ Ioc (0 : ℝ) (1 / 8)
  order : s ∈ Ioo (1 / 2 : ℝ) 1
  holder : β ∈ Ioo (0 : ℝ) 1
  sum : 1 < s + β
  area : 2 - 2 * s < lam

/-- **Proposition 9.2**: the variation of a solution on a connected set `K` on which the stream
varies by at most `d`. `u` is the continuous representative of a solution, with the gradient `p`
(§9.2; it exists by `InteriorModulus`). Inputs:
`NarrowSmooth`, `MollifyHolder`, `DirichletProblem`, `SolutionStability`, `InteriorModulus`,
`Poincare`, `H1ToHs`. -/
def Narrow.Stmt : Prop :=
  ∀ γ a s β lam A : ℝ, IsNarrowData γ a s β lam → ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
    ∀ (z : Plane) (ψ : Plane → ℝ), IsHolderOnSquare β A z ψ → HasFewLongLevels γ a lam A z ψ →
    ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ (u : Plane → ℝ) (p : Plane → Plane),
      IsWeakSolution (openSquare z 1) ν ψ 0 u p → ContinuousOn u (openSquare z 1) →
    ∀ d ∈ Ioc (0 : ℝ) (1 / 3), ∀ K ⊆ innerSquare z (2 * a), IsCompact K → IsConnected K →
      (∀ x ∈ K, ∀ y ∈ K, |ψ x - ψ y| ≤ d) → ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal (C * d ^ bandExponent γ s lam) * hsSize s z u +
          ENNReal.ofReal (C * d ^ (-M)) * dissipationRoot ν z p

/-- Step `u.narrow.smooth`: Proposition 9.2 for a solution `u` for a smooth stream `ψ'` which is
within `d/8` of `ψ` and has the same Hölder bound. The count and the condition on `K` are about `ψ`.
Inputs: `TwoHeights`, `RemainingLevels`, `InteriorSmooth`, `CurlFreePotential`,
`WeakMaximumPrinciple` and `level_component_meets_frontier` (the component of a point of `K` in a
level set of `u` in `Q(a)` reaches `∂Q(a)`, so its diameter is at least `a`). -/
def NarrowSmooth.Stmt : Prop :=
  ∀ γ a s β lam A : ℝ, IsNarrowData γ a s β lam → ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
    ∀ (z : Plane) (ψ ψ' : Plane → ℝ), HasFewLongLevels γ a lam A z ψ → IsHolderOnSquare β A z ψ' →
    ContDiff ℝ (⊤ : ℕ∞) ψ' → ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ (u : Plane → ℝ) (p : Plane → Plane),
      IsWeakSolution (openSquare z 1) ν ψ' 0 u p → ContinuousOn u (openSquare z 1) →
    ∀ d ∈ Ioc (0 : ℝ) (1 / 3), (∀ x ∈ closedSquare z 1, |ψ' x - ψ x| ≤ d / 8) →
    ∀ K ⊆ innerSquare z (2 * a), IsCompact K → IsConnected K →
      (∀ x ∈ K, ∀ y ∈ K, |ψ x - ψ y| ≤ d) → ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal (C * d ^ bandExponent γ s lam) * hsSize s z u +
          ENNReal.ofReal (C * d ^ (-M)) * dissipationRoot ν z p

/-- Steps `u.two.heights`, (9.8), `u.level.curves` and `u.conjugate` of the proof of
Proposition 9.2. The function `v` is that of (9.5). The set of levels is that of all `t` for which
some connected part of `{u = t} ∩ Q(a)` carries two values of `ψ` with a difference larger than `d`;
the levels that are not admissible in the sense of the paper are included, and their measure is at
most `Σ^{1/2}` by `volume_levels_mul_le`. Inputs: `CurveGroups`, `LineYoung`, `LineSlices`,
`exists_cut`, `volume_levels_mul_le`. -/
def TwoHeights.Stmt : Prop :=
  ∀ a s β A : ℝ, a ∈ Ioc (0 : ℝ) (1 / 8) → s ∈ Ioo (1 / 2 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
    1 < s + β → ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
    ∀ (z : Plane) (ψ u v : Plane → ℝ), IsHolderOnSquare β A z ψ →
      ContDiffOn ℝ 2 u (openSquare z 1) → ContDiffOn ℝ 2 v (openSquare z 1) →
    ∀ ν ∈ Ioc (0 : ℝ) 1, (∀ x ∈ openSquare z 1, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x)) →
    ∀ d ∈ Ioc (0 : ℝ) (1 / 3),
      volume {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ x ∈ S, u x = t) ∧
        ∃ x ∈ S, ∃ x' ∈ S, d < ψ x - ψ x'} ≤
      ENNReal.ofReal (C * d) * hsSize s z u +
        ENNReal.ofReal (C * d ^ (-M)) * dissipationRoot ν z (∇ u)

/-- Step `u.remaining`, (9.15), proof of Proposition 9.2: few levels of a function `u` have a
compact connected set of diameter at least `a` in the band of width `3d` around a height `h`.
The equation is not used, and `C` does not depend on `h`. Inputs: `LineSlices`, `LineOsc`,
`ProjectionInterval`. -/
def RemainingLevels.Stmt : Prop :=
  ∀ γ a s lam A : ℝ, γ ∈ Ioo (0 : ℝ) 1 → a ∈ Ioc (0 : ℝ) (1 / 8) → s ∈ Ioo (1 / 2 : ℝ) 1 →
    2 - 2 * s < lam → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (ψ u : Plane → ℝ), HasFewLongLevels γ a lam A z ψ →
      ContinuousOn u (openSquare z 1) → ∀ d ∈ Ioc (0 : ℝ) (1 / 3), ∀ h : ℝ,
      volume {t : ℝ | ∃ E ⊆ innerSquare z a, IsCompact E ∧ IsConnected E ∧ a ≤ Metric.diam E ∧
        ∀ x ∈ E, u x = t ∧ |ψ x - h| ≤ 3 * d} ≤
      ENNReal.ofReal (C * d ^ ((2 * s - 2 + lam) / (2 * γ))) * hsSize s z u

end PlanarASD
