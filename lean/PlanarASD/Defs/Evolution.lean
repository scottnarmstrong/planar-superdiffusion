module

public import PlanarASD.Defs.Particle

/-! The classes of streams of §12.1, the solution of the equation in a
square and the limit over large squares.

The semigroup `𝖳_t^Λ` is not a definition: `u = 𝖳^Λ f` is the property `IsDirichletEvolution`, and
existence and uniqueness are the statements in `Statements/Background/Process/SquareSemigroup`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

/-- `ψ ∈ 𝒮_{M,β}`, §12.1. -/
def IsSublinearWith (M β : ℝ) (ψ : Plane → ℝ) : Prop :=
  Continuous ψ ∧ ∀ x, |ψ x| ≤ M * (1 + ‖x‖) ^ β

/-- `ψ ∈ 𝒮`, §12.1: the union of the classes `𝒮_{M,β}` with `0 ≤ β < 1`. -/
def IsSublinear (ψ : Plane → ℝ) : Prop :=
  ∃ M β : ℝ, 0 ≤ β ∧ β < 1 ∧ IsSublinearWith M β ψ

/-- `u(t) = 𝖳_t^U f` with the gradients `p(t)` (§12.1): `u(t) ∈ L²(U)`, the gradient is in
`L²_loc([0,∞); L²(U))`, `u(t) ∈ H¹₀(U)` for almost every `t > 0`, and `∂_t u = 𝓛_ν u`, `u(0) = f`.
The equation is integrated in time against test functions of `x`; it contains the initial condition
and the weak continuity in time. Only `t ≥ 0` and the values in `U` matter. It is read for
`f ∈ L²(U)`. The function `u` is determined for every `t ≥ 0`, up to a null set of `x`. -/
structure IsEvolution (ν : ℝ) (ψ : Plane → ℝ) (U : Set Plane) (f : Plane → ℝ)
    (u : ℝ → Plane → ℝ) (p : ℝ → Plane → Plane) : Prop where
  memLp : ∀ t, 0 ≤ t → MemLp (u t) 2 (volume.restrict U)
  gradMeasurable : AEStronglyMeasurable (Function.uncurry p)
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U))
  isH10 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), IsH10 U (u t) (p t)
  gradSq : ∀ T : ℝ, ∫⁻ t in Ioc 0 T, (eLpNorm (p t) 2 (volume.restrict U)) ^ 2 < ⊤
  eqn : ∀ φ, IsTest U φ → ∀ t, 0 ≤ t →
    (∫ x in U, u t x * φ x) =
      (∫ x in U, f x * φ x) - ∫ s in Ioc 0 t, ∫ x in U, ⟪flux ν ψ (p s) x, ∇ φ x⟫

/-- `u(t) = 𝖳_t^U f`, §12.1. -/
def IsDirichletEvolution (ν : ℝ) (ψ : Plane → ℝ) (U : Set Plane) (f : Plane → ℝ)
    (u : ℝ → Plane → ℝ) : Prop :=
  ∃ p, IsEvolution ν ψ U f u p

/-- Definition 12.1 in the time form of the paper: (12.4) in every open square,
where the right side is the version that is continuous in `(t, x)` (§12.1). -/
def HasGeneratorTime (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ f : Plane → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    ContinuousOn (fun q : ℝ × Plane => killedExpect P (openSquare z l) q.1.toNNReal f q.2)
      (Ioi 0 ×ˢ openSquare z l) ∧
    IsDirichletEvolution ν ψ (openSquare z l) f
      (fun t => killedExpect P (openSquare z l) t.toNNReal f)

/-- The kernels `T_t` are the limits (12.5), §12.1, of the semigroups in the squares
`(-m, m)²`, `m ≥ 1`, where `u m` is the continuous version of `𝖳^{(-m,m)²} f`. Such versions exist
by `EvolutionContinuousVersion.Stmt`, so the condition is not empty. -/
def IsSquareLimit (ν : ℝ) (ψ : Plane → ℝ) (T : ℝ≥0 → Kernel Plane Plane) : Prop :=
  ∀ f : Plane → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ u : ℕ → ℝ → Plane → ℝ,
    (∀ m : ℕ, IsDirichletEvolution ν ψ (openSquare 0 (2 * (m + 1))) f (u m) ∧
      ContinuousOn (Function.uncurry (u m)) (Ioi 0 ×ˢ openSquare 0 (2 * (m + 1)))) →
    ∀ t : ℝ≥0, 0 < t → ∀ x, Tendsto (fun m => u m t x) atTop (𝓝 (∫ y, f y ∂(T t x)))

end PlanarASD
