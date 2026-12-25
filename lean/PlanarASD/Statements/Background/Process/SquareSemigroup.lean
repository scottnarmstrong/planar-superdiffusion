module

public import PlanarASD.Defs.Evolution

/-! The semigroup `𝖳_t^Λ` in an open square. Paper: §12.1. In all statements the stream is
continuous, hence bounded in the square, and `f` is in `L²(Λ)`; the integrals over `x` converge by
Cauchy–Schwarz. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

/-- The evolution in a square exists, §12.1. -/
def EvolutionExists.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → 0 < l →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    ∃ u, IsDirichletEvolution ν ψ (openSquare z l) f u

/-- The evolution in a square is unique, §12.1. -/
def EvolutionUnique.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (u v : ℝ → Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u → IsDirichletEvolution ν ψ (openSquare z l) f v →
    ∀ t, 0 ≤ t → u t =ᵐ[volume.restrict (openSquare z l)] v t

/-- The energy identity (12.1), §12.1. -/
def EvolutionEnergy.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (p : ℝ → Plane → Plane) (z : Plane), 0 < ν →
    Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
    IsEvolution ν ψ (openSquare z l) f u p → ∀ t, 0 ≤ t →
    eLpNorm (u t) 2 (volume.restrict (openSquare z l)) ^ 2 +
        ENNReal.ofReal (2 * ν) *
          ∫⁻ s in Ioc 0 t, eLpNorm (p s) 2 (volume.restrict (openSquare z l)) ^ 2 =
      eLpNorm f 2 (volume.restrict (openSquare z l)) ^ 2

/-- The evolution is continuous in time: `u ∈ C([0,∞); L²(Λ))`, §12.1. -/
def EvolutionContinuous.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u → ∀ t, 0 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => u s x - u t x) 2 (volume.restrict (openSquare z l)))
      (𝓝[≥] t) (𝓝 0) ∧
    (0 < t → Tendsto (fun s => eLpNorm (fun x => u s x - u t x) 2
      (volume.restrict (openSquare z l))) (𝓝 t) (𝓝 0))

/-- `0 ≤ f ≤ 1` implies `0 ≤ u ≤ 1`, §12.1. -/
def EvolutionMaximum.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → IsDirichletEvolution ν ψ (openSquare z l) f u →
    ∀ t, 0 ≤ t → ∀ᵐ x ∂(volume.restrict (openSquare z l)), 0 ≤ u t x ∧ u t x ≤ 1

/-- For `f ≥ 0` the evolution increases with the square; the analytic side of §12.1. -/
def EvolutionComparison.Stmt : Prop :=
  ∀ (ν l l' : ℝ) (ψ f : Plane → ℝ) (u v : ℝ → Plane → ℝ) (z z' : Plane), 0 < ν → Continuous ψ →
    openSquare z l ⊆ openSquare z' l' → MemLp f 2 (volume.restrict (openSquare z' l')) →
    (∀ x, 0 ≤ f x) → IsDirichletEvolution ν ψ (openSquare z l) f u →
    IsDirichletEvolution ν ψ (openSquare z' l') f v →
    ∀ t, 0 ≤ t → ∀ᵐ x ∂(volume.restrict (openSquare z l)), u t x ≤ v t x

/-- The adjoint of `𝖳_t^Λ` is the semigroup of the stream `-ψ`, §12.1. -/
def EvolutionDuality.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f g : Plane → ℝ) (u v : ℝ → Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z l)) → MemLp g 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    IsDirichletEvolution ν (fun x => -ψ x) (openSquare z l) g v → ∀ t, 0 ≤ t →
    ∫ x in openSquare z l, g x * u t x = ∫ x in openSquare z l, f x * v t x

/-- The resolvent is the Laplace transform of the semigroup (used in §12.1 and in the proof of
Lemma 12.8), in weak form, so that no joint measurability of `u` in `(t, x)` is needed. -/
def EvolutionResolvent.Stmt : Prop :=
  ∀ (ν lam l : ℝ) (ψ f g w : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → 0 < lam →
    Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
    MemLp g 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    IsDirichletSolution ν ψ (openSquare z l) lam f w →
    IntegrableOn (fun t => Real.exp (-lam * t) * ∫ x in openSquare z l, g x * u t x) (Ioi 0) ∧
    ∫ x in openSquare z l, g x * w x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ x in openSquare z l, g x * u t x

/-- Smoothing in time by the energy method: `-𝓛_ν u(t) = g` with
`‖g‖ ≤ (1 + m/ν) t⁻¹ ‖f‖`. With `InteriorHolder.Stmt` and `EvolutionNash.Stmt` it replaces
(12.2), §12.1. -/
def EvolutionSmoothing.Stmt : Prop :=
  ∀ (ν l m : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    (∀ x ∈ openSquare z l, |ψ x| ≤ m) → MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u → ∀ t, 0 < t →
    ∃ g : Plane → ℝ, MemLp g 2 (volume.restrict (openSquare z l)) ∧
      IsDirichletSolution ν ψ (openSquare z l) 0 g (u t) ∧
      eLpNorm g 2 (volume.restrict (openSquare z l)) ≤
        ENNReal.ofReal ((1 + m / ν) / t) * eLpNorm f 2 (volume.restrict (openSquare z l))

/-- Stability in the stream, (12.3), §12.1. -/
def EvolutionStability.Stmt : Prop :=
  ∀ (ν l δ : ℝ) (ψ ψ' f : Plane → ℝ) (u u' : ℝ → Plane → ℝ) (z : Plane), 0 < ν →
    Continuous ψ → Continuous ψ' → (∀ x ∈ openSquare z l, |ψ' x - ψ x| ≤ δ) →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    IsDirichletEvolution ν ψ' (openSquare z l) f u' → ∀ t, 0 ≤ t →
    eLpNorm (fun x => u' t x - u t x) 2 (volume.restrict (openSquare z l)) ≤
      ENNReal.ofReal (δ / (2 * ν)) * eLpNorm f 2 (volume.restrict (openSquare z l))

/-- The continuous version of `𝖳_t^Λ f(x)` for bounded `f`, §12.1. It uses `InteriorHolder.Stmt`,
`EvolutionSmoothing.Stmt` and `EvolutionNash.Stmt`. -/
def EvolutionContinuousVersion.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ f : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → 0 < l → Measurable f →
    (∃ C, ∀ x, |f x| ≤ C) →
    ∃ u, IsDirichletEvolution ν ψ (openSquare z l) f u ∧
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l)

end PlanarASD
