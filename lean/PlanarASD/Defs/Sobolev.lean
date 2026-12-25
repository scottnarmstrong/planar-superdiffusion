module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Test functions, H¹, H¹₀, the flux and weak solutions, §1.1 and §5.1. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

/-- Smooth test functions with compact support in `U`. -/
structure IsTest (U : Set Plane) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U

/-- `u ∈ H¹(U)` with the gradient `p`. -/
structure IsH1 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop where
  memLp : MemLp u 2 (volume.restrict U)
  gradMemLp : MemLp p 2 (volume.restrict U)
  weakGrad : ∀ φ, IsTest U φ → ∀ i : Fin 2,
    ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in U, p x i * φ x

/-- `u ∈ H¹₀(U)` with the gradient `p`: a limit in `H¹(U)` of test functions. -/
structure IsH10 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop extends IsH1 U u p where
  approx : ∃ φ : ℕ → Plane → ℝ, (∀ n, IsTest U (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- The flux `(ν I + ψ J) p` of §1.1. -/
noncomputable def flux (ν : ℝ) (ψ : Plane → ℝ) (p : Plane → Plane) (x : Plane) : Plane :=
  ν • p x + ψ x • rot (p x)

/-- `-∇·((ν I + ψ J) ∇u) = f` in `U`, `u ∈ H¹(U)` (§5.1, §5.3). -/
structure IsWeakSolution (U : Set Plane) (ν : ℝ) (ψ f : Plane → ℝ) (u : Plane → ℝ)
    (p : Plane → Plane) : Prop extends IsH1 U u p where
  eqn : ∀ w r, IsH10 U w r → ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, f x * w x

end PlanarASD
