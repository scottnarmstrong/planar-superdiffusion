module

public import PlanarASD.Defs.Particle

/-! The Dirichlet problem `λ u - 𝓛_ν u = f`, `u ∈ H¹₀`, in an open square, for a fixed continuous
stream. Paper: §12.1. The stream is continuous, hence bounded in the square, and all integrals in
`IsDirichletSolution` converge. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Existence, §12.1 (Lax–Milgram; `λ = 0` is allowed, by Poincaré's inequality). -/
def ResolventExists.Stmt : Prop :=
  ∀ (ν lam l : ℝ) (ψ f : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → 0 ≤ lam → 0 < l →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    ∃ u, IsDirichletSolution ν ψ (openSquare z l) lam f u

/-- Uniqueness, §12.1. Nothing is assumed about `f`. -/
def ResolventUnique.Stmt : Prop :=
  ∀ (ν lam l : ℝ) (ψ f u v : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → 0 ≤ lam →
    IsDirichletSolution ν ψ (openSquare z l) lam f u →
    IsDirichletSolution ν ψ (openSquare z l) lam f v →
    u =ᵐ[volume.restrict (openSquare z l)] v

/-- The maximum principle for the resolvent, §12.1: `0 ≤ λ u ≤ 1` if `0 ≤ f ≤ 1`. -/
def ResolventMaximum.Stmt : Prop :=
  ∀ (ν lam l : ℝ) (ψ f u : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → 0 < lam →
    Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    IsDirichletSolution ν ψ (openSquare z l) lam f u →
    ∀ᵐ x ∂(volume.restrict (openSquare z l)), 0 ≤ u x ∧ lam * u x ≤ 1

/-- For `f ≥ 0` the solution increases with the square. It is used for the exhaustion (§12.1) and
for the limit `u_k^Λ ↑ u_k` (proof of Lemma 12.8). -/
def ResolventComparison.Stmt : Prop :=
  ∀ (ν lam l l' : ℝ) (ψ f u v : Plane → ℝ) (z z' : Plane), 0 < ν → Continuous ψ → 0 ≤ lam →
    openSquare z l ⊆ openSquare z' l' → MemLp f 2 (volume.restrict (openSquare z' l')) →
    (∀ x, 0 ≤ f x) → IsDirichletSolution ν ψ (openSquare z l) lam f u →
    IsDirichletSolution ν ψ (openSquare z' l') lam f v →
    ∀ᵐ x ∂(volume.restrict (openSquare z l)), u x ≤ v x

/-- Duality, §12.1: the adjoint belongs to the stream `-ψ`. -/
def ResolventDuality.Stmt : Prop :=
  ∀ (ν lam l : ℝ) (ψ f g u v : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z l)) → MemLp g 2 (volume.restrict (openSquare z l)) →
    IsDirichletSolution ν ψ (openSquare z l) lam f u →
    IsDirichletSolution ν (fun x => -ψ x) (openSquare z l) lam g v →
    ∫ x in openSquare z l, g x * u x = ∫ x in openSquare z l, f x * v x

/-- Stability of the resolvent in the stream. The proof is that of (12.3), §12.1, with
`ν ‖∇u‖² ≤ ‖f‖² / (4λ)` in place of (12.1). It is used for the measurable dependence on the
stream (proof of Proposition 12.4). -/
def ResolventStability.Stmt : Prop :=
  ∀ (ν lam l δ : ℝ) (ψ ψ' f u u' : Plane → ℝ) (z : Plane), 0 < ν → Continuous ψ → Continuous ψ' →
    0 < lam → (∀ x ∈ openSquare z l, |ψ' x - ψ x| ≤ δ) →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletSolution ν ψ (openSquare z l) lam f u →
    IsDirichletSolution ν ψ' (openSquare z l) lam f u' →
    eLpNorm (fun x => u' x - u x) 2 (volume.restrict (openSquare z l)) ≤
      ENNReal.ofReal (δ / (4 * ν * lam)) * eLpNorm f 2 (volume.restrict (openSquare z l))

end PlanarASD
