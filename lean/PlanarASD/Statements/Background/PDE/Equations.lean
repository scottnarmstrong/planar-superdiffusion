module

public import PlanarASD.Defs.Sobolev

/-! Background on the equation `-∇·((νI + ψJ)∇u) = f + ∇·g` in bounded open sets. The stream is
bounded and measurable, which covers continuous functions on the closure. All constants are
explicit. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- The Dirichlet problem with the boundary values of `V` and the sources `f + ∇·g` has exactly one
solution, by the Lax-Milgram lemma (§5.1, proof of Lemma 8.2, §11.1, proof of Lemma 11.4). -/
def DirichletProblem.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict U) → ∀ (V : Plane → ℝ) (pV : Plane → Plane), IsH1 U V pV →
    ∀ (f : Plane → ℝ) (g : Plane → Plane), MemLp f 2 (volume.restrict U) →
      MemLp g 2 (volume.restrict U) →
    ∃ u p, IsH10 U (u - V) (p - pV) ∧ IsH1 U u p ∧
      (∀ w r, IsH10 U w r →
        ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, (f x * w x - ⟪g x, r x⟫)) ∧
      ∀ u' p', IsH10 U (u' - V) (p' - pV) →
        (∀ w r, IsH10 U w r →
          ∫ x in U, ⟪flux ν ψ p' x, r x⟫ = ∫ x in U, (f x * w x - ⟪g x, r x⟫)) →
        u' =ᵐ[volume.restrict U] u ∧ p' =ᵐ[volume.restrict U] p

/-- The difference of two solutions with the same boundary values for two streams (proof of
Proposition 9.2, §11.1). The bound follows from `J ξ · ξ = 0`. -/
def SolutionStability.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (ν ε : ℝ), 0 < ν →
    ∀ (ψ ψ' : Plane → ℝ), MemLp ψ ∞ (volume.restrict U) → MemLp ψ' ∞ (volume.restrict U) →
    (∀ᵐ x ∂volume.restrict U, |ψ' x - ψ x| ≤ ε) →
    ∀ (u u' : Plane → ℝ) (p p' : Plane → Plane), IsWeakSolution U ν ψ 0 u p →
      IsWeakSolution U ν ψ' 0 u' p' → IsH10 U (u' - u) (p' - p) →
      ν ^ 2 * ∫ x in U, ‖p' x - p x‖ ^ 2 ≤ ε ^ 2 * ∫ x in U, ‖p x‖ ^ 2

/-- The dual potential `(V, w)` of (5.14), proof of Lemma 5.7, in a square, for every `e`: a system
with a Neumann and a Dirichlet condition. Lax-Milgram on `(H¹/ℝ) × H¹₀`. -/
def DualPotential.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict (openSquare z l)) → ∀ e : Plane,
    ∃ V pV w r, IsH1 (openSquare z l) V pV ∧ IsH10 (openSquare z l) w r ∧
      (∀ ζ q, IsH1 (openSquare z l) ζ q →
        ∫ x in openSquare z l, ⟪ν • pV x + ψ x • rot (r x), q x⟫ =
          ∫ x in openSquare z l, ⟪e, q x⟫) ∧
      ∀ ζ q, IsH10 (openSquare z l) ζ q →
        ∫ x in openSquare z l, ⟪ν • r x + ψ x • rot (pV x), q x⟫ = 0

/-- The weak maximum principle for subsolutions (§12.1). The hypothesis `u ≤ M` on the boundary is
`(u - M)₊ ∈ H¹₀(U)`. -/
def WeakMaximum.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict U) → ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 U u p →
    (∀ w r, IsH10 U w r → 0 ≤ᵐ[volume.restrict U] w → ∫ x in U, ⟪flux ν ψ p x, r x⟫ ≤ 0) →
    ∀ M : ℝ, (∃ r, IsH10 U (fun x => max (u x - M) 0) r) → ∀ᵐ x ∂volume.restrict U, u x ≤ M

end PlanarASD
