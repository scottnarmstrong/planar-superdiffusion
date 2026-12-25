module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost

/-! Section 5.1, the two variational formulas: Lemmas 5.1 and 5.2. The square `S` is
`openSquare z l`, the stream is continuous on the closed square, and `responseForm S ν ψ e` is
`e·C_ν(S)e` (`CoarseInvForm.Stmt`). Existence and uniqueness of solutions with given boundary values
(§5.1) is `DirichletProblem.Stmt`. All integrands are integrable: `V ∈ H¹(S)`, `q ∈ L²(S)`, and `ψ`
is bounded on `S`. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

/-- **Lemma 5.1**: the energy of a solution is at most the cost of any pair `(V, q)` with the same
boundary values and `∇·q = 0`. `pV` is the gradient of `V`. Inputs: none except the algebra of `J`
(`H¹₀` as a limit of test functions gives `∫ q·∇w = 0`). -/
def Replacement.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ (V u : Plane → ℝ) (pV q p : Plane → Plane), IsH1 (openSquare z l) V pV →
      MemLp q 2 (volume.restrict (openSquare z l)) →
      (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ = 0) →
      IsWeakSolution (openSquare z l) ν ψ 0 u p → IsH10 (openSquare z l) (u - V) (p - pV) →
      ν * ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤ ∫ x in openSquare z l, costDensity ν ψ pV q x

/-- **Lemma 5.2**, the formula (5.2). Inputs: `Replacement`,
`DirichletProblem`, `H10MeanGrad`, `ResponseAttained`. -/
def Unconstrained.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ e : Plane, IsLUB
      {m | ∃ (V : Plane → ℝ) (pV q : Plane → Plane), IsH1 (openSquare z l) V pV ∧
        MemLp q 2 (volume.restrict (openSquare z l)) ∧
        (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ = 0) ∧
        m = 2 * ⟪e, ⨍ x in openSquare z l, pV x⟫ - ⨍ x in openSquare z l, costDensity ν ψ pV q x}
      (responseForm (openSquare z l) ν ψ e)

/-- **Lemma 5.2**, first consequence: `C_ν(S)` is the same for `ψ` and `-ψ`.
Input: `Unconstrained`. -/
def SignSymmetry.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    coarseInv (openSquare z l) ν (fun x => -ψ x) = coarseInv (openSquare z l) ν ψ

/-- **Lemma 5.2**, second consequence, and **Lemma 5.3**, third statement: `ν⁻¹ C_ν(S)` is
nonincreasing and `ν C_ν(S)` is nondecreasing in `ν`. The order is that of the quadratic forms.
Input: `Unconstrained`. -/
def ViscosityMonotone.Stmt : Prop :=
  ∀ (z : Plane) (l ν ν' : ℝ), 0 < l → 0 < ν → ν ≤ ν' → ∀ ψ : Plane → ℝ,
    ContinuousOn ψ (closedSquare z l) → ∀ e : Plane,
    ν'⁻¹ * responseForm (openSquare z l) ν' ψ e ≤ ν⁻¹ * responseForm (openSquare z l) ν ψ e ∧
    ν * responseForm (openSquare z l) ν ψ e ≤ ν' * responseForm (openSquare z l) ν' ψ e

/-- **Lemma 5.2**, third consequence: subadditivity over `𝒟_j(S)`, for the quadratic forms and for
the norms (used in the proof of Proposition 3.1). Inputs: `H1Restrict`, `H10Extend`,
`ResponseAttained`, `CoarseInvForm`. -/
def Subadditive.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ j : ℕ,
    (∀ e : Plane, responseForm (openSquare z l) ν ψ e ≤
      ((9 : ℝ) ^ j)⁻¹ * ∑ k, responseForm (cell z l j k) ν ψ e) ∧
    coarseNorm (openSquare z l) ν ψ ≤ ((9 : ℝ) ^ j)⁻¹ * ∑ k, coarseNorm (cell z l j k) ν ψ

end PlanarASD
