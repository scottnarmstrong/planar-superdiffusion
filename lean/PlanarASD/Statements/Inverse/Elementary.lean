module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Shells
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Lemma 5.3, the measurability of `C_ν(S)` (§5.1), and the properties of `c(ν)`
in §5.2. Monotonicity in `ν` is `ViscosityMonotone.Stmt`; symmetry, positivity and
`C_ν(S) ≤ ν⁻¹I` are `CoarseInvForm.Stmt`. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- **Lemma 5.3**, first statement: a constant in the stream does not matter.
Input: `ConstantSkew`. -/
def ConstantInvariance.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ a : ℝ, coarseInv (openSquare z l) ν (fun x => ψ x + a) = coarseInv (openSquare z l) ν ψ

/-- `C_ν(S)` depends only on the increments of the stream in the closed square, §5.1 and the proof
of Proposition 3.1. Input: `ConstantInvariance`. -/
def InverseLocal.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν →
    DependsOnInc z (closedSquare z l) fun f => coarseInv (openSquare z l) ν f

/-- **Lemma 5.3**, second statement, and the comparison of the norm with the form and with
the trace (proof of Proposition 3.1, proof of Proposition 3.6). Input: `CoarseInvForm`. -/
def CoarseNormBounds.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    0 < coarseNorm (openSquare z l) ν ψ ∧ coarseNorm (openSquare z l) ν ψ ≤ ν⁻¹ ∧
    (∀ e : Plane, responseForm (openSquare z l) ν ψ e ≤
      coarseNorm (openSquare z l) ν ψ * ‖e‖ ^ 2) ∧
    coarseNorm (openSquare z l) ν ψ ≤ (coarseInv (openSquare z l) ν ψ).trace ∧
    (coarseInv (openSquare z l) ν ψ).trace ≤ 2 * coarseNorm (openSquare z l) ν ψ

/-- **Lemma 5.3**, (5.3), for every solution `u` with the gradient
`p`. Input: `CoarseNormBounds`. -/
def MeanResponse.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ 0 u p →
      ‖⨍ x in openSquare z l, p x‖ ^ 2 ≤
        coarseNorm (openSquare z l) ν ψ * (ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2)

/-- Step `u.CCmeas`, §5.1, in a stronger form: for fixed `ν` the matrix is a continuous function of
the stream, for locally uniform convergence; hence it is measurable (proof of Lemma 12.8, §11.4).
For the position of the square use `InverseScaling` with `m = l = 1`. Input:
`ResponseContinuous`. -/
def InverseContinuous.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν →
    Continuous fun f : C(Plane, ℝ) => coarseInv (openSquare z l) ν f

/-- **Lemma 5.3**, scaling for one stream: the change of variables `x ↦ z + l x`, the
factor `m` in the stream (the paper takes `m = l^γ`), and the constant `ψ(z)`. Input:
`ConstantInvariance`. -/
def InverseScaling.Stmt : Prop :=
  ∀ (z : Plane) (l ν m : ℝ), 0 < l → 0 < ν → 0 < m → ∀ ψ : Plane → ℝ,
    ContinuousOn ψ (closedSquare z l) →
    coarseInv (openSquare z l) ν ψ =
      m⁻¹ • coarseInv (openSquare 0 1) (ν / m) fun x => m⁻¹ * (ψ (z + l • x) - ψ z)

/-- **Lemma 5.3**, rotation by `J` for one stream: the matrix of `ψ ∘ J` in the centred
square is `Jᵗ C J`. In coordinates: the diagonal entries are exchanged, the others change their
sign. -/
def InverseRotation.Stmt : Prop :=
  ∀ (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare 0 l) →
    let C := coarseInv (openSquare 0 l) ν ψ
    coarseInv (openSquare 0 l) ν (fun x => ψ (rot x)) = !![C 1 1, -C 1 0; -C 0 1, C 0 0]

/-- **Lemma 5.3**, the law: if `S` has the side `l ∈ 3^ℤ`, then `C_ν(S)`
has the law of `l^{-γ} C_{ν l^{-γ}}(Q)`, for every square `Q` of side one. Inputs: `InverseScaling`,
`InverseContinuous`, and the invariance of the law of the stream (Section 4). -/
def InverseLaw.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ =>
    ∀ (z z' : Plane) (l ν : ℝ), IsTriadic l → 0 < ν →
      P.map (fun ω => coarseInv (openSquare z l) ν (ψ ω)) =
        P.map fun ω => l ^ (-γ) • coarseInv (openSquare z' 1) (ν * l ^ (-γ)) (ψ ω)

/-- **Lemma 5.3**, the mean: `E[C_ν(Q)] = c(ν) I` for every square `Q` of side
one. Inputs: `InverseLaw`, `InverseRotation`, `CoarseNormBounds`. -/
def InverseMean.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ => ∀ (z : Plane) (ν : ℝ), 0 < ν → ∀ i j : Fin 2,
    Integrable (fun ω => coarseInv (openSquare z 1) ν (ψ ω) i j) P ∧
    ∫ ω, coarseInv (openSquare z 1) ν (ψ ω) i j ∂P =
      if i = j then meanInv P (fun ω => ψ ω) ν else 0

/-- **(5.4)** and `0 < c(y) ≤ 1/y`, §5.2 (step `u.cmono`). It holds for the law of every random
continuous function. Inputs: `ViscosityMonotone`, `CoarseInvForm`, `InverseContinuous`. -/
def MeanInvMonotone.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)),
    Measurable ψ → ∀ y : ℝ, 0 < y →
    0 < meanInv P (fun ω => ψ ω) y ∧ meanInv P (fun ω => ψ ω) y ≤ y⁻¹ ∧
    ∀ t : ℝ, 1 ≤ t →
      meanInv P (fun ω => ψ ω) (t * y) ≤ t * meanInv P (fun ω => ψ ω) y ∧
      y * meanInv P (fun ω => ψ ω) y ≤ t * y * meanInv P (fun ω => ψ ω) (t * y)

end PlanarASD
