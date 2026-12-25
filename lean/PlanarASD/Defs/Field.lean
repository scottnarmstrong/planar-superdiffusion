module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! The white noise, its integrals and the stream function (1.4), §1.1 and §4.1. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace PlanarASD

/-- The point `(k, u, y)`: shell `l = 3 ^ k`, scale `u`, position `y`. -/
abbrev NoisePoint := ℤ × ℝ × Plane

/-- Counting measure in the shell, `μ` in `u`, Lebesgue measure in `y`. -/
noncomputable def noiseMeasure (μ : Measure ℝ) : Measure NoisePoint :=
  (Measure.count : Measure ℤ).prod (μ.prod (volume : Measure Plane))

/-- The Hilbert space `ℋ` of §4.1. -/
noncomputable abbrev NoiseSpace (μ : Measure ℝ) := Lp ℝ 2 (noiseMeasure μ)

/-- The hypotheses on `φ` in §1.1. -/
structure IsKernel (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → φ x = φ y
  hasCompactSupport : HasCompactSupport φ
  integral_ne_zero : (∫ x, φ x) ≠ 0

/-- The hypotheses on `μ` in §1.1; finiteness is the instance `IsFiniteMeasure μ`. -/
structure IsScaleMeasure (μ : Measure ℝ) : Prop where
  ne_zero : μ ≠ 0
  concentrated : μ (Icc (1 / 3) 1)ᶜ = 0

/-- `W` is a centred Gaussian family on `H` with covariance the inner product. -/
structure IsIsonormal {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (W : H → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ h, Measurable (W h)
  isGaussianProcess : IsGaussianProcess W P
  integral_eq_zero : ∀ h, ∫ ω, W h ω ∂P = 0
  integral_mul : ∀ g h, ∫ ω, W g ω * W h ω ∂P = ⟪g, h⟫

/-- `λ = l u`. -/
noncomputable def scale (p : NoisePoint) : ℝ := (3 : ℝ) ^ p.1 * p.2.1

/-- The integrand of all shells at the point `x`, (4.1). -/
noncomputable def shellKernel (γ : ℝ) (φ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  scale p ^ γ * φ ((scale p)⁻¹ • x - p.2.2)

/-- The integrand of `ψ x`, (1.4). -/
noncomputable def streamKernel (γ : ℝ) (φ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  shellKernel γ φ x p - shellKernel γ φ 0 p

/-- `ψ` is a continuous random field whose value at `x` is almost surely `∫ k x dW`. The function
`k x` must be square integrable: the class `g` is part of the statement. -/
structure IsFieldOf {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] (k : Plane → NoisePoint → ℝ)
    (W : NoiseSpace μ → Ω → ℝ) (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)) : Prop where
  measurable : Measurable ψ
  eval : ∀ x, ∃ g : NoiseSpace μ, g =ᵐ[noiseMeasure μ] k x ∧ (fun ω => ψ ω x) =ᵐ[P] W g

/-- `ψ` is the stream function (1.4) for the function `φ`, the measure `μ` and the exponent `γ`,
on the probability space `(Ω, P)`: a continuous function whose values are the integrals in (1.4)
for one noise. -/
def IsStream (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → C(Plane, ℝ)) : Prop :=
  ∃ W : NoiseSpace μ → Ω → ℝ, IsIsonormal W P ∧ IsFieldOf (streamKernel γ φ) W P ψ

/-- `S φ μ γ` holds for all parameters of the model, §1.1 and §3. -/
def ForModels (S : (Plane → ℝ) → Measure ℝ → ℝ → Prop) : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, S φ μ γ

/-- `S` holds for every stream with the parameters `φ`, `μ`, `γ`, on every probability space. A
constant that stands before `EveryStream` depends on the parameters only (§3). -/
def EveryStream (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ)
    (S : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → C(Plane, ℝ)) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)),
    IsStream φ μ γ P ψ → S P ψ

end PlanarASD
