module

public import PlanarASD.Defs.Crossing
public import PlanarASD.Defs.Contour
public import PlanarASD.Defs.Inverse
public import PlanarASD.Defs.Motion

/-! **The main theorems:** Theorems A, B, C, D and Corollary 1.1. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Theorem A**. The first line says that streams exist; `D = 2 - γ - α` lies in
`(1, 2 - γ)` because `0 < α < 1 - γ`. -/
def TheoremA.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    (∀ γ ∈ Ioo (0 : ℝ) 1, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → C(Plane, ℝ)),
      IsProbabilityMeasure P ∧ IsStream φ μ γ P ψ) ∧
    ∃ α : ℝ → ℝ, ContinuousOn α (Ioo 0 1) ∧
      (∀ γ ∈ Ioo (0 : ℝ) 1, 0 < α γ ∧ α γ < 1 - γ ∧ IsCrossingExponent φ μ γ (α γ) ∧
        (γ ≤ 1 / 2 → excess γ (α γ) < 0) ∧ (2 / 3 ≤ γ → 0 < excess γ (α γ))) ∧
      ∃ γc ∈ Ioo (1 / 2 : ℝ) (2 / 3), excess γc (α γc) = 0 ∧ ∀ γ ∈ Ioo 0 γc, excess γ (α γ) < 0

/-- **Corollary 1.1**, the box dimension of the contours, with `D = 2 - γ - α`. -/
def ContourDimension.Stmt : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P,
    (∀ K, IsContour (ψ ω) K → Bornology.IsBounded K ∧ UpperBoxDimLE K (2 - γ - α)) ∧
      ∃ K, IsContour (ψ ω) K ∧ UpperBoxDimLE K (2 - γ - α) ∧ LowerBoxDimGE K (2 - γ - α)

/-- **Theorem B**, with `c(ν) = meanInv P ψ ν` and `F = excess γ α`. The constant `c₀`
does not depend on the stream. The second clause says that the expectation in `c(ν)` is meaningful
for every `ν > 0`. -/
def TheoremB.Stmt : Prop :=
  ForExponents fun φ μ γ α =>
    (∃ c₀ : ℝ, 0 < c₀ ∧ EveryStream φ μ γ fun P ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      c₀ * ν ^ (-(excess γ α / γ)) ≤ meanInv P (fun ω => ψ ω) ν) ∧
    EveryStream φ μ γ fun P ψ =>
      (∀ ν : ℝ, 0 < ν → Integrable (fun ω => (coarseInv (openSquare 0 1) ν (ψ ω)).trace) P) ∧
      Tendsto (fun ν : ℝ => Real.log (meanInv P (fun ω => ψ ω) ν) / Real.log (1 / ν)) (𝓝[>] 0)
        (𝓝 (max (excess γ α) 0 / γ)) ∧
      ((∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M) ↔ excess γ α < 0)

/-- Theorem C for one stream `ψ : Plane → ℝ`: there is exactly one family of laws which
is the diffusion (§1.1), and it moves as stated. -/
def TheoremCQuenched (z ν : ℝ) (ψ : Plane → ℝ) : Prop :=
  ∃ P, IsDiffusion ν ψ P ∧ (∀ P', IsDiffusion ν ψ P' → P' = P) ∧ QuenchedMotion z P

/-- **Theorem C**, with `z = 2 - γ + F₊`. The null set depends on `ν`, and not on the
starting point or on the power `p`. -/
def TheoremC.Stmt : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun Pr ψ =>
    ∀ ν : ℝ, 0 < ν → ∀ᵐ ω ∂Pr, TheoremCQuenched (2 - γ + max (excess γ α) 0) ν (ψ ω)

/-- **Theorem D**. The first clause says that the diffusion exists and is unique, for
almost every stream and all `ν` (§1.1, Proposition 12.4). The constants come before the stream, `ν`
and `t`. In the last clause, on the averaged second moment, measurability is asserted. -/
def TheoremD.Stmt : Prop :=
  ForExponents fun φ μ γ α => excess γ α < 0 →
    (EveryStream φ μ γ fun Pr ψ => ∀ᵐ ω ∂Pr, ∀ ν : ℝ, 0 < ν → ∃! P, IsDiffusion ν (ψ ω) P) ∧
    (∀ p q : ℝ, 0 < p → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
      ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
        ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
          ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂Pr, ∀ P, IsDiffusion ν (ψ ω) P →
            ENNReal.ofReal ((A ω)⁻¹ * (t : ℝ) ^ (1 / (2 - γ))) ≤ spread P p t ∧
            spread P p t ≤ maximal P p t ∧
            maximal P p t ≤ ENNReal.ofReal (A ω * (t : ℝ) ^ (1 / (2 - γ)))) ∧
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
      ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
        ∀ P : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (P ω)) →
          AEMeasurable (fun ω => ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0)) Pr ∧
          ENNReal.ofReal (C⁻¹ * (t : ℝ) ^ (2 / (2 - γ))) ≤
            ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ∧
          ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ≤
            ENNReal.ofReal (C * (t : ℝ) ^ (2 / (2 - γ)))

end PlanarASD
