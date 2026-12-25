module

public import PlanarASD.Defs.Sites

/-! Section 10.5, the insertion in one disk: Lemmas 10.6 and 10.7. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- **Lemma 10.6**. `λ₁ = 3 ^ n₁`, and `Ψ` is the sum of the shells `l ≤ λ₁`. The number `κ`
comes before `λ₁` and `M₂`. The function `g` is given on the plane; only its values in `[-3,3]²`
matter. The event is open in `Ψ`. Inputs: `LongShells`, `IndependentParts`, `FieldRelativeShift`,
`SmoothShift`, `ShellsLaw`, `PathEventsOpen`. -/
def Pattern.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ c₁ : ℝ, IsCountConstant φ μ γ α c₁ → ∃ κ ∈ Ioo (0 : ℝ) 1,
    ∀ n₁ : ℤ, n₁ ≤ 0 → ∀ M₂ : ℝ, ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ) (Ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
        IsFieldOf (partKernel (shells (Iic n₁)) (shellKernel γ φ)) W P Ψ →
        ∀ r : ℝ, IsTriadic r → r ≤ r₀ → ∀ g : C(Plane, ℝ), SmoothNear (closedSquare 0 6) g →
          (∀ j ≤ 2, ∀ x ∈ closedSquare 0 6, ‖iteratedFDeriv ℝ j g x‖ ≤ M₂) →
          ENNReal.ofReal c ≤ P {ω | Ψ ω + g ∈ patternCore c₁ γ α κ r}

/-- **Lemma 10.7**, the insertion in one disk. The field `Y'` is `Y_{y,R}` for any noise;
its law does not depend on `y` and `R`. The function `g` is given on the plane, and only its values
in `B̄₂` matter; it is not random. All constants depend only on the law and on `d`. Inputs:
`Pattern`, `IndependentParts`, `ShellRestriction`, `ShellsLaw`, `LocalShift`, `FieldRelativeShift`,
`PathEventsOpen`. -/
def OneDisk.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ c₁ : ℝ, IsCountConstant φ μ γ α c₁ →
    ∀ d : SiteData, d.Valid φ μ γ → ∃ c₂ κ₂ r₁ M₃ : ℝ, 0 < c₂ ∧ 0 < κ₂ ∧ 0 < r₁ ∧
      EverySiteModel φ μ γ d.lam d.ρ₀ fun P _ Y => ∀ (y : Plane) (R : ℝ), IsTriadic R → R ≤ 1 →
        ∀ q ∈ d.Z, ∀ q' ∈ d.Z, q ≠ q' → ∀ g : C(Plane, ℝ),
          (∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ 2 * d.M₀ + 2) →
          HasSmoothBound d.M₁ g →
          (∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q d.ρ₀, 3 / 4 * d.ζ < g x) →
          (∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q' d.ρ₀, g x < -(3 / 4 * d.ζ)) →
          ∀ r : ℝ, IsTriadic r → r ≤ r₁ →
            ENNReal.ofReal c₂ ≤
              P {ω | HasInsertion κ₂ M₃ c₁ γ α r q q' (g + zoom γ y R (Y y R ω))}

end PlanarASD
