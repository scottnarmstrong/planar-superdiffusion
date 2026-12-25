module

public import PlanarASD.Defs.Sites

/-! Section 10.4, a typical radius near every point. The proof of Lemma 10.5 treats the
four properties of a typical radius separately; each of them has a statement here, in the order in
which the numbers `ζ`, `M₀`, `ρ₀`, `λ`, `M₁` are chosen. `TypicalRadius.proof_of` puts them
together. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The norm of the part of `h` on the shell `3 ^ n`, proof of Lemma 10.5. -/
noncomputable def shellNorm {μ : Measure ℝ} (h : NoiseSpace μ) (n : ℤ) : ℝ :=
  √(∫ p in shells {n}, h p ^ 2 ∂noiseMeasure μ)

/-- Step `u.many.radii`, (10.9), (10.10), proof of Lemma 10.5. The radii are `R = 3 ^ m`, `m ∈ Θ`,
for an arbitrary finite set `Θ`, and `X_R = Φ m (X)` is a function of finitely many fields of one
noise, as in `FieldConcentration`; `min(l/R, R/l)^κ = 3^(-κ|n-m|)` for `l = 3 ^ n`. The constant
depends on `κ` only. The series converges, since `shellNorm h n ≤ ‖h‖`. Input:
`FieldConcentration`. -/
def ManyRadii.Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ),
    IsIsonormal W P → ∀ (ι : Type) [Fintype ι] (k : ι → Plane → NoisePoint → ℝ)
      (X : ι → Ω → C(Plane, ℝ)), (∀ i, IsFieldOf (k i) W P (X i)) →
      ∀ (Θ : Finset ℤ) (Φ : ℤ → (ι → C(Plane, ℝ)) → ℝ) (A₁ : ℝ), 0 < A₁ →
      (∀ m ∈ Θ, Measurable (Φ m) ∧ (∀ f, 0 ≤ Φ m f) ∧
        ∫⁻ ω, ENNReal.ofReal (Φ m fun i => X i ω) ∂P ≤ ENNReal.ofReal A₁) →
      (∀ h : NoiseSpace μ, ∃ F : ι → C(Plane, ℝ),
        (∀ i x, ∫ p, k i x p * h p ∂noiseMeasure μ = F i x) ∧
        ∀ᵐ ω ∂P, ∀ m ∈ Θ, |Φ m (fun i => X i ω + F i) - Φ m fun i => X i ω| ≤
          A₁ * ∑' n : ℤ, shellNorm h n * (3 : ℝ) ^ (-(κ * |(n : ℝ) - m|))) →
      ∀ t : ℝ, 8 * A₁ ≤ t →
        P {ω | Θ.card ≤ 4 * {m ∈ (Θ : Set ℤ) | t < Φ m fun i => X i ω}.ncard} ≤
          ENNReal.ofReal (2 * Real.exp (-(c * Θ.card * (t / A₁) ^ 2)))

/-- Steps `u.entrance` and `u.entrance.many`, proof of Lemma 10.5: property (i) of a typical radius
holds for most radii. It depends only on increments, so it is stated for `ψ`. Inputs:
`LongExcursions`, `PathNets`, `IndependentCoordinates`, `Thresholds`, `ProductAnnuli`,
`StreamInvariance`. -/
def TypicalEntrance.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ ζ ∈ Ioo (0 : ℝ) (1 / 10), ∃ L₀ : ℝ, 0 < L₀ ∧
    EveryStream φ μ γ fun P ψ => ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane,
      MostRadii P L fun R ω => EntersDisk ζ (rebase γ y R (ψ ω)) ∧
        EntersDisk ζ (-rebase γ y R (ψ ω))

/-- Step `u.typ.holder`, proof of Lemma 10.5: property (ii) for most radii. Inputs: `ManyRadii`,
`StreamHolder`, `ShellShift`, `StreamInvariance`. -/
def TypicalHolder.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
    EveryStream φ μ γ fun P ψ => ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane,
      MostRadii P L fun R ω => ∀ x ∈ Metric.closedBall (0 : Plane) 2,
        ∀ x' ∈ Metric.closedBall (0 : Plane) 2,
          |rebase γ y R (ψ ω) x - rebase γ y R (ψ ω) x'| ≤ M₀ * ‖x - x'‖ ^ (γ / 2)

/-- Step `u.typ.Y`, proof of Lemma 10.5: for all small `λ`, the bound of the mean of `sup |Y_{y,R}|`
in Lemma 10.5, and property (iii) for most radii. `λ₀` does not depend on `ρ₀`, since the bounds
hold for the noise in every set of physical points. Inputs: `ManyRadii`, `FieldHolderTail` for parts
of `ψ̃`, `ShellsLaw`, `ShellShift`. -/
def TypicalReplaced.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ ζ : ℝ, 0 < ζ → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, IsTriadic lam → lam ≤ lam₀ → lam ≤ 1 → ∀ ρ₀ ∈ Ioc (0 : ℝ) (1 / 4),
      (EverySiteModel φ μ γ lam ρ₀ fun P _ Y => ∀ (y : Plane) (R : ℝ), IsTriadic R → R ≤ 1 →
        ∫⁻ ω, ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖zoom γ y R (Y y R ω) x‖ₑ ∂P ≤
          ENNReal.ofReal (ζ / 8)) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ EverySiteModel φ μ γ lam ρ₀ fun P _ Y =>
        ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane, MostRadii P L fun R ω =>
          ∀ x ∈ Metric.closedBall (0 : Plane) 2, |zoom γ y R (Y y R ω) x| ≤ ζ / 4

/-- Step `u.typ.smooth`, proof of Lemma 10.5: property (iv) for most radii; the smoothness is part
of the property. By (10.8) only the shells `l > λ R` contribute to `f - Y` on `B_{2-ρ₀/2}`, up to a
constant. Inputs: `ManyRadii`, `ShellRestriction`, `ShellSmooth`, `LongShells`, `ShellShift`. -/
def TypicalSmooth.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ A₀ : ℝ, 0 < A₀ → (∀ x, A₀ ≤ ‖x‖ → φ x = 0) →
    ∀ ρ₀ ∈ Ioc (0 : ℝ) (1 / 4), ∀ lam : ℝ, IsTriadic lam → lam ≤ 1 / 27 → A₀ * lam ≤ ρ₀ / 8 →
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∃ L₀ : ℝ, 0 < L₀ ∧ EverySiteModel φ μ γ lam ρ₀ fun P ψ Y =>
      ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane, MostRadii P L fun R ω =>
        HasSmoothBound M₁ (rebase γ y R (ψ ω) - zoom γ y R (Y y R ω))

/-- The finite set `𝒵`, §10.4: every point of the circle of radius `2` is joined in the circle to a
point of `𝒵` by a path within the distance `ρ₀`. -/
def CircleNet.Stmt : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ Z : Finset Plane, (∀ z ∈ Z, ‖z‖ = 2) ∧ ∀ q : Plane, ‖q‖ = 2 →
    ∃ z ∈ Z, JoinedIn (Metric.sphere 0 2 ∩ Metric.closedBall z ρ₀) q z

/-- **Lemma 10.5**, with the choice of `𝒵` and `x.points` (§10.4). `L₀` does not depend on `y`. The
exceptional event need not be measurable; the bound is for the outer measure, and this is what the
proof of Proposition 10.1 needs. The radius `A₀` of a disk that contains the support of `φ` is fixed
before `γ` (`docs/constants.md`), so the binders of `ForModels` are written out. Inputs:
`TypicalEntrance`, `TypicalHolder`, `TypicalReplaced`, `TypicalSmooth`, `CircleNet`. -/
def TypicalRadius.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ A₀ : ℝ, 0 < A₀ → (∀ x, A₀ ≤ ‖x‖ → φ x = 0) → ∀ γ ∈ Ioo (0 : ℝ) 1,
    ∃ d : SiteData, d.A₀ = A₀ ∧ d.Valid φ μ γ ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      EverySiteModel φ μ γ d.lam d.ρ₀ fun P ψ Y => ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane,
        P {ω | ¬ ∃ R ∈ siteRadii L, IsTypical d γ (rebase γ y R (ψ ω)) (zoom γ y R (Y y R ω))} ≤
          ENNReal.ofReal (L ^ 4)

end PlanarASD
