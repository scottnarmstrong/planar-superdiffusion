module

public import PlanarASD.Defs.Groups

/-! Several squares at one height, §7.3, proof of Proposition 3.2. The exponent `2 - D` is `γ + α`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.groups`, proof of Lemma 7.4: the groups exist, and the edges, one for each group with at
least two elements, form a tree `τ`. The product over the edges is that of the numbers `d_U`.
Deterministic. -/
def Groups.Stmt : Prop :=
  ∀ (m : ℕ) (z : Fin m → Plane) (r : ℝ), 1 ≤ m → 0 < r → (∀ i j, i ≠ j → r ≤ ‖z i - z j‖) →
    ∃ (𝒰 : Finset (Finset (Fin m))) (d D : Finset (Fin m) → ℝ)
      (L R : Finset (Fin m) → Finset (Fin m)) (τ : SimpleGraph (Fin m)),
      IsTreeGrouping z r 𝒰 d D L R ∧ τ.IsTree ∧ ∀ w : ℝ → ℝ,
        ∏ U ∈ 𝒰 with 2 ≤ U.card, w (d U) = treeWeight τ fun i j => w ‖z i - z j‖

/-- Step `u.allcross`, (7.10), proof of Lemma 7.4, with the annuli of that proof. The
constants `c`, `C` depend on `K`. Inputs: `FieldComparison` with at most `2m` regions,
`DecayOfCorrelations`, `CrossingLayers` with `(p,q) = (1,1)`, `CrossPower`, `RoughnessTail`. -/
def GroupsCrossed.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ m : ℕ, 2 ≤ m → ∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ EveryStream φ μ γ fun P ψ =>
      ∀ r : ℝ, IsTriadic r → ∀ k : Fin m → Fin 2 → ℤ,
      (∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ ∧
        ‖meshCentre r (k i) - meshCentre r (k j)‖ ≤ 2) →
      ∀ 𝒰 d D L R, IsTreeGrouping (fun i => meshCentre r (k i)) r 𝒰 d D L R → ∀ b : ℝ, 1 ≤ b →
      ∀ s t, IsGroupRadii γ ρ K b 𝒰 d D s t → ∀ a : Fin m,
        P {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a} ≤
          ENNReal.ofReal (C * b ^ C * Real.exp (-(c * b ^ 2)) * r ^ (m * α) *
            ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α))

/-- Step `u.agree`, (7.11), proof of Lemma 7.4: the heights at the centres agree. Input:
`IndependentCoordinates` with one function for each group with at least two elements,
`SobolevTools`. -/
def GroupsAgree.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ m : ℕ, 2 ≤ m → ∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ =>
      ∀ r : ℝ, IsTriadic r → ∀ k : Fin m → Fin 2 → ℤ,
      (∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ ∧
        ‖meshCentre r (k i) - meshCentre r (k j)‖ ≤ 2) →
      ∀ 𝒰 d D L R, IsTreeGrouping (fun i => meshCentre r (k i)) r 𝒰 d D L R → ∀ b : ℝ, 1 ≤ b →
      ∀ s t, IsGroupRadii γ ρ K b 𝒰 d D s t → ∀ a : Fin m,
        P {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a ∩ groupHeights γ r b k 𝒰 L R} ≤
          P {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a} *
            ENNReal.ofReal (∏ U ∈ 𝒰 with 2 ≤ U.card, C * b * (r / d U) ^ γ)

/-- **Lemma 7.4**. The proof gives one term of the sum over the trees in (7.6), and this is
stated. The set of heights is open. Inputs: `OneSquare` for `m = 1`, `Groups`, `GroupsCrossed`,
`GroupsAgree`, `ArmsPin`. -/
def ManySquares.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ m : ℕ, 1 ≤ m → ∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 → ∀ k : Fin m → Fin 2 → ℤ,
      (∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ ∧
        ‖meshCentre r (k i) - meshCentre r (k j)‖ ≤ 2) →
      ∃ τ : SimpleGraph (Fin m), τ.IsTree ∧
        ∫⁻ ω, volume {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} ∂P ≤
          ENNReal.ofReal (C * r ^ (m * (γ + α)) * treeWeight τ fun i j =>
            ‖meshCentre r (k i) - meshCentre r (k j)‖ ^ (-(γ + α)))

/-- Step `u.countstar`, proof of Proposition 3.2: `CountMoments.Stmt` for the larger count
`N*_r(S,h)`; it is this form that §7.4 uses. Inputs: `ManySquares`, `DimensionGtOne` for
`0 < D < 2`. -/
def CountStar.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 →
      ∀ (z : Plane) (l : ℝ), r ≤ l → l ≤ 1 →
        ∫⁻ ω, ∫⁻ h : ℝ, (armCount (ψ ω) r ρ (closedSquare z l) (h - 3 * r ^ γ)
            (h + 3 * r ^ γ) : ℝ≥0∞) ^ m ∂volume ∂P ≤
          ENNReal.ofReal (C * r ^ (-(m * (2 - γ - α))) * l ^ (2 + (m - 1) * (2 - γ - α)))

end PlanarASD
