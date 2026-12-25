module

public import PlanarASD.Defs.Noise

/-! Background statements on the noise. They concern an arbitrary isonormal family (§4.1) and use
neither a kernel nor the exponent. Measurability: `IsIsonormal` contains the measurability of every
`W h`, so the path `ω ↦ (W g ω)_g` is measurable for the product `σ`-algebra, and all events below
are measurable sets of paths. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- There is an isonormal family on every separable real Hilbert space (§1.1, §4.1). -/
def IsonormalExists.Stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H],
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIsonormal W P

/-- Two independent noises are combined to one noise. Uses: `B = 0`, isometries (§1.1);
`A = B = 2^{-1/2}`, an independent copy (proof of Lemma 4.3); `A`, `B` the restrictions to a set and
to its complement, resampling (proof of Lemma 10.8); `H' = ℝ^k`, independent normal variables (proof
of Lemma 4.4). -/
def NoiseCombine.Stmt : Prop :=
  ∀ (H H' Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : H → Ω → ℝ) (W' : H' → Ω → ℝ), IsIsonormal W P → IsIsonormal W' P →
    IndepFun (fun ω g => W g ω) (fun ω g => W' g ω) P →
    ∀ (A : H →L[ℝ] H) (B : H →L[ℝ] H'), (∀ g h, ⟪A g, A h⟫ + ⟪B g, B h⟫ = ⟪g, h⟫) →
      IsIsonormal (fun h ω => W (A h) ω + W' (B h) ω) P

/-- Step `u.CM`, the Cameron-Martin formula (4.3), §4.1, for events of noise paths. -/
def CameronMartin.Stmt : Prop :=
  ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ), IsIsonormal W P → ∀ (h : H) (B : Set (H → ℝ)),
    MeasurableSet B → P {ω | noiseShift (-h) (fun g => W g ω) ∈ B} =
      ∫⁻ ω in {ω | (fun g => W g ω) ∈ B}, ENNReal.ofReal (Real.exp (-W h ω - ‖h‖ ^ 2 / 2)) ∂P

/-- Lemma 4.5, for events of noise paths. There is no division, so it is not necessary to assume
that `B` and `E` have positive probability. `E` is an event of the noise orthogonal to `h`. The form
for fields is `FieldRelativeShift`. -/
def RelativeShift.Stmt : Prop :=
  ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ), IsIsonormal W P → ∀ (h : H) (B E T : Set (H → ℝ)),
    MeasurableSet B → MeasurableSet[pathSigma (Submodule.span ℝ {h})ᗮ] E → B ⊆ E →
    (∀ w ∈ B, noiseShift h w ∈ T) →
    P {ω | (fun g => W g ω) ∈ B} ^ 2 ≤ ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
      P {ω | (fun g => W g ω) ∈ E} * P {ω | (fun g => W g ω) ∈ T}

/-- The inequality of Lemma 4.7. `ρ i j` is a bound of the correlation of `G i` and `G j`; it is not
negative, also if a space is zero. The functions have values in `[0, ∞]`. The cases of annuli and
squares are `ProductAnnuli` and `ProductSquares`. -/
def ProductInequality.Stmt : Prop :=
  ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ),
    IsIsonormal W P → ∀ (n : ℕ) (G : Fin n → Submodule ℝ H) (ρ : Fin n → Fin n → ℝ) (q : ℝ),
    1 ≤ q → (∀ i j, ρ i j = ρ j i) → (∀ i j, 0 ≤ ρ i j) →
    (∀ i j, ∀ g ∈ G i, ∀ h ∈ G j, |⟪g, h⟫| ≤ ρ i j * (‖g‖ * ‖h‖)) → (∀ i, ∑ j, ρ i j ≤ q) →
    ∀ F : Fin n → (H → ℝ) → ℝ≥0∞, (∀ i, Measurable[pathSigma (G i)] (F i)) →
      ∫⁻ ω, ∏ i, F i (fun g => W g ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (fun g => W g ω) ^ q ∂P) ^ (1 / q)

/-- The first part of Lemma 4.8, with the constant of the paper. The Lipschitz condition is assumed
for almost every noise, for each `h` separately (proof of Lemma 4.8); Section 10 has it only in this
form. The form for fields is `FieldConcentration`. -/
def Concentration.Stmt : Prop :=
  ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ),
    IsIsonormal W P → ∀ F : (H → ℝ) → ℝ, Measurable F → ∀ σ : ℝ, 0 < σ →
    (∀ h : H, ∀ᵐ ω ∂P, |F (noiseShift h fun g => W g ω) - F fun g => W g ω| ≤ σ * ‖h‖) →
    Integrable (fun ω => F fun g => W g ω) P ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |F (fun g => W g ω) - ∫ ω', F (fun g => W g ω') ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))

/-- Lemma 6.6. The spaces are `G a i`, with the layers `G a i ⊓ (G a (i + 1))ᗮ`. The product law `π`
is the law of `k` independent copies of the noise, one for each space. The two conclusions are (6.5)
without division: `D = ∏ P[E_a]`, `p = P[E ∩ T]`, `q = π[E ∩ T]`. The constants come before the
spaces, `g` and `A`. The form for fields, which contains (6.8), is `FieldComparison`. -/
def Comparison.Stmt : Prop :=
  ∀ (k : ℕ) (C₀ ξ : ℝ), 0 < ξ →
    ∃ c C : ℝ, 0 < c ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [SecondCountableTopology H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (W : H → Ω → ℝ), IsIsonormal W P →
      ∀ (G : Fin k → ℕ → Submodule ℝ H) (g A : ℝ), (∀ a i, IsClosed (G a i : Set H)) →
      (∀ a, Antitone (G a)) → (∀ a, ∃ i, G a i = ⊥) → 0 ≤ g → 1 ≤ A →
      A * (3 : ℝ) ^ (-(ξ * g)) ≤ c →
      (∀ a a', a ≠ a' → ∀ i j : ℕ, HSLe (G a i ⊓ (G a (i + 1))ᗮ) (G a' j ⊓ (G a' (j + 1))ᗮ)
        (C₀ * (3 : ℝ) ^ (-(ξ * (g + i + j))))) →
      ∀ E : Fin k → Set (H → ℝ), (∀ a, MeasurableSet[pathSigma (G a 0)] (E a)) →
      (∀ a, P {ω | (fun h => W h ω) ∈ E a} ≠ 0) →
      (∀ a (i : ℕ) (S : Set (H → ℝ)), MeasurableSet[pathSigma (G a i ⊓ (G a (i + 1))ᗮ)] S →
        P {ω | (fun h => W h ω) ∈ S ∩ E a} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) *
          P {ω | (fun h => W h ω) ∈ S} * P {ω | (fun h => W h ω) ∈ E a}) →
      ∀ T : Set (Fin k → H → ℝ),
        MeasurableSet[⨆ a, (pathSigma (G a 0)).comap fun w : Fin k → H → ℝ => w a] T →
        let D := ∏ a, P {ω | (fun h => W h ω) ∈ E a}
        let p := P {ω | (∀ a, (fun h => W h ω) ∈ E a) ∧ (fun _ h => W h ω) ∈ T}
        let q := (Measure.pi fun _ : Fin k => P)
          {ω | (∀ a, (fun h => W h (ω a)) ∈ E a) ∧ (fun a h => W h (ω a)) ∈ T}
        q ^ 2 ≤ ENNReal.ofReal C * p * D ∧ p ^ 2 ≤ ENNReal.ofReal C * q * D

end PlanarASD
