module

public import PlanarASD.Defs.Shells
public import PlanarASD.Defs.Square

/-! Section 4.4, for events and functions of the field: Lemma 4.7(i), (ii), Lemma 4.8, and Lemma
6.6 with the verification of its hypothesis on the densities. "Measurable with respect to `𝒢_z(K)`"
(§4.3) is: Borel on `C(ℝ², ℝ)`, and `DependsOnInc z K`. For `ψ̃` use that `ψ̃ - ψ̃ 0` is a stream
and has the same increments (§4.1). The functions have values in `[0, ∞]`; for events take
indicators. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Lemma 4.7(i). The exponent `q` is chosen before the
finite set `J` and the centre `z`. Inputs: `ProductInequality`, `DecayOfCorrelations`,
`IncrementEvents`. -/
def ProductAnnuli.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∀ a : ℕ, ∃ q : ℝ, 1 ≤ q ∧ ∀ γ ∈ Icc b (1 - b),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
        ∀ (z : Plane) (J : Finset ℤ) (F : ℤ → C(Plane, ℝ) → ℝ≥0∞), (∀ j ∈ J, Measurable (F j)) →
        (∀ j ∈ J, DependsOnInc z {x | (3 : ℝ) ^ j ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ (3 : ℝ) ^ (j + a)} (F j)) →
        ∫⁻ ω, ∏ j ∈ J, F j (ψ ω) ∂P ≤ ∏ j ∈ J, (∫⁻ ω, F j (ψ ω) ^ q ∂P) ^ (1 / q)

/-- Lemma 4.7(ii), with `ξ₀ = min(γ, 1-γ)/2`. First clause: `n` distinct mesh squares of side `r`
(proof of Proposition 3.1). Second clause: `n` squares of side `s`, whose centres have mutual
distances at least `k s`, `k ≥ 20` (proof of Lemma 13.6). `C` does not depend on `n`, `k`, `r`, `s`.
"It applies with `q`" also means: with every larger exponent. -/
def ProductSquares.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 1 ≤ C ∧ ∀ γ ∈ Icc b (1 - b),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
        ∀ (n : ℕ) (F : Fin n → C(Plane, ℝ) → ℝ≥0∞) (q : ℝ), 1 ≤ n → (∀ i, Measurable (F i)) →
        (∀ (r : ℝ) (m : Fin n → Fin 2 → ℤ), 0 < r → Function.Injective m →
          (∀ i, DependsOnInc (meshCentre r (m i)) (meshSquare r (m i)) (F i)) →
          C * (n : ℝ) ^ (1 - min γ (1 - γ) / 2) ≤ q →
          ∫⁻ ω, ∏ i, F i (ψ ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q)) ∧
        ∀ (s k : ℝ) (z : Fin n → Plane), 0 < s → 20 ≤ k →
          (∀ i j, i ≠ j → k * s ≤ ‖z i - z j‖) →
          (∀ i, DependsOnInc (z i) (closedSquare (z i) s) (F i)) →
          1 + C * (n : ℝ) ^ (1 - min γ (1 - γ) / 2) * k ^ (-min γ (1 - γ)) ≤ q →
          ∫⁻ ω, ∏ i, F i (ψ ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q)

/-- Lemma 4.8, for a function `Φ` of finitely many fields of one noise; this is the form of the
proof of Lemma 10.5, where the fields are `ψ̃` and the parts `Y_{y,R}`. The function
`F i` is what the shift by `h` adds to the field `X i`. The Lipschitz condition is needed for almost
every realization only, so `Φ` may be a seminorm that is finite almost surely. Input:
`Concentration`. -/
def FieldConcentration.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ (ι : Type) [Fintype ι] (k : ι → Plane → NoisePoint → ℝ) (X : ι → Ω → C(Plane, ℝ)),
      (∀ i, IsFieldOf (k i) W P (X i)) → ∀ Φ : (ι → C(Plane, ℝ)) → ℝ, Measurable Φ →
      ∀ σ : ℝ, 0 < σ →
      (∀ h : NoiseSpace μ, ∃ F : ι → C(Plane, ℝ),
        (∀ i x, ∫ p, k i x p * h p ∂noiseMeasure μ = F i x) ∧
        ∀ᵐ ω ∂P, |Φ (fun i => X i ω + F i) - Φ fun i => X i ω| ≤ σ * ‖h‖) →
      Integrable (fun ω => Φ fun i => X i ω) P ∧ ∀ t : ℝ, 0 ≤ t →
        P {ω | t ≤ |Φ (fun i => X i ω) - ∫ ω', Φ (fun i => X i ω') ∂P|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))

/-- Lemma 6.6, with the steps `u.layers` and `u.densityratio` (§6.4), for the field. The regions
`K a 0 ⊇ K a 1 ⊇ …` with centres `z a` are empty in the end; `K a i = ∅` takes the place of
`𝒢^i = {0}`. The hypothesis on the densities is the one that all uses verify by (6.8):
if `K a i` is not empty, then `E a` is contained in an event `E'` of the region `K a (i + 1)` with
`P[E'] ≤ e^{A(1+i)} P[E a]`. The covariances are bounded by `DecayOfCorrelations`. Conclusion as in
`Comparison`: `q` is the probability for `k` independent copies of `ψ`. Inputs: `Comparison`,
`IncrementEvents`. -/
def FieldComparison.Stmt : Prop :=
  ∀ (k : ℕ) (C₀ ξ : ℝ), 0 < ξ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (γ : ℝ) (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
      ∀ (z : Fin k → Plane) (K : Fin k → ℕ → Set Plane) (g A : ℝ), (∀ a, Antitone (K a)) →
      (∀ a, ∃ i, K a i = ∅) → 0 ≤ g → 1 ≤ A → A * (3 : ℝ) ^ (-(ξ * g)) ≤ c →
      (∀ a a', a ≠ a' → ∀ i j : ℕ, HSLe (incSpace μ γ φ (z a) (K a i))
        (incSpace μ γ φ (z a') (K a' j)) (C₀ * (3 : ℝ) ^ (-(ξ * (g + i + j))))) →
      ∀ E : Fin k → Set C(Plane, ℝ), (∀ a, MeasurableSet (E a)) →
      (∀ a, DependsOnInc (z a) (K a 0) (· ∈ E a)) → (∀ a, P {ω | ψ ω ∈ E a} ≠ 0) →
      (∀ a (i : ℕ), (K a i).Nonempty → ∃ E' : Set C(Plane, ℝ), MeasurableSet E' ∧
        DependsOnInc (z a) (K a (i + 1)) (· ∈ E') ∧ E a ⊆ E' ∧
        P {ω | ψ ω ∈ E'} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) * P {ω | ψ ω ∈ E a}) →
      ∀ T : Set (Fin k → C(Plane, ℝ)), MeasurableSet T →
      (∀ f f' : Fin k → C(Plane, ℝ),
        (∀ a, ∀ x ∈ K a 0, f a x - f a (z a) = f' a x - f' a (z a)) → (f ∈ T ↔ f' ∈ T)) →
      let D := ∏ a, P {ω | ψ ω ∈ E a}
      let p := P {ω | (∀ a, ψ ω ∈ E a) ∧ (fun _ => ψ ω) ∈ T}
      let q := (Measure.pi fun _ : Fin k => P)
        {ω | (∀ a, ψ (ω a) ∈ E a) ∧ (fun a => ψ (ω a)) ∈ T}
      q ^ 2 ≤ ENNReal.ofReal C * p * D ∧ p ^ 2 ≤ ENNReal.ofReal C * q * D

end PlanarASD
