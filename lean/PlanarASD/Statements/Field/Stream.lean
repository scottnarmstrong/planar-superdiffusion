module

public import PlanarASD.Defs.Shells
public import PlanarASD.Defs.SobolevNorm
public import PlanarASD.Defs.Square

/-! Sections 4.1 and 4.2: the forms of Lemmas 4.3-4.5 that Sections 6, 7 and 10-13 use, and
elementary facts on the norms of §4.2. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

/-- Lemma 4.3(i), and Lemma 4.2 in every disk. With the random number `N`, the increments of `ψ` in
the disk of radius `R` around `z` are at most `N R^(γ-β) |x-y|^β`, and `N` has a Gaussian tail with
constants that depend neither on `z` nor on `R`. So all moments of `N` are bounded,
and `osc_S ψ ≤ 2 N l^γ` for a square `S` of side `l`. Inputs: `FieldHolderTail`,
`StreamInvariance`. -/
def StreamHolder.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ c C : ℝ, 0 < c ∧ ∀ β γ : ℝ, b ≤ β → β + b ≤ γ → γ ≤ 1 - b →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ → ∀ (z : Plane) (R : ℝ), 0 < R →
        ∃ N : Ω → ℝ, Measurable N ∧
          (∀ᵐ ω ∂P, ∀ x ∈ Metric.closedBall z R, ∀ y ∈ Metric.closedBall z R,
            |ψ ω x - ψ ω y| ≤ N ω * R ^ (γ - β) * ‖x - y‖ ^ β) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal C

/-- Lemma 4.3(i), second sentence: the moments of the oscillation in a square of any side `l > 0` at
any position. The constant comes before the square. Input: `StreamHolder`. -/
def StreamOscMoments.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∀ k : ℝ, 0 < k → ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ → ∀ (z : Plane) (l : ℝ), 0 < l →
        ∫⁻ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z l) ^ k) ∂P ≤
          ENNReal.ofReal (C * l ^ (k * γ))

/-- Lemmas 4.4(i) and 4.5 together, for `ψ`: the form that the proofs of Propositions 6.8, 6.1 and
3.2 use. `E` is an event that does not change if `F - F 0` is added, and `E = univ` is allowed. For
`ψ̃` and for parts of the noise (proofs of Lemmas 10.6 and 10.7) use `FieldRelativeShift` with
`SmoothShift` or `LocalShift`. -/
def StreamShift.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b), ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
      ∀ (F : C(Plane, ℝ)) (M : ℝ≥0), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
        homSobolevSq (1 + γ) F ≤ M → ∀ B E T : Set C(Plane, ℝ), MeasurableSet B →
        MeasurableSet E → (∀ f, f + (F - .const _ (F 0)) ∈ E ↔ f ∈ E) → B ⊆ E →
        (∀ f ∈ B, f + (F - .const _ (F 0)) ∈ T) →
        P {ω | ψ ω ∈ B} ^ 2 ≤ ENNReal.ofReal (Real.exp (C * M)) *
          P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ T}

/-- §4.3: a Borel event, or a Borel function, of the increments `ψ x - ψ z`, `x ∈ K`, is almost
surely an event, or a function, of the noise in `𝒢_z(K)`. The set `K` is arbitrary. This connects
`DependsOnInc` with the background statements on noise paths. The same holds for `ψ̃`. -/
def IncrementEvents.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (γ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)),
    IsIsonormal W P → IsFieldOf (streamKernel γ φ) W P ψ ∨ IsFieldOf (tildeKernel γ φ) W P ψ →
    ∀ (z : Plane) (K : Set Plane),
      (∀ E : Set C(Plane, ℝ), MeasurableSet E → DependsOnInc z K (· ∈ E) →
        ∃ E' : Set (NoiseSpace μ → ℝ), MeasurableSet[pathSigma (incSpace μ γ φ z K)] E' ∧
          ∀ᵐ ω ∂P, (fun g => W g ω) ∈ E' ↔ ψ ω ∈ E) ∧
      ∀ F : C(Plane, ℝ) → ℝ≥0∞, Measurable F → DependsOnInc z K F →
        ∃ F' : (NoiseSpace μ → ℝ) → ℝ≥0∞, Measurable[pathSigma (incSpace μ γ φ z K)] F' ∧
          ∀ᵐ ω ∂P, F' (fun g => W g ω) = F (ψ ω)

/-- Elementary facts on the norms of `Ḣ^s` and `H^s` for `F ∈ C_c^∞`: the scaling
(proof of Lemma 4.4, §6.5, proof of Lemma 7.4); the comparison of the two norms; interpolation
(proof of Proposition 6.2); and bounds of the norms of `H^1` and `H^2` by integrals of derivatives
(proofs of Lemmas 6.7 and 10.6). -/
def SobolevTools.Stmt : Prop :=
  ∃ C : ℝ≥0, ∀ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
    (∀ (γ r : ℝ) (z : Plane), 0 < r →
      homSobolevSq (1 + γ) (fun x => r ^ γ * F (r⁻¹ • (x - z))) = homSobolevSq (1 + γ) F) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → homSobolevSq s F ≤ sobolevSq s F ∧ sobolevSq s F ≤ sobolevSq t F) ∧
    (∀ s t θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      sobolevSq ((1 - θ) * s + θ * t) F ≤ sobolevSq s F ^ (1 - θ) * sobolevSq t F ^ θ) ∧
    ∀ j ∈ ({1, 2} : Set ℕ),
      sobolevSq j F ≤ C * ∫⁻ x, (‖F x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ j F x‖ₑ ^ 2)

end PlanarASD
