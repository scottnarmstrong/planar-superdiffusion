module

public import PlanarASD.Defs.Shells
public import PlanarASD.Defs.SobolevNorm

/-! Background statements on shifts of the noise (§4.2) and on correlations (§4.3). The shift by `h`
adds to the field of the kernel `k` the function `x ↦ ∫ k x * h` (§4.1, (4.8)). -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- Lemma 4.5, for the field of a kernel. `F` is what the shift by `h` adds. The paper assumes that
`E` is measurable with respect to the noise orthogonal to `h`; the proof uses only that the shift
does not change `E`, and this is what the uses check (in the proofs of Propositions 6.8, 6.1 and 3.2
`E` depends on increments that `F` does not change). The case `E = univ` is used in the proofs of
Proposition 6.8 and Lemmas 10.6 and 10.7. -/
def FieldRelativeShift.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ (k : Plane → NoisePoint → ℝ) (ψ : Ω → C(Plane, ℝ)), IsFieldOf k W P ψ →
    ∀ (h : NoiseSpace μ) (F : C(Plane, ℝ)), (∀ x, ∫ p, k x p * h p ∂noiseMeasure μ = F x) →
    ∀ B E T : Set C(Plane, ℝ), MeasurableSet B → MeasurableSet E → (∀ f, f + F ∈ E ↔ f ∈ E) →
      B ⊆ E → (∀ f ∈ B, f + F ∈ T) →
      P {ω | ψ ω ∈ B} ^ 2 ≤ ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
        P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ T}

/-- Lemma 4.4(i). First clause: `ψ` becomes `ψ + F - F 0`. Second clause: `h` vanishes on the shells
`l > 1`, and `ψ̃` becomes `ψ̃ + F`. The Bochner integrals converge, since `h` and the kernels are
square integrable (`KernelIncrement`). -/
def SmoothShift.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ C : ℝ≥0, ∀ γ ∈ Icc b (1 - b), ∀ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
      HasCompactSupport F →
      (∃ h : NoiseSpace μ, ‖h‖ₑ ^ 2 ≤ C * homSobolevSq (1 + γ) F ∧
        ∀ x, ∫ p, streamKernel γ φ x p * h p ∂noiseMeasure μ = F x - F 0) ∧
      ∃ h : NoiseSpace μ, ‖h‖ₑ ^ 2 ≤ C * sobolevSq (1 + γ) F ∧
        (∀ᵐ p ∂noiseMeasure μ, 0 < p.1 → h p = 0) ∧
        ∀ x, ∫ p, tildeKernel γ φ x p * h p ∂noiseMeasure μ = F x

/-- Lemma 4.4(ii), the norm of a sum of bumps. No probability. `C` depends neither on the number `n`
of the summands nor on `N`. The scales `s j` are real. -/
def BumpSumNorm.Stmt : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ≥0, ∀ γ ∈ Icc b (1 - b), ∀ (n N : ℕ) (a s : Fin n → ℝ)
    (x : Fin n → Plane) (F : Fin n → Plane → ℝ), (∀ j, 0 < s j) →
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) →
    (∀ j, sobolevSq 2 (F j) ≤ 1) → (∀ z, {j | (s j)⁻¹ • (z - x j) ∈ tsupport (F j)}.ncard ≤ N) →
    homSobolevSq (1 + γ) (fun z => ∑ j, a j * s j ^ γ * F j ((s j)⁻¹ • (z - x j))) ≤
      C * N * ∑ j, ENNReal.ofReal (a j ^ 2)

/-- Lemma 4.4(iv): `h` lives on the shell `3 ^ n` and at physical points in the support of `F`. The
proof of Lemma 10.7 takes `h` also as a shift of the part of the noise of `Y`, which contains all
these points. -/
def LocalShift.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
    ∀ (m : ℕ) (A₀ : ℝ), (∀ x, A₀ ≤ ‖x‖ → φ x = 0) → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℤ, n₀ ≤ 0 ∧ ∀ n ≤ n₀, ∃ (h : NoiseSpace μ) (F' : Plane → ℝ),
      (∀ᵐ p ∂noiseMeasure μ, h p ≠ 0 → p.1 = n ∧ physicalPoint p ∈ tsupport F) ∧
      (∀ x, ∫ p, tildeKernel γ φ x p * h p ∂noiseMeasure μ = F' x) ∧ ContDiff ℝ (⊤ : ℕ∞) F' ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (fun z => F' z - F z) x‖ ≤ ε) ∧
      tsupport F' ⊆ Metric.cthickening (A₀ * (3 : ℝ) ^ n) (tsupport F)

/-- Lemma 4.4(iii), for `ψ̃`: the law of the field is the law of `ψ' + c N^{-1/2} ∑ t_j F_j`, where
`ν` is the law of `ψ'`. The product measure says that `ψ'` and the normal variables `t_j` are
independent. `c` depends neither on the number `n` of the functions nor on `N` or the functions. -/
def IndependentCoordinatesTilde.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc b (1 - b), ∀ (n N : ℕ) (F : Fin n → C(Plane, ℝ)),
      1 ≤ N → (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) →
      (∀ j, sobolevSq (1 + γ) (F j) ≤ 1) → (∀ z, {j | z ∈ tsupport (F j)}.ncard ≤ N) →
      ∃ ν : Measure C(Plane, ℝ), IsProbabilityMeasure ν ∧
        IsGaussianProcess (fun x (f : C(Plane, ℝ)) => f x) ν ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
          IsFieldOf (tildeKernel γ φ) W P ψ →
          P.map ψ = (ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
            fun q => q.1 + (c / √N) • ∑ j, q.2 j • F j

/-- Lemma 4.4(iii), for `ψ`: the homogeneous norm, and `F j - F j 0` in place of `F j`. -/
def IndependentCoordinates.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc b (1 - b), ∀ (n N : ℕ) (F : Fin n → C(Plane, ℝ)),
      1 ≤ N → (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) →
      (∀ j, homSobolevSq (1 + γ) (F j) ≤ 1) → (∀ z, {j | z ∈ tsupport (F j)}.ncard ≤ N) →
      ∃ ν : Measure C(Plane, ℝ), IsProbabilityMeasure ν ∧
        IsGaussianProcess (fun x (f : C(Plane, ℝ)) => f x) ν ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
          P.map ψ = (ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
            fun q => q.1 + (c / √N) • ∑ j, q.2 j • (F j - .const _ (F j 0))

/-- Lemma 4.3(ii): with positive probability the stream is close to a given smooth function on a
disk. The event is measurable: by continuity it is an open condition on `ψ ω`. -/
def StreamSupport.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ → ∀ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
      HasCompactSupport F → ∀ R δ : ℝ, 0 < δ →
        0 < P {ω | ∀ x ∈ Metric.closedBall (0 : Plane) R, |ψ ω x - F x + F 0| < δ}

/-- Lemma 4.6, decay of correlations, with `ξ₀ = min(γ, 1-γ)/2`. The proof contains the steps
`u.longHS` and `u.centre`. For subsets of these regions use `incSpace_mono` and `HSLe.mono`. -/
def DecayOfCorrelations.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc b (1 - b), ∀ (z y : Plane) (r R : ℝ), 0 < r →
      10 * r ≤ R →
      (‖z - y‖ ≤ R / 3 →
        HSLe (incSpace μ γ φ z (Metric.closedBall z r)) (incSpace μ γ φ y (Metric.ball y R)ᶜ)
          (C * (r / R) ^ (min γ (1 - γ) / 2))) ∧
      ∀ s : ℝ, 0 < s → 10 * s ≤ R → ‖z - y‖ = R →
        HSLe (incSpace μ γ φ z (Metric.closedBall z r)) (incSpace μ γ φ y (Metric.closedBall y s))
          (C * (r * s / R ^ 2) ^ (min γ (1 - γ) / 2))

end PlanarASD
