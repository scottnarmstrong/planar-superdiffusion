module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.RandomTime

/-! Section 12.3, the density at a random time: Lemmas 12.8 and 12.9. The convention of that
section, `sup_{0<ν≤1} c(ν) < ∞`, is a hypothesis here; `c` depends on the parameters only, so it is
a hypothesis on every stream, and the constants may depend on its bound. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- §12.3: if `c` is bounded, then the hypothesis of Proposition 12.6 holds with `H = 1` and
`σ = γ`, uniformly in `ν ∈ (0,1]`. Inputs: `Moments`, `CoarseNormBounds`, `StreamExists` (one bound
of `c` for all streams). -/
def BoundedMoments.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∃ K : ℝ → ℝ, EveryStream φ μ γ fun P ψ => ∀ ν ∈ Ioc (0 : ℝ) 1, HasInverseMoments P ψ ν 1 γ K

/-- (12.22), §12.3: if `c` is bounded, the exit from the disk of radius `R` up to the time one has
mean probability at most `C R^{-N}`. Inputs: `BoundedMoments`, `ExitLarge`. -/
def ExitOne.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      ∀ R : ℝ, 1 ≤ R → MeanProbLE Pr ν ψ 0 (fun _ => reaches 0 R 1) (ENNReal.ofReal (C * R ^ (-N)))

/-- (12.24), proof of Lemma 12.8, for one step: the time `τ` has the law `θ`, `e` is exponential
with the rate `λ`, and `f`, `u` are the densities of the killed particle at the times `τ` and
`e + τ`. If `f ∈ L²`, then `u ∈ H¹₀` and `-∇·((νI - ψJ)∇u) = λ(f - u)`. Inputs: `IsKilledDensity`,
`EvolutionResolvent`, `EvolutionUnique`, `DiffusionDensity`. -/
def KilledTimeResolvent.Stmt : Prop :=
  ∀ (ν l lam : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (z x : Plane) (q : ℝ → Plane → ℝ)
    (θ : Measure ℝ≥0) [IsProbabilityMeasure θ], 0 < ν → IsSublinear ψ → IsDiffusion ν ψ P →
    0 < l → 0 < lam → x ∈ openSquare z l → IsKilledDensity ν ψ P (openSquare z l) x q → θ {0} = 0 →
    let f := fun y => ∫⁻ t : ℝ≥0, ENNReal.ofReal (q t y) ∂θ
    let u := fun y => ∫⁻ t : ℝ≥0, ENNReal.ofReal (q t y) ∂((expTime lam).conv θ)
    ∫⁻ y, f y ^ 2 < ⊤ → ∫⁻ y, u y ^ 2 ≤ ∫⁻ y, f y ^ 2 ∧
      IsDirichletSolution ν (fun y => -ψ y) (openSquare z l) lam (fun y => lam * (f y).toReal)
        fun y => (u y).toReal

/-- The recursion of the proof of Lemma 12.8 for one stream: (12.27), averaged over the position of
the grid. The time `τ` has the law `θ`, `e` is exponential with the rate `λ ≥ 1` (the paper has
`λ = 4^k`), and `u`, `u'` are the densities of the particle at the times `e + τ` and `τ`. The
constant `C₁` is absolute; `C_κ` depends on `κ` and `γ`. Inputs: `KilledTimeResolvent`,
`KilledDensity`, `SourceOsc`, `BKBounds`, `LocalBoundMeasurable`. -/
def DensityRecursion.Stmt : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (ν lam : ℝ) (ψ : C(Plane, ℝ)) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ) (x : Plane)
      (θ : Measure ℝ≥0) [IsProbabilityMeasure θ], 0 < ν → IsSublinear ψ → IsDiffusion ν ψ P →
      IsTransitionDensity P p → 1 ≤ lam → θ {0} = 0 →
      ∫⁻ y, timeDensity p ((expTime lam).conv θ) x y ^ 2 ≤
        ENNReal.ofReal (C₁ * κ) * (∫⁻ y, timeDensity p θ x y ^ 2) +
        ENNReal.ofReal (C * lam ^ (2 / cellPower γ)) *
          ∫⁻ y, originWeight γ ν (recentre y ψ) * timeDensity p ((expTime lam).conv θ) x y

/-- **Lemma 12.8**, for every starting point `x`. The
number of the steps depends on `ν`, the constant does not. Inputs: `DensityRecursion`,
`DiffusionDensity` (the bound (12.23)), `RandomEnvironment`, `LocalInverse`,
`BoundedMoments`, `StreamKernelExists` and `DensityMeasurable` (measurability). -/
def RandomTimeDensity.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      ∀ Q p, IsParticleFamily Pr ν ψ Q p → ∀ x : Plane,
        AEMeasurable (fun ω => ∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) Pr ∧
        ∫⁻ ω, (∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) ^ q ∂Pr ≤ ENNReal.ofReal C

/-- **Lemma 12.9**, (12.29). Joint measurability in `(ω, y)` is asserted for the use of Fubini's
theorem in the proof of Proposition 12.10. Inputs: `RandomTimeDensity`,
`DensityChapmanKolmogorov`, `DensityDuality`, `DensityMeasurable`, `StreamInvariance`. -/
def TwoTimesMoments.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      ∀ Q p, IsParticleFamily Pr ν ψ Q p → ∀ x : Plane,
        AEMeasurable (fun a : Ω × Plane =>
          timeDensity (p a.1) ((timeLaw ν).conv (timeLaw ν)) x a.2) (Pr.prod volume) ∧
        ∀ y : Plane, ∫⁻ ω, timeDensity (p ω) ((timeLaw ν).conv (timeLaw ν)) x y ^ q ∂Pr ≤
          ENNReal.ofReal C

/-- **Lemma 12.9**, (12.30), for every stream of
the class `𝒮` and every starting point, with an absolute constant. No bound of `c` is needed.
Input: `OccupationSwap`. -/
def TwoTimesOccupation.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ (ψ : Plane → ℝ) (P : Kernel Plane Path)
    (p : ℝ → Plane → Plane → ℝ), IsSublinear ψ → IsDiffusion ν ψ P → IsTransitionDensity P p →
    ∀ (x : Plane) (B : Set Plane), MeasurableSet B →
      ∫⁻ s in Icc (1 / 9 : ℝ) 4, P x {X | X s.toNNReal ∈ B} ≤
        ENNReal.ofReal C * ∫⁻ v in B, timeDensity p ((timeLaw ν).conv (timeLaw ν)) x v

end PlanarASD
