module

public import PlanarASD.Defs.CellsRing
public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Shells
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Sections 11.4 and 11.5: the change of the law, good cells, and the loss at one depth
(§11.4, proof of Proposition 11.1). The function `χ`, the squares `b` and the constant `C₁` of
Lemma 11.4 come first; `K`, `M` and the other constants come before the stream, `ν`, the cell and
the depth. The assumption `sup c < ∞` is used as `c ≤ M₀` on `(0,1]`, with `M₀` before `K` and
`M`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-- (11.16) and **Lemma 11.5**, §11.4. `ρ` is the law of `ψ'`, and the pair `(ψ', Y)` has the law
`ρ ⊗ N(0,1)`. First clause: `ψ` has the law of `ψ' + θ Y (H_Q - H_Q(0))`. Second clause: (11.17).
Third and fourth clauses: (11.18) for the upper and the lower sign. `θ` and `C`
depend on `K` and not on the cell; `j`, `k` may be any mesh square. Inputs:
`IndependentCoordinates` with `n = N = 1`, `SobolevTools`. -/
def LawChange.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∀ K : ℝ, 1 ≤ K → ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ (j : ℕ) (k : Fin 2 → ℤ),
    let H := ringBump γ χ K j k
    ∃ ρ : Measure C(Plane, ℝ), IsProbabilityMeasure ρ ∧ EveryStream φ μ γ fun P ψ =>
      P.map ψ = (ρ.prod (gaussianReal 0 1)).map
        (fun q => q.1 + (θ * q.2) • (H - .const _ (H 0))) ∧
      ∀ Φ : C(Plane, ℝ) → ℝ≥0∞, Measurable Φ → (∀ f a, Φ (f + .const _ a) = Φ f) →
        (∀ t : ℝ, |t| ≤ 2 → ∫⁻ ω, Φ (ψ ω + t • H) ∂P ≤
          ENNReal.ofReal C * (∫⁻ ω, Φ (ψ ω) ^ 2 ∂P) ^ (1 / 2 : ℝ)) ∧
        ∀ t ∈ Icc (0 : ℝ) 2,
          ∫⁻ q in {q | q.2 ≤ 0}, Φ (q.1 + (θ * q.2 + t) • H) ∂(ρ.prod (gaussianReal 0 1)) ≤
            ENNReal.ofReal C * ∫⁻ ω, Φ (ψ ω) ∂P ∧
          ∫⁻ q in {q | 0 ≤ q.2}, Φ (q.1 + (θ * q.2 - t) • H) ∂(ρ.prod (gaussianReal 0 1)) ≤
            ENNReal.ofReal C * ∫⁻ ω, Φ (ψ ω) ∂P

/-- `x.good`, §11.4: "good" is a Borel event which depends only on the increments of the
stream in the ring `{l ≤ |x - z_Q| ≤ 5l}`. Inputs: `InverseContinuous`, `InverseLocal`; the
oscillation on a compact set is continuous in the stream. -/
def GoodCellEvent.Stmt : Prop :=
  ∀ (γ : ℝ) (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∀ C₁ K M ν : ℝ, 0 < ν → ∀ (j : ℕ) (k : Fin 2 → ℤ),
      MeasurableSet {f | IsGoodCell γ χ b C₁ K M ν j k f} ∧
      DependsOnInc (ringCentre j k) (goodRing j k) fun f => IsGoodCell γ χ b C₁ K M ν j k f

/-- Step `u.one.cell`, proof of Lemma 11.6: every cell is good with probability at least `1 - η`.
`K` is chosen before `M` in the proof, and `δ` depends on `M`: the number of amplitudes, at most
`5/δ ≤ C_K M²`, is part of the choice of `M`. The bound holds for every mesh square. Inputs:
`StreamHolder`, `OneConstant`, `InverseScaling`, `StreamInvariance`, `MeanInvMonotone`,
`LawChange`. -/
def OneCell.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∀ C₁ M₀ η : ℝ, 0 < C₁ → 0 < η → ∃ K M : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ EveryStream φ μ γ fun P ψ =>
      (∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M₀) →
      ∀ ν : ℝ, 0 < ν → ∀ (j : ℕ) (k : Fin 2 → ℤ),
        P {ω | ¬ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} ≤ ENNReal.ofReal η

/-- **Lemma 11.6**, with step `u.around.point`. The bound is for the set of the realizations where
the property fails. The number of depths is that of the `j` in `{5, …, n-1}` for which `x` lies in a
good cell. Inputs: `OneCell`, `GoodCellEvent`, `ProductAnnuli` with `a = 3`. -/
def GoodCells.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∀ C₁ M₀ : ℝ, 0 < C₁ → ∃ K M C : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ 0 < C ∧ EveryStream φ μ γ fun P ψ =>
      (∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M₀) →
      ∀ ν : ℝ, 0 < ν → ∀ n : ℕ, 6 ≤ n →
        P {ω | ¬ ∀ x ∈ ringCore, ((n : ℝ) - 5) / 2 ≤ {j : ℕ | 5 ≤ j ∧ j < n ∧
          ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard} ≤
            ENNReal.ofReal (C * (2 : ℝ)⁻¹ ^ n)

/-- Step `u.depth`, (11.21), proof of Proposition 11.1. No bound of `c(ν)` is assumed. `C₁` is that
of `EnergyRetained`. `C₀` is absolute: it comes before the model and the ring shape. The sum is over
all mesh squares of side `3^{-j-3}`; those that do not meet `W` contribute zero. Inputs:
`EnergyRetained`, `LawChange`, `GoodCellEvent`, `RingMassMeasurable`, `RingSolution`. -/
def DepthLoss.Stmt : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ForModels fun φ μ γ => ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K M : ℝ, 1 ≤ K → 1 ≤ M → ∀ τ ∈ Ioc (0 : ℝ) 1,
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ => ∀ ν : ℝ, 0 < ν → ∀ j : ℕ, 5 ≤ j →
      ∑' k, ∫⁻ ω in {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)},
          ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j) ∂P ≤
        ENNReal.ofReal (C₀ * τ) + ENNReal.ofReal C *
          ∫⁻ ω, ringMass ν (ψ ω) (unseparated (ψ ω) j \ unseparated (ψ ω) (j + 1)) ∂P

end PlanarASD
