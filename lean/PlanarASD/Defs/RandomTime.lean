module

public import PlanarASD.Defs.LocalConstants
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Exponential

/-! The random times of §12.3 and the density of the particle at such a time. Only the laws of
the times matter, since they are independent of the stream and the particle. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The law on `[0,∞)` of an exponential variable with the rate `r`. -/
noncomputable def expTime (r : ℝ) : Measure ℝ≥0 := (expMeasure r).map Real.toNNReal

/-- The law of `4^{-k} e_k + ⋯ + 4^{-(k+m-1)} e_{k+m-1}`, with `m` terms (proof of Lemma 12.8). -/
noncomputable def timeFrom : ℕ → ℕ → Measure ℝ≥0
  | _, 0 => Measure.dirac 0
  | k, m + 1 => (expTime (4 ^ k)).conv (timeFrom (k + 1) m)

/-- The law of `ϑ = ∑_{k ≤ n} 4^{-k} e_k`, §12.3, where `n ≥ 0` is the smallest integer with
`4^{-n} ≤ ν`. -/
noncomputable def timeLaw (ν : ℝ) : Measure ℝ≥0 := timeFrom 0 (sInf {n : ℕ | (4 : ℝ)⁻¹ ^ n ≤ ν} + 1)

/-- The density at `y` of the particle that starts from `x`, at an independent time with the law
`θ`: the mean of `p_t(x,y)`, §12.3. It may be infinite. For `θ = timeLaw ν` it is `g^ψ(x,y)`, for
`θ = timeLaw ν ∗ timeLaw ν` it is `h^ψ(x,y)`. It is read for `θ {0} = 0`. -/
noncomputable def timeDensity (p : ℝ → Plane → Plane → ℝ) (θ : Measure ℝ≥0) (x y : Plane) : ℝ≥0∞ :=
  ∫⁻ t : ℝ≥0, ENNReal.ofReal (p t x y) ∂θ

/-- `Q ω` is almost surely the diffusion of the stream `ψ ω`, with the transition density `p ω`. -/
def IsParticleFamily {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) (ν : ℝ)
    (ψ : Ω → C(Plane, ℝ)) (Q : Ω → Kernel Plane Path) (p : Ω → ℝ → Plane → Plane → ℝ) : Prop :=
  ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω) ∧ IsTransitionDensity (Q ω) (p ω)

/-- The exponent `θ = 2 - γ - 2ζ` of the proof of Lemma 12.8; it is at least `3/4`. -/
noncomputable def cellPower (γ : ℝ) : ℝ := 2 - γ - 2 * localGap γ

/-- `Φ(ψ)`, proof of Lemma 12.8: the mean of `A_P^{4/θ}` over all squares `P` of side one that
contain the
origin, with `H = 1` and `σ = γ`. The centre of `P` runs over the unit square around the origin. -/
noncomputable def originWeight (γ ν : ℝ) (f : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in closedSquare 0 1, localBound ν 1 γ (localGap γ) z f ^ (4 / cellPower γ)

/-- The times of the proof of Proposition 3.7: `t_0 = 1`, `t_{k+1} = t_k + t_k^{1-η}`. -/
noncomputable def spreadTimes (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => spreadTimes η k + spreadTimes η k ^ (1 - η)

end PlanarASD
