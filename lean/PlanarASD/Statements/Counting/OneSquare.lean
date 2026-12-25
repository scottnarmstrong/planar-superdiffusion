module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Annulus

/-! One square, §7.1, proof of Lemma 7.3. The event `I*_Q(h)` is
`HasArms f r ρ k (h - 3 r^γ) (h + 3 r^γ)`
for the mesh square `Q` of side `r` with the index `k`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- **Lemma 7.2**: a long connected set on which `|f - h| ≤ t` and which meets the square gives arms
at every height close to `h`. Deterministic; `t` is the number `r^γ`. The set `E` may be
unbounded. -/
def LongContour.Stmt : Prop :=
  ∀ (f : C(Plane, ℝ)) (r ρ t h : ℝ) (k : Fin 2 → ℤ) (E : Set Plane), 0 < r → r ≤ ρ / 9 → 0 < t →
    IsConnected E → ENNReal.ofReal (4 * ρ) ≤ Metric.ediam E → (∀ x ∈ E, |f x - h| ≤ t) →
    (meshSquare r k ∩ E).Nonempty → ∀ h', |h' - h| ≤ t → HasArms f r ρ k (h' - 3 * t) (h' + 3 * t)

/-- Step `u.pin`, (7.2), §7.1: arms at the height `h` bound `|f(z_Q) - h|` by the roughness and give
crossings of the annuli around the square. Deterministic. Input: `CrossingPart`. -/
def ArmsPin.Stmt : Prop :=
  ∀ (f : C(Plane, ℝ)) (γ r ρ h : ℝ) (k : Fin 2 → ℤ), 0 < r →
    HasArms f r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ) →
    |f (meshCentre r k) - h| ≤ 3 * roughness γ f r k * r ^ γ ∧
    ∀ s t : ℝ, 2 * r ≤ s → s ≤ t → t ≤ ρ →
      f ∈ crossingAt (meshCentre r k) s t (-(6 * roughness γ f r k * r ^ γ))

/-- Step `u.crosspower`, (7.1), §7.1, and the lower bound that the proof of Proposition 3.2 uses.
The radii are `s = r` and `t = 3^n r`. Inputs: `QuasiHeights`, `CrossScaling`, and the property
of `α` (`CrossPower.proof_of`). -/
def CrossPower.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 < C ∧ EveryStream φ μ γ fun P ψ =>
    ∀ (z : Plane) (r : ℝ) (n : ℕ), IsTriadic r → 1 ≤ n →
      (∀ h ∈ Icc 0 h₀, P.real {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) (-(r ^ γ * h))} ≤
        C * (3 : ℝ) ^ (-(α * n))) ∧
      C⁻¹ * (3 : ℝ) ^ (-(α * n)) ≤ P.real {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) 0}

/-- Step `u.omegatail`, (7.3), §7.1: the Gaussian tail of the roughness. Input: `StreamHolder`. -/
def RoughnessTail.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ EveryStream φ μ γ fun P ψ =>
    ∀ (r : ℝ) (k : Fin 2 → ℤ) (b : ℝ), 0 < r → 1 ≤ b →
      P {ω | b ≤ roughness γ (ψ ω) r k} ≤ ENNReal.ofReal (C * Real.exp (-(c * b ^ 2)))

/-- **Lemma 7.3**. This is `CountOne.Stmt` for the larger events `I*_Q(h)`. Inputs: `ArmsPin`,
`CrossPower`, `RoughnessTail`, `CrossingLayers` with `(p,q) = (1,0)`, `ConcentricComparison` with
`M` the disk and an empty inner region. -/
def OneSquare.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 → ∀ k : Fin 2 → ℤ,
      ∫⁻ ω, ∫⁻ h : ℝ, {h : ℝ | HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)}.indicator
        (fun _ => ENNReal.ofReal (roughness γ (ψ ω) r k ^ m)) h ∂volume ∂P ≤
      ENNReal.ofReal (C * r ^ (γ + α))

end PlanarASD
