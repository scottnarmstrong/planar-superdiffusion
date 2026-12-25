module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.SobolevNorm

/-! The lower bound for the count, §7.5, proof of Proposition 3.2: a square that is reached from two
given points. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

/-- "Curves to the two points", proof of Proposition 3.2, part of step `u.TQ`. Deterministic; `f`
takes the place of `ψ - ψ(z)`. The bound `M` of the norm does not depend on the centre `z`. The
function `G` vanishes at the origin, because `|z| ≤ 1/9`. The points `(±1,0)` are `σ e₁`, and
`[-1,1]²` is `closedSquare 0 2`. -/
def CurvesToPoints.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ κ ∈ Ioo (0 : ℝ) 1, ∀ ζ : ℤˣ → Plane, (∀ σ, ‖ζ σ‖ = 1) → ζ 1 ≠ ζ (-1) →
    ∃ M : ℝ≥0, ∀ z : Plane, ‖z‖ ≤ 1 / 9 → ∃ G : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) G ∧
      HasCompactSupport G ∧ homSobolevSq (1 + γ) G ≤ M ∧ (∀ x, ‖x - z‖ ≤ 1 / 3 → G x = 0) ∧
      ∀ f : C(Plane, ℝ), (∀ x ∈ annulus z (1 / 9) (4 / 3), |f x| ≤ κ⁻¹ ∧
          ∀ y ∈ annulus z (1 / 9) (4 / 3), |f x - f y| ≤ κ⁻¹ * ‖x - y‖ ^ (γ / 2)) →
        (∀ σ : ℤˣ, κ / 3 < ((σ : ℤ) : ℝ) * f (z + (1 / 3 : ℝ) • ζ σ)) →
        ∀ σ : ℤˣ, JoinedIn (closedSquare 0 2 ∩ {x | κ / 6 ≤ ((σ : ℤ) : ℝ) * (f x + G x)})
          (z + (1 / 3 : ℝ) • ζ σ) (EuclideanSpace.single 0 ((σ : ℤ) : ℝ))

/-- Step `u.TQ`, (7.14), proof of Proposition 3.2. The event `𝒯_Q` is `IsAccessible` at the height
`ψ(z_Q)` with the margin `2 c₂ r^γ`; it is open. Inputs: `AccessOuter` with `η = 1/2`,
`CurvesToPoints`, `StreamShift` with the event `𝒜_{z_Q}(r/3, 1/3; 0)` as `E`, `StreamInvariance`,
`CrossPower`, `CrossingEvents`. -/
def ReachedSquare.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∃ c c₂ : ℝ, 0 < c ∧ 0 < c₂ ∧ EveryStream φ μ γ fun P ψ =>
    ∀ r : ℝ, IsTriadic r → r ≤ 1 / 27 → ∀ k : Fin 2 → ℤ, ‖meshCentre r k‖ ≤ 1 / 9 →
      ENNReal.ofReal (c * r ^ α) ≤ P {ω | IsAccessible (ψ ω) (closedSquare 0 2)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1)) (2 * c₂ * r ^ γ)
        (ψ ω (meshCentre r k)) (meshSquare r k)}

end PlanarASD
