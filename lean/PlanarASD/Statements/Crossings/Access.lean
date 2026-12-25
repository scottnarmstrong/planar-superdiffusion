module

public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.Separation

/-! Section 6.1, the scaling of the crossing probabilities, and Section 6.3, access to finitely many
points. The constants are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6). The threshold
is `threshold`, and its properties (step `u.threshold`) are `Thresholds.Stmt`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.crossmono`, §6.1. Deterministic. The crossing event is that for each sign a path in
`{σ (f - f z) > h}` leads through the annulus from one circle to the other; it is open, depends only
on the increments in the annulus, and decreases if the annulus or the height increases. Input:
`CrossingPart`. -/
def CrossingEvents.Stmt : Prop :=
  ∀ (z : Plane) (r R h : ℝ), 0 < r → r ≤ R →
    (∀ f, f ∈ crossingAt z r R h ↔ ∀ σ, ∃ x y, ‖x - z‖ = r ∧ ‖y - z‖ = R ∧
      JoinedIn (annulus z r R ∩ signAbove z σ f h) x y) ∧
    MeasurableSet (crossingAt z r R h) ∧ DependsOnInc z (annulus z r R) (· ∈ crossingAt z r R h) ∧
    ∀ r' R' h' : ℝ, r ≤ r' → r' ≤ R' → R' ≤ R → h' ≤ h →
      crossingAt z r R h ⊆ crossingAt z r' R' h'

/-- Step `u.crossmono`, (6.1), §6.1: the scaling of the crossing probabilities, in units of the
inner radius. Input: `StreamInvariance`. -/
def CrossScaling.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ =>
    ∀ (z : Plane) (r : ℝ) (n : ℕ) (h : ℝ), IsTriadic r → 1 ≤ n →
      P.real {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) (r ^ γ * h)} = crossProb P ψ n h

/-- **Lemma 6.4**: the law of a threshold has a bounded density. "The density is at most `C`" is the
bound of the law by `C` times Lebesgue measure. `C` does not depend on `E`, `E'`, which need not be
closed. The threshold is continuous in the stream, hence measurable. Inputs: `Thresholds`,
`IndependentCoordinates`. -/
def ThresholdDensity.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ r R : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ E E' : Set Plane, E.Nonempty → E'.Nonempty →
        E ⊆ annulus 0 r R → E' ⊆ annulus 0 r R → ∀ (σ : ℤˣ) (A : Set ℝ), MeasurableSet A →
          P {ω | threshold (annulus 0 r R) E E' (fun x => ((σ : ℤ) : ℝ) * ψ ω x) ∈ A} ≤
            ENNReal.ofReal C * volume A

/-- **Lemma 6.5**, with step `u.listevent` of §6.3: access to finitely many points. The event is a
Borel set `G` which depends only on the increments in `K(1/3,1)`. The numbers and the finite sets
are chosen before `γ`; one `κ` serves both circles. The path `Γ` from `x` to `y` need not stay
simple; every point of its component is joined to it by a path. Inputs: `LongExcursions`,
`StreamHolder`, `PathNets`, `RegionSpaces`, `Thresholds`, `ThresholdDensity`. -/
def AccessList.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ η : ℝ, 0 < η →
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ Z Z' : Finset Plane, (∀ x ∈ Z, ‖x‖ = 1) ∧ (∀ x ∈ Z', ‖x‖ = 1 / 3) ∧
      ∀ γ ∈ Icc a b, ∃ G : Set C(Plane, ℝ), MeasurableSet G ∧
        DependsOnInc 0 (annulus 0 (1 / 3) 1) (· ∈ G) ∧
        (∀ f ∈ G, ∀ (σ : ℤˣ) (h : ℝ), |h| ≤ κ → ∀ x y : Plane, ‖x‖ = 1 / 3 → ‖y‖ = 1 →
          JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y →
          (∃ y' ∈ Z, JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y' ∧
            y' ∈ signAbove 0 σ f (2 * κ)) ∧
          ∃ x' ∈ Z', JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x' y ∧
            x' ∈ signAbove 0 σ f (2 * κ)) ∧
        EveryStream φ μ γ fun P ψ => P {ω | ψ ω ∉ G} ≤ ENNReal.ofReal η

end PlanarASD
