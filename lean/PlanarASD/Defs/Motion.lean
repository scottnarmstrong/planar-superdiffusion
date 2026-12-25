module

public import PlanarASD.Defs.Particle
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The four quantities (1.15) and the notion `t^{e+o(1)}` of Theorems C and D. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- `m(t) = t^{e + o(1)}` as `t → ∞`, with values in `[0,∞]`: `m(t)` is finite and positive for
large `t`. -/
def IsPowerAt (e : ℝ) (m : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
    ENNReal.ofReal ((t : ℝ) ^ (e - ε)) ≤ m t ∧ m t ≤ ENNReal.ofReal ((t : ℝ) ^ (e + ε))

/-- `𝐄[|X_t|^p]^{1/p}`. -/
noncomputable def displacement (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun ω : Path => ω t) (ENNReal.ofReal p) (P 0)

/-- `inf_y 𝐄[|X_t - y|^p]^{1/p}`. -/
noncomputable def spread (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ y : Plane, eLpNorm (fun ω : Path => ω t - y) (ENNReal.ofReal p) (P 0)

/-- `𝐄[|X_t - X'_t|^p]^{1/p}` for two particles which are independent given the stream. -/
noncomputable def separation (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun q : Path × Path => q.1 t - q.2 t) (ENNReal.ofReal p) ((P 0).prod (P 0))

/-- `𝐄[sup_{s ≤ t} |X_s|^p]^{1/p}`. The supremum is that of a continuous function on `[0,t]`. -/
noncomputable def maximal (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun ω : Path => ⨆ s : Iic t, ‖ω s‖) (ENNReal.ofReal p) (P 0)

/-- The conclusion of Theorem C for one stream, (1.14) and (1.15). -/
def QuenchedMotion (z : ℝ) (P : Kernel Plane Path) : Prop :=
  (∀ x, ∀ᵐ ω ∂(P x), Tendsto (fun t : ℝ≥0 => Real.log ‖ω t - x‖ / Real.log t) atTop (𝓝 (1 / z))) ∧
  ∀ p : ℝ, 0 < p → IsPowerAt (1 / z) (displacement P p) ∧ IsPowerAt (1 / z) (spread P p) ∧
    IsPowerAt (1 / z) (separation P p) ∧ IsPowerAt (1 / z) (maximal P p)

end PlanarASD
