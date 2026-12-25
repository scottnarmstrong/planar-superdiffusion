module

public import PlanarASD.Defs.Crossing
public import PlanarASD.Defs.Inverse

/-! The exponent `z` (§3.1), the bounded coefficient and the band of `ν`. The order of the
constants (`ForModels`, `ForExponents`, `EveryStream`) is in `PlanarASD.Defs.Field` and
`PlanarASD.Defs.Crossing`. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- The exponent `z = 2 - γ + F₊`, §3.1. -/
def walkExponent (γ α : ℝ) : ℝ := 2 - γ + max (excess γ α) 0

/-- `sup_{0 < ν ≤ 1} c(ν) < ∞`. -/
def BoundedMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)) : Prop :=
  ∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M

/-- `ν` lies in the band `r^γ ≤ ν < (3r)^γ` of (3.8) and (13.1). -/
def band (γ r : ℝ) : Set ℝ := Ico (r ^ γ) ((3 * r) ^ γ)

end PlanarASD
