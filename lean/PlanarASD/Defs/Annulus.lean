module

public import PlanarASD.Defs.Parameters

/-! Crossings of an annulus with any centre and at a height, §6.1, §7.1. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- The event `𝒜_z(r,R;b)` of §6.1: one path crosses `{r ≤ |x - z| ≤ R}` in `{ψ - ψ(z) > b}` and one
in `{ψ - ψ(z) < -b}`. -/
def crossingAt (z : Plane) (r R b : ℝ) : Set C(Plane, ℝ) :=
  {f | CrossesAnnulus {x | b < f (z + x) - f z} r R ∧
    CrossesAnnulus {x | f (z + x) - f z < -b} r R}

/-- `p_n(b)`, §6.1, with `p_0(b) = 1`. The event is open in `C(ℝ²)`
(`isOpen_crossingAt`), hence measurable. -/
noncomputable def crossProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (n : ℕ) (b : ℝ) : ℝ :=
  if n = 0 then 1 else P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ n) b}

end PlanarASD
