module

public import PlanarASD.Statements.Background.Process.Estimates
import PlanarASD.Proofs.PDE.Resolvent.Sobolev

/-! # Nash's inequality

Proof of `NashInequality.Stmt` (§12.1). The proof is
in `Resolvent/Sobolev`: Ladyzhenskaya's inequality and Hölder's inequality between `L¹` and `L⁴`. -/

public section

namespace PlanarASD

/-- Nash's inequality in the plane, for `H¹₀` of an open set. -/
theorem NashInequality.proof : NashInequality.Stmt := by
  obtain ⟨C, hC, h⟩ := Resolvent.nash_inequality
  exact ⟨C, hC, fun U u p _ hu hi => h U u p hu hi⟩

end PlanarASD
