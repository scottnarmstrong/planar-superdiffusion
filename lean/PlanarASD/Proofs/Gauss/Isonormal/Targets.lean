module

public import PlanarASD.Statements.Background.Gauss.Noise
import PlanarASD.Proofs.Gauss.Isonormal.CameronMartin
import PlanarASD.Proofs.Gauss.Isonormal.Combine

/-! # Isonormal families: existence, combination and shift

Proofs of `IsonormalExists.Stmt`, `NoiseCombine.Stmt`, `CameronMartin.Stmt` and
`RelativeShift.Stmt` (§1.1, §4.1, Lemma 4.5 and its proof). -/

public section

namespace PlanarASD

/-- On every separable real Hilbert space there is an isonormal family. -/
theorem IsonormalExists.proof : IsonormalExists.Stmt :=
  fun H _ _ _ _ => exists_isonormal H

/-- Two independent isonormal families give one isonormal family. -/
theorem NoiseCombine.proof : NoiseCombine.Stmt := by
  intro H H' Ω _ _ _ _ _ P _ W W' hW hW' hind A B hAB
  exact hW.combine hW' hind A B hAB

/-- The Cameron–Martin formula (4.3). -/
theorem CameronMartin.proof : CameronMartin.Stmt := by
  intro H Ω _ _ _ P W hW h B hB
  exact hW.cameronMartin h hB

/-- Lemma 4.5 for events of noise paths. -/
theorem RelativeShift.proof : RelativeShift.Stmt := by
  intro H Ω _ _ _ P W hW h B E T hB hE hBE hBT
  exact hW.relative h hB hE hBE hBT

end PlanarASD
