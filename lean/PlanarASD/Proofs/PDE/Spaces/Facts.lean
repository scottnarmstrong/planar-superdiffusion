module

public import PlanarASD.Statements.Background.PDE.Spaces
import PlanarASD.Proofs.PDE.Spaces.Poincare
import PlanarASD.Proofs.PDE.Spaces.PositivePart

/-! The first statements of `PlanarASD/Statements/Background/PDE/Spaces.lean`, on `H¹` and `H¹₀`,
from the other files of this folder. -/

public section

namespace PlanarASD

/-- The weak gradient is unique. -/
theorem WeakGradUnique.proof : WeakGradUnique.Stmt :=
  fun _ hU _ _ _ hp hq => hp.grad_unique hU hq

/-- Restriction to a smaller open set. -/
theorem H1Restrict.proof : H1Restrict.Stmt :=
  fun _ _ hV hVU _ _ h => h.mono hV hVU

/-- Extension by zero. -/
theorem H10Extend.proof : H10Extend.Stmt :=
  fun _ _ hU hV hUV _ _ h => h.extend hU hV hUV

/-- Multiplication by a test function maps `H¹(U)` into `H¹₀(U)`. -/
theorem H1Cutoff.proof : H1Cutoff.Stmt :=
  fun _ hU _ _ _ h hχ => h.mul_cutoff hU hχ

/-- The positive part. -/
theorem PositivePart.proof : PositivePart.Stmt :=
  fun _ hU _ _ => ⟨fun h => h.posPart hU, fun h => h.posPart hU⟩

/-- The Poincaré inequalities on a square. -/
theorem Poincare.proof : Poincare.Stmt := exists_poincare

end PlanarASD
