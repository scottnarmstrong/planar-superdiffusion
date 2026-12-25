module

public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close11
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Contours.AssemblyScalar
public import PlanarASD.Proofs.Contours.Lines.Narrow
public import PlanarASD.Proofs.Contours.Selection.InnerSlope
public import PlanarASD.Proofs.Contours.Selection.Selection
public import PlanarASD.Proofs.PDE.Regularity.Modulus

/-! The theorem `Scalar.proof` applies the conditional theorem `Scalar.proof_of` to proofs of its
hypotheses. -/

public section

namespace PlanarASD

theorem Scalar.proof : Scalar.Stmt :=
  Scalar.proof_of Selection.proof Narrow.proof InnerSlope.proof InteriorModulus.proof
    StreamHolder.proof CountUniform.proof QuasiPower.proof

end PlanarASD
