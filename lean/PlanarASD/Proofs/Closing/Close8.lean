module

public import PlanarASD.Proofs.Barrier.AssemblyBelow
public import PlanarASD.Proofs.Barrier.Trial.Affine
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Counting.AssemblyDimension
public import PlanarASD.Proofs.Counting.OneSquare.Scales
public import PlanarASD.Proofs.PDE.Spaces.Response

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem BoundedBelow.proof : BoundedBelow.Stmt :=
  BoundedBelow.proof_of AffineResponse.proof StreamExists.proof StreamHolder.proof Moments.proof
    CoarseInvForm.proof InverseMean.proof MeanInvMonotone.proof InverseContinuous.proof

theorem NoLipschitzLevel.proof : NoLipschitzLevel.Stmt :=
  NoLipschitzLevel.proof_of ManyScales.proof

end PlanarASD
