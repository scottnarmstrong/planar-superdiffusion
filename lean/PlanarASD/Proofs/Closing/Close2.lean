module

public import PlanarASD.Proofs.Borderline.AssemblySolution
public import PlanarASD.Proofs.Inverse.AssemblyFixed
public import PlanarASD.Proofs.Inverse.AssemblyLaw
public import PlanarASD.Proofs.Inverse.AssemblyScaling
public import PlanarASD.Proofs.Inverse.AssemblyVariational
public import PlanarASD.Proofs.PDE.Regularity.LocalMax
public import PlanarASD.Proofs.PDE.Resolvent.DecayAtCentre
public import PlanarASD.Proofs.PDE.Resolvent.LocalMaximumScaled
public import PlanarASD.Proofs.PDE.Spaces.Equations
public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Spaces.Response
public import PlanarASD.Proofs.PDE.Spaces.Skew

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem RingSolution.proof : RingSolution.Stmt :=
  RingSolution.proof_of DirichletProblem.proof ConstantSkew.proof

theorem ConstantInvariance.proof : ConstantInvariance.Stmt :=
  ConstantInvariance.proof_of ConstantSkew.proof

theorem InverseLocal.proof : InverseLocal.Stmt :=
  InverseLocal.proof_of ConstantSkew.proof

theorem CoarseNormBounds.proof : CoarseNormBounds.Stmt :=
  CoarseNormBounds.proof_of CoarseInvForm.proof

theorem MeanResponse.proof : MeanResponse.Stmt :=
  MeanResponse.proof_of ResponseAttained.proof CoarseNormBounds.proof

theorem Subadditive.proof : Subadditive.Stmt :=
  Subadditive.proof_of H1Restrict.proof H10Extend.proof ResponseAttained.proof CoarseInvForm.proof

theorem CellMeans.proof : CellMeans.Stmt :=
  CellMeans.proof_of H1Restrict.proof H10Extend.proof MeanResponse.proof

theorem InverseContinuous.proof : InverseContinuous.Stmt :=
  InverseContinuous.proof_of ResponseContinuous.proof

theorem InverseScaling.proof : InverseScaling.Stmt :=
  InverseScaling.proof_of ConstantInvariance.proof

theorem InverseRotation.proof : InverseRotation.Stmt :=
  InverseRotation.proof_of CoarseInvForm.proof

theorem Unconstrained.proof : Unconstrained.Stmt :=
  Unconstrained.proof_of DirichletProblem.proof H10MeanGrad.proof ResponseAttained.proof

theorem SignSymmetry.proof : SignSymmetry.Stmt :=
  SignSymmetry.proof_of Unconstrained.proof

theorem ViscosityMonotone.proof : ViscosityMonotone.Stmt :=
  ViscosityMonotone.proof_of Unconstrained.proof

theorem LocalMaximumScaled.proof : LocalMaximumScaled.Stmt :=
  LocalMaximumScaled.proof_of LocalMaximum.proof

theorem BKBounds.proof : BKBounds.Stmt :=
  BKBounds.proof_of CoarseNormBounds.proof SignSymmetry.proof

theorem MeanInvMonotone.proof : MeanInvMonotone.Stmt :=
  MeanInvMonotone.proof_of ViscosityMonotone.proof CoarseInvForm.proof InverseContinuous.proof

theorem ExitDecayAtCentre.proof : ExitDecayAtCentre.Stmt :=
  ExitDecayAtCentre.proof_of LocalMaximumScaled.proof

end PlanarASD
