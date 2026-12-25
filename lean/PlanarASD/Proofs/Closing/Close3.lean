module

public import PlanarASD.Proofs.Closing.Close1
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Crossings.Events
public import PlanarASD.Proofs.Density.AssemblyDiffusion
public import PlanarASD.Proofs.Density.AssemblyFixedExit
public import PlanarASD.Proofs.Field.AssemblyEvents
public import PlanarASD.Proofs.Field.AssemblyFields
public import PlanarASD.Proofs.Field.AssemblyProducts
public import PlanarASD.Proofs.Field.AssemblySquares
public import PlanarASD.Proofs.Field.AssemblyStream
public import PlanarASD.Proofs.Gauss.Decay.Coordinates
public import PlanarASD.Proofs.Gauss.Decay.Decay
public import PlanarASD.Proofs.Gauss.Invariance.Main
public import PlanarASD.Proofs.Gauss.Isonormal.Targets
public import PlanarASD.Proofs.Gauss.Kernels.FieldLaw
public import PlanarASD.Proofs.Gauss.Kernels.Growth
public import PlanarASD.Proofs.Gauss.Kernels.HolderTail
public import PlanarASD.Proofs.Gauss.Kernels.Increment
public import PlanarASD.Proofs.Gauss.Kernels.LongShells
public import PlanarASD.Proofs.Gauss.Kernels.PartField
public import PlanarASD.Proofs.Gauss.Product.Inequality
public import PlanarASD.Proofs.Gauss.Shift.Smooth
public import PlanarASD.Proofs.Gauss.Support.Main
public import PlanarASD.Proofs.Inverse.AssemblyLaw
public import PlanarASD.Proofs.Inverse.AssemblyRecursion
public import PlanarASD.Proofs.Inverse.AssemblySobolev
public import PlanarASD.Proofs.Inverse.AssemblySources
public import PlanarASD.Proofs.PDE.Means.CellsToLines
public import PlanarASD.Proofs.PDE.Means.LinesToSquare
public import PlanarASD.Proofs.PDE.Means.Poincare
public import PlanarASD.Proofs.PDE.Spaces.Dual
public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Spaces.Response
public import PlanarASD.Proofs.PDE.Spaces.Skew
public import PlanarASD.Proofs.Process.ExitTransform
public import PlanarASD.Proofs.Topology.Visits

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem CrossingEvents.proof : CrossingEvents.Stmt :=
  CrossingEvents.proof_of CrossingPart.proof

theorem StreamSublinear.proof : StreamSublinear.Stmt :=
  StreamSublinear.proof_of StreamGrowth.proof

theorem FixedExit.proof : FixedExit.Stmt :=
  FixedExit.proof_of ExitDecayAtCentre.proof ExitLaplace.proof ExitChebyshev.proof

theorem StreamExists.proof : StreamExists.Stmt :=
  StreamExists.proof_of IsonormalExists.proof PartFieldExists.proof FieldLaw.proof

theorem ShellsLaw.proof : ShellsLaw.Stmt :=
  ShellsLaw.proof_of FieldLaw.proof

theorem IndependentCoordinatesTilde.proof : IndependentCoordinatesTilde.Stmt :=
  IndependentCoordinatesTilde.proof_of KernelIncrement.proof FieldLaw.proof

theorem IndependentCoordinates.proof : IndependentCoordinates.Stmt :=
  IndependentCoordinates.proof_of KernelIncrement.proof FieldLaw.proof

theorem DecayOfCorrelations.proof : DecayOfCorrelations.Stmt :=
  DecayOfCorrelations.proof_of KernelIncrement.proof LongShells.proof

theorem StreamInvariance.proof : StreamInvariance.Stmt :=
  StreamInvariance.proof_of FieldLaw.proof

theorem SmoothShift.proof : SmoothShift.Stmt :=
  SmoothShift.proof_of KernelIncrement.proof

theorem StreamSupport.proof : StreamSupport.Stmt :=
  StreamSupport.proof_of KernelIncrement.proof FieldLaw.proof

theorem InverseLaw.proof : InverseLaw.Stmt :=
  InverseLaw.proof_of StreamInvariance.proof InverseScaling.proof InverseContinuous.proof

theorem InverseMean.proof : InverseMean.Stmt :=
  InverseMean.proof_of StreamInvariance.proof InverseLaw.proof InverseRotation.proof
    InverseContinuous.proof CoarseInvForm.proof

theorem SquaresToSobolev.proof : SquaresToSobolev.Stmt :=
  SquaresToSobolev.proof_of CellMeans.proof MultiscalePoincare.proof CellsToLines.proof
    LinesToSquare.proof H1Restrict.proof H10Extend.proof

theorem DualSize.proof : DualSize.Stmt :=
  DualSize.proof_of DualPotential.proof H10MeanGrad.proof ResponseAttained.proof
    CoarseNormBounds.proof SignSymmetry.proof CellMeans.proof MultiscalePoincare.proof

theorem SourceGrad.proof : SourceGrad.Stmt :=
  SourceGrad.proof_of DualSize.proof

theorem SourceOsc.proof : SourceOsc.Stmt :=
  SourceOsc.proof_of SourceGrad.proof MultiscalePoincare.proof BKBounds.proof H1Restrict.proof
    H10Extend.proof

theorem CrossScaling.proof : CrossScaling.Stmt :=
  CrossScaling.proof_of StreamInvariance.proof

theorem CrossLayered.proof : CrossLayered.Stmt :=
  CrossLayered.proof_of CrossingEvents.proof CrossScaling.proof

theorem StreamShift.proof : StreamShift.Stmt :=
  StreamShift.proof_of SmoothShift.proof FieldRelativeShift.proof

theorem ProductAnnuli.proof : ProductAnnuli.Stmt :=
  ProductAnnuli.proof_of ProductInequality.proof DecayOfCorrelations.proof IncrementEvents.proof

theorem ProductSquares.proof : ProductSquares.Stmt :=
  ProductSquares.proof_of ProductInequality.proof DecayOfCorrelations.proof IncrementEvents.proof

theorem StreamHolder.proof : StreamHolder.Stmt :=
  StreamHolder.proof_of FieldHolderTail.proof StreamInvariance.proof

theorem StreamOscMoments.proof : StreamOscMoments.Stmt :=
  StreamOscMoments.proof_of StreamHolder.proof

theorem ManyLargeTerms.proof : ManyLargeTerms.Stmt :=
  ManyLargeTerms.proof_of ProductSquares.proof StreamInvariance.proof CoarseInvForm.proof
    InverseContinuous.proof InverseLaw.proof MeanInvMonotone.proof InverseScaling.proof
    InverseLocal.proof

theorem MomentRecursion.proof : MomentRecursion.Stmt :=
  MomentRecursion.proof_of ManyLargeTerms.proof Subadditive.proof InverseContinuous.proof
    InverseLaw.proof MeanInvMonotone.proof

theorem Moments.proof : Moments.Stmt :=
  Moments.proof_of MomentRecursion.proof StreamExists.proof CoarseInvForm.proof
    InverseContinuous.proof InverseLaw.proof MeanInvMonotone.proof

theorem OneConstant.proof : OneConstant.Stmt :=
  OneConstant.proof_of Moments.proof InverseContinuous.proof MeanInvMonotone.proof

end PlanarASD
