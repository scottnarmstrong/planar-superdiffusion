module

public import PlanarASD.Proofs.Barrier.AssemblyLocal
public import PlanarASD.Proofs.Barrier.AssemblyLower
public import PlanarASD.Proofs.Barrier.Flood.Height
public import PlanarASD.Proofs.Barrier.Trial.Local
public import PlanarASD.Proofs.Barrier.Trial.Pointwise
public import PlanarASD.Proofs.Barrier.Trial.Response
public import PlanarASD.Proofs.Barrier.Trial.Ring
public import PlanarASD.Proofs.Barrier.Trial.Stream
public import PlanarASD.Proofs.Barrier.Trial.Values
public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Counting.AssemblyCounts
public import PlanarASD.Proofs.Counting.OneSquare.Pin
public import PlanarASD.Proofs.Counting.Several.Many
public import PlanarASD.Proofs.Counting.Several.Star
public import PlanarASD.Proofs.Exits.AssemblyDensity
public import PlanarASD.Proofs.Exits.Tests.Large
public import PlanarASD.Proofs.Exits.Tests.Small
public import PlanarASD.Proofs.PDE.Spaces.Response
public import PlanarASD.Proofs.Section3.Barrier

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem ManySquares.proof : ManySquares.Stmt :=
  ManySquares.proof_of OneSquare.proof CrossingLayers.proof CrossPower.proof

theorem CountStar.proof : CountStar.Stmt :=
  CountStar.proof_of ManySquares.proof DimensionGtOne.proof

theorem CountMoments.proof : CountMoments.Stmt :=
  CountMoments.proof_of CountStar.proof

theorem CountUniform.proof : CountUniform.Stmt :=
  CountUniform.proof_of CountStar.proof LongContour.proof DimensionGtOne.proof

theorem BarrierLocal.proof : BarrierLocal.Stmt :=
  BarrierLocal.proof_of BarrierValues.proof TrialPointwise.proof FloodHeightValues.proof
    TrialLocal.proof TrialStream.proof RingPositive.proof StreamHolder.proof CountMoments.proof
    DimensionGtOne.proof

theorem Barrier.proof : Barrier.Stmt :=
  Barrier.proof_of BarrierValues.proof BarrierPlace.proof BarrierCost.proof BarrierLocal.proof

theorem LowerBound.proof : LowerBound.Stmt :=
  LowerBound.proof_of Barrier.proof RingPositive.proof BarrierResponse.proof CoarseInvForm.proof
    InverseMean.proof MeanInvMonotone.proof

theorem TestsLarge.proof : TestsLarge.Stmt :=
  TestsLarge.proof_of Barrier.proof DimensionGtOne.proof

theorem SquareTests.proof : SquareTests.Stmt :=
  SquareTests.proof_of TestsSmall.proof TestsLarge.proof

end PlanarASD
