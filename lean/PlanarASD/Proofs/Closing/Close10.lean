module

public import PlanarASD.Proofs.Barrier.AssemblyCost
public import PlanarASD.Proofs.Barrier.Flood.Height
public import PlanarASD.Proofs.Barrier.Trial.Pointwise
public import PlanarASD.Proofs.Borderline.AssemblyLoss
public import PlanarASD.Proofs.Borderline.Cells.GoodEvent
public import PlanarASD.Proofs.Borderline.Cells.Law
public import PlanarASD.Proofs.Borderline.Cells.Measurable
public import PlanarASD.Proofs.Closing.Close1
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Closing.Close5
public import PlanarASD.Proofs.Closing.Close8
public import PlanarASD.Proofs.Closing.Close9
public import PlanarASD.Proofs.Contours.Selection.Carried
public import PlanarASD.Proofs.Counting.AssemblyCounts
public import PlanarASD.Proofs.Counting.AssemblyDimension
public import PlanarASD.Proofs.Counting.OneSquare.Contour
public import PlanarASD.Proofs.Counting.OneSquare.Pin
public import PlanarASD.Proofs.Counting.OneSquare.Square
public import PlanarASD.Proofs.Counting.OneSquare.Tail
public import PlanarASD.Proofs.Counting.Several.Crossed
public import PlanarASD.Proofs.Crossings.AssemblyHeights
public import PlanarASD.Proofs.Crossings.AssemblyMult
public import PlanarASD.Proofs.Crossings.AssemblyPower
public import PlanarASD.Proofs.Crossings.Compare.AccessOuter
public import PlanarASD.Proofs.Crossings.Compare.Concentric
public import PlanarASD.Proofs.Crossings.Compare.Lower
public import PlanarASD.Proofs.Crossings.Power.Continuity
public import PlanarASD.Proofs.Crossings.Power.Decay
public import PlanarASD.Proofs.Crossings.Power.HeightLoss
public import PlanarASD.Proofs.Crossings.Power.Remaining
public import PlanarASD.Proofs.Crossings.Ratio.FirstLower
public import PlanarASD.Proofs.Density.AssemblySmallBalls
public import PlanarASD.Proofs.Density.RandomTime.RandomTimes
public import PlanarASD.Proofs.Density.RandomTime.TwoTimes
public import PlanarASD.Proofs.Exits.Spread.Rebase
public import PlanarASD.Proofs.Insertion.Stability.Rational
public import PlanarASD.Proofs.Main.TheoremA
public import PlanarASD.Proofs.Process.Unique
public import PlanarASD.Proofs.Topology.LipschitzPaths

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem DepthLoss.proof : DepthLoss.Stmt :=
  DepthLoss.proof_of EnergyRetained.proof LawChange.proof GoodCellEvent.proof
    RingMassMeasurable.proof RingSolution.proof

theorem QuasiLower.proof : QuasiLower.Stmt :=
  QuasiLower.proof_of CrossRatio.proof

theorem SmallBallsOccupation.proof : SmallBallsOccupation.Stmt :=
  SmallBallsOccupation.proof_of StreamKernelExists.proof DiffusionUnique.proof
    DiffusionDensity.proof StreamSublinear.proof StreamRebase.proof DiffusionScaling.proof
    TwoTimesMoments.proof TwoTimesOccupation.proof

theorem RationalRectangle.proof : RationalRectangle.Stmt :=
  RationalRectangle.proof_of CarriedConstant.proof

theorem QuasiMult.proof : QuasiMult.Stmt :=
  QuasiMult.proof_of CrossingEvents.proof CrossScaling.proof CrossRatio.proof CrossLayered.proof
    ConcentricComparison.proof QuasiLower.proof

theorem QuasiPower.proof : QuasiPower.Stmt :=
  QuasiPower.proof_of StreamExists.proof QuasiMult.proof FirstLower.proof CrossDecay.proof

theorem QuasiCont.proof : QuasiCont.Stmt :=
  QuasiCont.proof_of StreamExists.proof QuasiPower.proof CrossContinuous.proof

theorem RemainingAnnuli.proof : RemainingAnnuli.Stmt :=
  RemainingAnnuli.proof_of CrossRatio.proof QuasiMult.proof ConcentricComparison.proof

theorem QuasiHeights.proof : QuasiHeights.Stmt :=
  QuasiHeights.proof_of CrossingEvents.proof CrossScaling.proof CrossRatio.proof HeightLoss.proof
    RemainingAnnuli.proof

theorem CrossingLayers.proof : CrossingLayers.Stmt :=
  CrossingLayers.proof_of CrossingEvents.proof CrossRatio.proof QuasiHeights.proof
    CrossLayered.proof

theorem CrossPower.proof : CrossPower.Stmt :=
  CrossPower.proof_of CrossScaling.proof QuasiHeights.proof

theorem AccessOuter.proof : AccessOuter.Stmt :=
  AccessOuter.proof_of CrossRatio.proof QuasiHeights.proof

theorem OneSquare.proof : OneSquare.Stmt :=
  OneSquare.proof_of CrossPower.proof CrossingLayers.proof ConcentricComparison.proof

theorem GroupsCrossed.proof : GroupsCrossed.Stmt :=
  GroupsCrossed.proof_of CrossingLayers.proof CrossPower.proof RoughnessTail.proof

theorem CountOne.proof : CountOne.Stmt :=
  CountOne.proof_of OneSquare.proof

theorem DimensionGtOne.proof : DimensionGtOne.Stmt :=
  DimensionGtOne.proof_of StreamExists.proof StreamSupport.proof OneSquare.proof
    NoLipschitzLevel.proof HeightContours.proof LongContour.proof LipschitzPaths.proof

theorem TheoremA.proof : TheoremA.Stmt :=
  TheoremA.proof_of StreamExists.proof QuasiPower.proof QuasiCont.proof DimensionGtOne.proof

theorem BarrierCost.proof : BarrierCost.Stmt :=
  BarrierCost.proof_of TrialPointwise.proof FloodHeightOsc.proof FloodHeightValues.proof
    FloodArms.proof CountOne.proof

end PlanarASD
