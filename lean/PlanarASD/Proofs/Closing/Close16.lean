module

public import PlanarASD.Proofs.Closing.Close1
public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close14
public import PlanarASD.Proofs.Closing.Close15
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Closing.Close5
public import PlanarASD.Proofs.Density.AssemblyExit
public import PlanarASD.Proofs.Density.AssemblySharp
public import PlanarASD.Proofs.Density.AssemblySmallBalls
public import PlanarASD.Proofs.Density.MeanStart.MeanStart
public import PlanarASD.Proofs.Density.RandomTime.Fast
public import PlanarASD.Proofs.Density.RandomTime.Moments
public import PlanarASD.Proofs.Density.RandomTime.SmallBalls
public import PlanarASD.Proofs.Density.Squares.Bound
public import PlanarASD.Proofs.Density.Squares.Decay
public import PlanarASD.Proofs.Density.Squares.Equation
public import PlanarASD.Proofs.Density.Squares.Moments
public import PlanarASD.Proofs.Density.Squares.Splitting
public import PlanarASD.Proofs.Exits.AssemblyDensity
public import PlanarASD.Proofs.Exits.AssemblyMotionExit
public import PlanarASD.Proofs.Exits.AssemblyOccupation
public import PlanarASD.Proofs.Exits.AssemblySpread
public import PlanarASD.Proofs.Exits.Crude.Enclosure
public import PlanarASD.Proofs.Exits.Spread.Crude
public import PlanarASD.Proofs.Exits.Spread.Far
public import PlanarASD.Proofs.Exits.Spread.MeanDensity
public import PlanarASD.Proofs.Exits.Spread.MeanNorm
public import PlanarASD.Proofs.Exits.Spread.Rebase
public import PlanarASD.Proofs.Exits.Spread.Times
public import PlanarASD.Proofs.Main.TheoremC
public import PlanarASD.Proofs.Main.TheoremD
public import PlanarASD.Proofs.Process.ExitTransform
public import PlanarASD.Proofs.Process.Unique

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem ExitLarge.proof : ExitLarge.Stmt :=
  ExitLarge.proof_of LocalBoundMeasurable.proof LocalInverse.proof LocalSplitting.proof
    ExitLaplace.proof ExitEquation.proof ExitDecay.proof ExitMeanStart.proof
    StreamKernelExists.proof DiffusionUnique.proof StreamSublinear.proof

theorem ExitOne.proof : ExitOne.Stmt :=
  ExitOne.proof_of BoundedMoments.proof ExitLarge.proof

theorem FastRare.proof : FastRare.Stmt :=
  FastRare.proof_of ExitOne.proof

theorem SmallBallsUnit.proof : SmallBallsUnit.Stmt :=
  SmallBallsUnit.proof_of ExitOne.proof

theorem ExitCrude.proof : ExitCrude.Stmt :=
  ExitCrude.proof_of BandMoments.proof ExitLarge.proof DimensionGtOne.proof

theorem FarExit.proof : FarExit.Stmt :=
  FarExit.proof_of ExitCrude.proof DimensionGtOne.proof

theorem MeanNorm.proof : MeanNorm.Stmt :=
  MeanNorm.proof_of DensityEveryTime.proof FarExit.proof

theorem SpreadBetween.proof : SpreadBetween.Stmt :=
  SpreadBetween.proof_of ExitCrude.proof

theorem SmallBalls.proof : SmallBalls.Stmt :=
  SmallBalls.proof_of StreamRebase.proof DiffusionScaling.proof SmallBallsUnit.proof

theorem MomentsPolynomial.proof : MomentsPolynomial.Stmt :=
  MomentsPolynomial.proof_of StreamKernelExists.proof DiffusionUnique.proof StreamSublinear.proof
    ExitCrude.proof

theorem MotionOccupation.proof : MotionOccupation.Stmt :=
  MotionOccupation.proof_of StreamKernelExists.proof DiffusionUnique.proof StreamSublinear.proof
    DiffusionDensity.proof DimensionGtOne.proof StreamRebase.proof DiffusionScaling.proof
    TheoremB.proof MeanDensity.proof MeanNorm.proof SmallBallsOccupation.proof

theorem EnclosureCrude.proof : EnclosureCrude.Stmt :=
  EnclosureCrude.proof_of ExitCrude.proof

theorem SpreadAtTimes.proof : SpreadAtTimes.Stmt :=
  SpreadAtTimes.proof_of SmallBalls.proof TheoremB.proof

theorem MotionSharp.proof : MotionSharp.Stmt :=
  MotionSharp.proof_of DiffusionExistsUnique.proof StreamRebase.proof DiffusionScaling.proof
    StreamKernelExists.proof DiffusionUnique.proof StreamSublinear.proof SmallBalls.proof
    ExitOne.proof

theorem Enclosure.proof : Enclosure.Stmt :=
  Enclosure.proof_of EnclosureRings.proof EnclosureCrude.proof

theorem ExitPower.proof : ExitPower.Stmt :=
  ExitPower.proof_of DimensionGtOne.proof Enclosure.proof

theorem MotionExit.proof : MotionExit.Stmt :=
  MotionExit.proof_of ExitPower.proof MomentsPolynomial.proof

theorem MotionSpread.proof : MotionSpread.Stmt :=
  MotionSpread.proof_of StreamKernelExists.proof DiffusionUnique.proof StreamSublinear.proof
    DiffusionDensity.proof KilledDensity.proof DimensionGtOne.proof StreamRebase.proof
    DiffusionScaling.proof DensityEveryTime.proof FarExit.proof SpreadAtTimes.proof
    SpreadBetween.proof

theorem TheoremC.proof : TheoremC.Stmt :=
  TheoremC.proof_of MotionExit.proof MotionSpread.proof MotionOccupation.proof
    DimensionGtOne.proof StreamSublinear.proof StreamInvariance.proof DiffusionExistsUnique.proof
    DiffusionUnique.proof StreamKernelExists.proof DiffusionDensity.proof DiffusionScaling.proof

theorem TheoremD.proof : TheoremD.Stmt :=
  TheoremD.proof_of Scalar.proof Insertion.proof MotionSharp.proof

end PlanarASD
