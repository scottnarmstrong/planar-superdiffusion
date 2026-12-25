module

public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close11
public import PlanarASD.Proofs.Closing.Close12
public import PlanarASD.Proofs.Closing.Close13
public import PlanarASD.Proofs.Closing.Close14
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Closing.Close4
public import PlanarASD.Proofs.Closing.Close8
public import PlanarASD.Proofs.Exits.AssemblyDensity
public import PlanarASD.Proofs.Exits.Deterministic.Decay
public import PlanarASD.Proofs.Exits.LongAverage.LongAverage
public import PlanarASD.Proofs.Exits.Rings.OneRing
public import PlanarASD.Proofs.Exits.Somewhere.Enclosure
public import PlanarASD.Proofs.Exits.Spread.Band
public import PlanarASD.Proofs.Exits.Spread.Relax
public import PlanarASD.Proofs.Gauss.Kernels.PartField
public import PlanarASD.Proofs.Insertion.AssemblyInsertion
public import PlanarASD.Proofs.Insertion.AssemblyRare
public import PlanarASD.Proofs.Insertion.Disk.OneDisk
public import PlanarASD.Proofs.Insertion.Few.Sites
public import PlanarASD.Proofs.Insertion.NewLaw.InOut
public import PlanarASD.Proofs.Insertion.NewLaw.Number
public import PlanarASD.Proofs.Insertion.Ready.Site
public import PlanarASD.Proofs.Insertion.Sites.Pattern
public import PlanarASD.Proofs.Insertion.Stability.Around
public import PlanarASD.Proofs.Insertion.Stability.Bands
public import PlanarASD.Proofs.Insertion.Stability.Grid
public import PlanarASD.Proofs.Insertion.Stability.Inner
public import PlanarASD.Proofs.Insertion.Stability.Meeting
public import PlanarASD.Proofs.Insertion.Stability.Stable
public import PlanarASD.Proofs.Main.TheoremB
public import PlanarASD.Proofs.Topology.MeshFamilies
public import PlanarASD.Proofs.Topology.ShortPaths

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem DensityDecay.proof : DensityDecay.Stmt :=
  DensityDecay.proof_of DensityLongAverage.proof

theorem OneDisk.proof : OneDisk.Stmt :=
  OneDisk.proof_of Pattern.proof

theorem InOut.proof : InOut.Stmt :=
  InOut.proof_of OneDisk.proof

theorem FewSites.proof : FewSites.Stmt :=
  FewSites.proof_of InOut.proof

theorem RareHeights.proof : RareHeights.Stmt :=
  RareHeights.proof_of TypicalRadius.proof StableSquares.proof FewSites.proof SiteNumber.proof
    ReadySite.proof MeetingSquares.proof SeparatedFamilies.proof PathNets.proof StreamHolder.proof
    PartFieldExists.proof DimensionGtOne.proof

theorem Insertion.proof : Insertion.Stmt :=
  Insertion.proof_of CountLower.proof RareHeights.proof FiniteComponents.proof
    RationalRectangle.proof InnerContours.proof BandSum.proof OscAround.proof GridSum.proof

theorem TheoremB.proof : TheoremB.Stmt :=
  TheoremB.proof_of Scalar.proof Insertion.proof Equality.proof LowerBound.proof
    BoundedBelow.proof DimensionGtOne.proof InverseMean.proof

theorem BandMoments.proof : BandMoments.Stmt :=
  BandMoments.proof_of TheoremB.proof DimensionGtOne.proof

theorem RelaxSquares.proof : RelaxSquares.Stmt :=
  RelaxSquares.proof_of BandMoments.proof DimensionGtOne.proof

theorem DensityEveryTime.proof : DensityEveryTime.Stmt :=
  DensityEveryTime.proof_of StreamSublinear.proof DimensionGtOne.proof RelaxSquares.proof
    SquareTests.proof DensityDecay.proof

theorem EnclosureRings.proof : EnclosureRings.Stmt :=
  EnclosureRings.proof_of RingExit.proof RelaxSquares.proof

end PlanarASD
