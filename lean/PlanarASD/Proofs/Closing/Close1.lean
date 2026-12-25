module

public import PlanarASD.Proofs.Density.AssemblyDiffusion
public import PlanarASD.Proofs.Field.AssemblyComparison
public import PlanarASD.Proofs.Field.AssemblyEvents
public import PlanarASD.Proofs.Field.AssemblyFields
public import PlanarASD.Proofs.Gauss.Comparison.Main
public import PlanarASD.Proofs.Gauss.Isonormal.Targets
public import PlanarASD.Proofs.Gauss.Product.Concentration
public import PlanarASD.Proofs.Insertion.AssemblyStable
public import PlanarASD.Proofs.Process.Covariance
public import PlanarASD.Proofs.Topology.SeparationProofs
public import PlanarASD.Proofs.Topology.Thresholds
public import PlanarASD.Proofs.Topology.Visits

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem DiffusionScaling.proof : DiffusionScaling.Stmt :=
  DiffusionScaling.proof_of DiffusionScale.proof DiffusionTranslate.proof

theorem FieldComparison.proof : FieldComparison.Stmt :=
  FieldComparison.proof_of Comparison.proof IncrementEvents.proof

theorem FieldRelativeShift.proof : FieldRelativeShift.Stmt :=
  FieldRelativeShift.proof_of CameronMartin.proof

theorem FieldConcentration.proof : FieldConcentration.Stmt :=
  FieldConcentration.proof_of Concentration.proof

theorem ChangeOutside.proof : ChangeOutside.Stmt :=
  ChangeOutside.proof_of RegionSpaces.proof EntranceCut.proof Thresholds.proof

end PlanarASD
