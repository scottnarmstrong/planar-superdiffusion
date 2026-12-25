module

public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Crossings.AssemblyDepth
public import PlanarASD.Proofs.Crossings.Depth.List
public import PlanarASD.Proofs.Crossings.Depth.Measurable
public import PlanarASD.Proofs.Crossings.Depth.Probability
public import PlanarASD.Proofs.Field.Shells.SobolevTools
public import PlanarASD.Proofs.Insertion.AssemblyComponents
public import PlanarASD.Proofs.Topology.DeepComponents

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem ShallowProbability.proof : ShallowProbability.Stmt :=
  ShallowProbability.proof_of IndependentCoordinates.proof SobolevTools.proof

theorem LongExcursions.proof : LongExcursions.Stmt :=
  LongExcursions.proof_of StreamHolder.proof StreamInvariance.proof ShallowList.proof
    ShallowMeasurable.proof ShallowProbability.proof

theorem FiniteComponents.proof : FiniteComponents.Stmt :=
  FiniteComponents.proof_of LongExcursions.proof FinitelyManyComponents.proof

end PlanarASD
