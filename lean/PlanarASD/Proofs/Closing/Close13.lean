module

public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close11
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Counting.AssemblyLower
public import PlanarASD.Proofs.Counting.Lower.Reach
public import PlanarASD.Proofs.Main.ContourDimension
public import PlanarASD.Proofs.Topology.BoxDimension

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem CountLower.proof : CountLower.Stmt :=
  CountLower.proof_of ReachedSquare.proof CountMoments.proof StreamHolder.proof

theorem ContourDimension.proof : ContourDimension.Stmt :=
  ContourDimension.proof_of CountUniform.proof CountMoments.proof CountLower.proof
    DimensionGtOne.proof StreamSupport.proof StreamInvariance.proof BoxDimension.proof

end PlanarASD
