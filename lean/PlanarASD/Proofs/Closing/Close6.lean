module

public import PlanarASD.Proofs.Barrier.AssemblyCost
public import PlanarASD.Proofs.Barrier.Flood.Height
public import PlanarASD.Proofs.Barrier.Trial.Pointwise

/-! The theorem `TrialMeshCost.proof` applies the conditional theorem `TrialMeshCost.proof_of` to
proofs of its hypotheses. -/

public section

namespace PlanarASD

theorem TrialMeshCost.proof : TrialMeshCost.Stmt :=
  TrialMeshCost.proof_of TrialPointwise.proof FloodHeightOsc.proof FloodArms.proof

end PlanarASD
