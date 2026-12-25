module

public import PlanarASD.Statements.Background.Process.KilledProcess
public import PlanarASD.Statements.Background.Process.SquareSemigroup
public import PlanarASD.Statements.Background.Process.TransitionKernels
import PlanarASD.Proofs.Density.AssemblyDiffusion
import PlanarASD.Proofs.PDE.Regularity.LocalMax
import PlanarASD.Proofs.PDE.Resolvent.DecayAtCentre
import PlanarASD.Proofs.PDE.Resolvent.LocalMaximumScaled
import PlanarASD.Proofs.Process.PathKernelExists
import PlanarASD.Proofs.Process.Square.Basics
import PlanarASD.Proofs.Process.Square.ContinuousVersion
import PlanarASD.Proofs.Process.Square.Dual
import PlanarASD.Proofs.Process.Square.Nash
import PlanarASD.Proofs.Process.Square.Order
import PlanarASD.Proofs.Process.Square.Regular
import PlanarASD.Proofs.Process.StrongMarkov
import PlanarASD.Proofs.Process.Whole.KilledGenerator
import PlanarASD.Proofs.Process.Whole.TransitionKernels

/-! # Existence of the diffusion

Proofs of `TransitionKernelsExist.Stmt`, `KilledGenerator.Stmt` and `DiffusionExists.Stmt` (§12.1,
proof of Proposition 12.4). -/

public section

namespace PlanarASD

/-- The facts on the evolution in squares. -/
private theorem squareFacts : Whole.SquareFacts :=
  ⟨EvolutionExists.proof, EvolutionUnique.proof, EvolutionMaximum.proof, EvolutionComparison.proof,
    EvolutionDuality.proof, EvolutionResolvent.proof,
    EvolutionContinuousVersion.proof, EvolutionNash.proof⟩

/-- The decay at the centre of a square, from the local maximum estimate. -/
private theorem exitDecay : ExitDecayAtCentre.Stmt :=
  ExitDecayAtCentre.proof_of (LocalMaximumScaled.proof_of LocalMaximum.proof)

/-- The transition kernels in the plane, §12.1, proof of Lemma 12.3. -/
theorem TransitionKernelsExist.proof : TransitionKernelsExist.Stmt :=
  Whole.transitionKernels_of_facts squareFacts exitDecay

/-- The generator of the killed process, §12.1, Definition 12.1, proof of Proposition 12.4. -/
theorem KilledGenerator.proof : KilledGenerator.Stmt :=
  Whole.killedGenerator_of_facts squareFacts exitDecay

/-- Existence of the diffusion. -/
theorem DiffusionExists.proof : DiffusionExists.Stmt :=
  DiffusionExists.proof_of TransitionKernelsExist.proof PathKernelExists.proof
    StrongMarkovOfFeller.proof KilledGenerator.proof

end PlanarASD
