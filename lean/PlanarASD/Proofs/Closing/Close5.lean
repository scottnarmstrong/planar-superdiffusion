module

public import PlanarASD.Proofs.Closing.Close1
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Density.AssemblyDiffusion
public import PlanarASD.Proofs.Process.Density.Targets
public import PlanarASD.Proofs.Process.DensityMeasurable
public import PlanarASD.Proofs.Process.Environment
public import PlanarASD.Proofs.Process.ExitTransform
public import PlanarASD.Proofs.Process.Square.ContinuousVersion
public import PlanarASD.Proofs.Process.Square.Dual
public import PlanarASD.Proofs.Process.Square.Nash
public import PlanarASD.Proofs.Process.Square.Regular
public import PlanarASD.Proofs.Process.StreamMeasurable
public import PlanarASD.Proofs.Process.TimeForm
public import PlanarASD.Proofs.Process.Unique
public import PlanarASD.Proofs.Process.Whole.Targets

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem DiffusionExistsUnique.proof : DiffusionExistsUnique.Stmt :=
  DiffusionExistsUnique.proof_of DiffusionExists.proof DiffusionUnique.proof

theorem StreamKernelExists.proof : StreamKernelExists.Stmt :=
  StreamKernelExists.proof_of DiffusionExists.proof

theorem GeneratorTimeForm.proof : GeneratorTimeForm.Stmt :=
  GeneratorTimeForm.proof_of EvolutionContinuousVersion.proof EvolutionResolvent.proof
    EvolutionNash.proof

theorem DiffusionDensity.proof : DiffusionDensity.Stmt :=
  DiffusionDensity.proof_of GeneratorTimeForm.proof DiffusionExists.proof EvolutionNash.proof
    EvolutionDuality.proof

theorem DensityDuality.proof : DensityDuality.Stmt :=
  DensityDuality.proof_of GeneratorTimeForm.proof EvolutionNash.proof EvolutionDuality.proof

theorem DensityChapmanKolmogorov.proof : DensityChapmanKolmogorov.Stmt :=
  DensityChapmanKolmogorov.proof_of GeneratorTimeForm.proof DiffusionExists.proof
    EvolutionNash.proof EvolutionDuality.proof

theorem DiffusionInvariant.proof : DiffusionInvariant.Stmt :=
  DiffusionInvariant.proof_of GeneratorTimeForm.proof DiffusionExists.proof EvolutionNash.proof
    EvolutionDuality.proof

theorem KilledDensity.proof : KilledDensity.Stmt :=
  KilledDensity.proof_of GeneratorTimeForm.proof DiffusionExists.proof EvolutionNash.proof
    EvolutionDuality.proof

theorem DensityMeasurable.proof : DensityMeasurable.Stmt :=
  DensityMeasurable.proof_of DiffusionDensity.proof

theorem EnvironmentInvariant.proof : EnvironmentInvariant.Stmt :=
  EnvironmentInvariant.proof_of DiffusionExists.proof DiffusionDensity.proof

theorem RandomEnvironment.proof : RandomEnvironment.Stmt :=
  RandomEnvironment.proof_of DiffusionExists.proof DiffusionDensity.proof

theorem DiffusionEnvironment.proof : DiffusionEnvironment.Stmt :=
  DiffusionEnvironment.proof_of EnvironmentInvariant.proof StreamInvariance.proof
    StreamSublinear.proof

theorem Diffusion.proof : Diffusion.Stmt :=
  Diffusion.proof_of StreamSublinear.proof DiffusionExistsUnique.proof DiffusionDensity.proof
    DensityDuality.proof KilledDensity.proof ExitLaplace.proof DiffusionScaling.proof
    StreamKernelExists.proof DensityMeasurable.proof DiffusionEnvironment.proof

end PlanarASD
