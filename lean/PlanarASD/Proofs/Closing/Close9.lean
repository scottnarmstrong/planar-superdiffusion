module

public import PlanarASD.Proofs.Borderline.AssemblyRetained
public import PlanarASD.Proofs.Borderline.Cells.Amplitude
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Crossings.AssemblyRatio
public import PlanarASD.Proofs.Crossings.Ratio.Extension
public import PlanarASD.Proofs.Crossings.Ratio.FirstLower
public import PlanarASD.Proofs.PDE.Smooth.Analytic

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` to proofs of
its hypotheses. -/

public section

namespace PlanarASD

theorem EnergyRetained.proof : EnergyRetained.Stmt :=
  EnergyRetained.proof_of AmplitudeExpansion.proof AnalyticLowerBound.proof RingSolution.proof

theorem CrossRatio.proof : CrossRatio.Stmt :=
  CrossRatio.proof_of CrossingEvents.proof FirstLower.proof CrossExtension.proof

end PlanarASD
