module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Invariance.Symmetry
import PlanarASD.Proofs.Gauss.Invariance.ZeroOne

/-! # Symmetries and the zero-one law of the stream

Proof of `StreamInvariance.Stmt` (§1.1, proof of Corollary 1.1), from
`FieldLaw.Stmt`. -/

public section

open MeasureTheory Set

namespace PlanarASD

/-- Stationary increments with triadic scaling, reflection, rotations, and the zero-one
law, from the fact that the law of a field depends only on its covariance. -/
theorem StreamInvariance.proof_of (hFL : FieldLaw.Stmt) : StreamInvariance.Stmt := by
  intro φ μ _ hφ hμ γ _ Ω _ P _ ψ hψ
  obtain ⟨W, hW, hf⟩ := hψ
  exact ⟨fun z n => Invariance.map_rebase hFL hW hμ hf z n, Invariance.map_neg hFL hW hf,
    fun U => Invariance.map_isometry hFL hW hφ hf U,
    fun S hS hinv => Invariance.measure_invariant_zero_or_one hW hμ hf hS hinv⟩

end PlanarASD
