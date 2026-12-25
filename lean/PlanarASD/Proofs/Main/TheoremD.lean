module

public import PlanarASD.Statements.Section3.Motion
public import PlanarASD.Proofs.Main.TheoremB

/-! The deduction of Theorem D, §3.4: Proposition 3.7 (i), where `c` is bounded by the first part
of the proof of Theorem B. -/

public section

namespace PlanarASD

/-- **Theorem D**, §3.4. -/
theorem TheoremD.proof_of (hS : Scalar.Stmt) (hI : Insertion.Stmt) (hM : MotionSharp.Stmt) :
    TheoremD.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF
  refine hM φ μ hφ hμ γ hγ fun Ω _ P _ ψ hψ => ?_
  obtain ⟨M, h⟩ := upper_b hS hI φ μ hφ hμ γ hγ α hα 0 ⟨le_rfl, one_pos⟩ (by simpa using hF)
    Ω P ψ hψ
  exact ⟨M, fun ν hν => by simpa using h ν hν⟩

end PlanarASD
