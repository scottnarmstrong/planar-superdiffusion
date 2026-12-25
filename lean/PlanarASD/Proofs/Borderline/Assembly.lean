module

public import PlanarASD.Proofs.Borderline.AssemblyRetained

/-! Section 11 put together: Proposition 3.6 from the statements of Section 11 that have no assembly
of their own, and from statements of other parts. -/

public section

namespace PlanarASD

/-- **Proposition 3.6** from the lemmas. The first five hypotheses belong to Section 11, the others
to the background, to Section 5 and to Section 3. -/
theorem Equality.proof_of_lemmas (hX : AmplitudeExpansion.Stmt) (hW : LawChange.Stmt)
    (hG : GoodCells.Stmt) (hGm : GoodCellEvent.Stmt) (hm : RingMassMeasurable.Stmt)
    (hA : AnalyticLowerBound.Stmt) (hD : DirichletProblem.Stmt) (hC : ConstantSkew.Stmt)
    (hE : H10Extend.Stmt) (hH : H1Restrict.Stmt) (hMR : MeanResponse.Stmt)
    (hS : SignSymmetry.Stmt) (hN : CoarseNormBounds.Stmt) (hI : InverseMean.Stmt)
    (hB : Barrier.Stmt) (hP : RingPositive.Stmt) : Equality.Stmt :=
  have hR := RingSolution.proof_of hD hC
  have hL := LittleEnergy.proof_of
    (DepthLoss.proof_of (EnergyRetained.proof_of hX hA hR) hW hGm hm hR) hG hGm hR hm
  Equality.proof_of hL hB hP hR hm hMR hS hN hI hE hH

end PlanarASD
