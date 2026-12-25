module

public import PlanarASD.Proofs.Barrier.Trial.Ring
public import PlanarASD.Proofs.Borderline.Assembly
public import PlanarASD.Proofs.Borderline.AssemblyLittle
public import PlanarASD.Proofs.Borderline.Cells.Amplitude
public import PlanarASD.Proofs.Borderline.Cells.GoodCells
public import PlanarASD.Proofs.Borderline.Cells.GoodEvent
public import PlanarASD.Proofs.Borderline.Cells.Law
public import PlanarASD.Proofs.Borderline.Cells.Measurable
public import PlanarASD.Proofs.Closing.Close10
public import PlanarASD.Proofs.Closing.Close11
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Insertion.AssemblyTypical
public import PlanarASD.Proofs.Insertion.Sites.Circle
public import PlanarASD.Proofs.Insertion.Sites.Entrance
public import PlanarASD.Proofs.Insertion.Sites.Holder
public import PlanarASD.Proofs.Insertion.Sites.Replaced
public import PlanarASD.Proofs.Insertion.Sites.Smooth
public import PlanarASD.Proofs.PDE.Smooth.Analytic
public import PlanarASD.Proofs.PDE.Spaces.Equations
public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Spaces.Skew

/-! Each theorem `X.proof` of this file applies the conditional theorem `X.proof_of` (for
Proposition 3.6 `Equality.proof_of_lemmas`) to proofs of its hypotheses. -/

public section

namespace PlanarASD

theorem Equality.proof : Equality.Stmt :=
  Equality.proof_of_lemmas AmplitudeExpansion.proof LawChange.proof GoodCells.proof
    GoodCellEvent.proof RingMassMeasurable.proof AnalyticLowerBound.proof DirichletProblem.proof
    ConstantSkew.proof H10Extend.proof H1Restrict.proof MeanResponse.proof SignSymmetry.proof
    CoarseNormBounds.proof InverseMean.proof Barrier.proof RingPositive.proof

theorem LittleEnergy.proof : LittleEnergy.Stmt :=
  LittleEnergy.proof_of DepthLoss.proof GoodCells.proof GoodCellEvent.proof RingSolution.proof
    RingMassMeasurable.proof

theorem TypicalRadius.proof : TypicalRadius.Stmt :=
  TypicalRadius.proof_of TypicalEntrance.proof TypicalHolder.proof TypicalReplaced.proof
    TypicalSmooth.proof CircleNet.proof

end PlanarASD
