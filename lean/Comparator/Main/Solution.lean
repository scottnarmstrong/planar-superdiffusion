module

public import Comparator.Main.SolutionBasic
import PlanarASD.Proofs.Closing.Close10
import PlanarASD.Proofs.Closing.Close13
import PlanarASD.Proofs.Closing.Close15
import PlanarASD.Proofs.Closing.Close16

/-!
# Proof of the challenge

The copied definitions unfold to those of the library. The structures among them are matched field
by field; then each copied statement is the library's statement, and the library proves it.
-/

namespace PlanarASDComparator.Main

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem isKernel_iff (φ : Plane → ℝ) : IsKernel φ ↔ PlanarASD.IsKernel φ :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

private theorem isScaleMeasure_iff (μ : Measure ℝ) :
    IsScaleMeasure μ ↔ PlanarASD.IsScaleMeasure μ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

private theorem isIsonormal_iff {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (W : H → Ω → ℝ) (P : Measure Ω) :
    IsIsonormal W P ↔ PlanarASD.IsIsonormal W P :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

private theorem isFieldOf_iff {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (k : Plane → NoisePoint → ℝ) (W : NoiseSpace μ → Ω → ℝ) (P : Measure Ω)
    (ψ : Ω → C(Plane, ℝ)) : IsFieldOf k W P ψ ↔ PlanarASD.IsFieldOf k W P ψ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

private theorem isStream_iff (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)) :
    IsStream φ μ γ P ψ ↔ PlanarASD.IsStream φ μ γ P ψ := by
  constructor
  · rintro ⟨W, h1, h2⟩
    exact ⟨W, (isIsonormal_iff W P).1 h1, (isFieldOf_iff _ W P ψ).1 h2⟩
  · rintro ⟨W, h1, h2⟩
    exact ⟨W, (isIsonormal_iff W P).2 h1, (isFieldOf_iff _ W P ψ).2 h2⟩

private theorem everyStream_iff (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ)
    (S : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → C(Plane, ℝ)) → Prop) :
    EveryStream φ μ γ S ↔ PlanarASD.EveryStream φ μ γ S := by
  unfold EveryStream PlanarASD.EveryStream
  simp only [isStream_iff]

private theorem forModels_iff (S : (Plane → ℝ) → Measure ℝ → ℝ → Prop) :
    ForModels S ↔ PlanarASD.ForModels S := by
  unfold ForModels PlanarASD.ForModels
  simp only [isKernel_iff, isScaleMeasure_iff]

private theorem isCrossingExponent_iff (φ : Plane → ℝ) (μ : Measure ℝ) (γ α : ℝ) :
    IsCrossingExponent φ μ γ α ↔ PlanarASD.IsCrossingExponent φ μ γ α := by
  unfold IsCrossingExponent PlanarASD.IsCrossingExponent
  simp only [everyStream_iff]
  exact Iff.rfl

private theorem forExponents_iff (S : (Plane → ℝ) → Measure ℝ → ℝ → ℝ → Prop) :
    ForExponents S ↔ PlanarASD.ForExponents S := by
  unfold ForExponents PlanarASD.ForExponents
  simp only [forModels_iff, isCrossingExponent_iff]

private theorem isTest_iff (U : Set Plane) (φ : Plane → ℝ) :
    IsTest U φ ↔ PlanarASD.IsTest U φ :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private theorem isH1_iff (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) :
    IsH1 U u p ↔ PlanarASD.IsH1 U u p :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff U φ).2 h)⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff U φ).1 h)⟩⟩

private theorem isH10_iff (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) :
    IsH10 U u p ↔ PlanarASD.IsH10 U u p := by
  constructor
  · rintro ⟨h, φ, h1, h2⟩
    exact ⟨(isH1_iff U u p).1 h, φ, fun n => (isTest_iff U _).1 (h1 n), h2⟩
  · rintro ⟨h, φ, h1, h2⟩
    exact ⟨(isH1_iff U u p).2 h, φ, fun n => (isTest_iff U _).2 (h1 n), h2⟩

private theorem isWeakSolution_iff (U : Set Plane) (ν : ℝ) (ψ f u : Plane → ℝ)
    (p : Plane → Plane) :
    IsWeakSolution U ν ψ f u p ↔ PlanarASD.IsWeakSolution U ν ψ f u p :=
  ⟨fun ⟨a, b⟩ => ⟨(isH1_iff U u p).1 a, fun w r h => b w r ((isH10_iff U w r).2 h)⟩,
    fun ⟨a, b⟩ => ⟨(isH1_iff U u p).2 a, fun w r h => b w r ((isH10_iff U w r).1 h)⟩⟩

private theorem responseForm_eq (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (e : Plane) :
    responseForm U ν ψ e = PlanarASD.responseForm U ν ψ e := by
  unfold responseForm PlanarASD.responseForm responseValues PlanarASD.responseValues
  simp only [isWeakSolution_iff]

private theorem coarseInv_eq (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) :
    coarseInv U ν ψ = PlanarASD.coarseInv U ν ψ := by
  funext i j
  simp only [coarseInv, PlanarASD.coarseInv, responseForm_eq]

private theorem meanInv_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → Plane → ℝ)
    (ν : ℝ) : meanInv P ψ ν = PlanarASD.meanInv P ψ ν := by
  unfold meanInv PlanarASD.meanInv
  simp only [coarseInv_eq]
  rfl

private theorem isDirichletSolution_iff (ν : ℝ) (ψ : Plane → ℝ) (U : Set Plane) (lam : ℝ)
    (f u : Plane → ℝ) :
    IsDirichletSolution ν ψ U lam f u ↔ PlanarASD.IsDirichletSolution ν ψ U lam f u := by
  constructor
  · rintro ⟨p, h1, h2⟩
    exact ⟨p, (isH10_iff U u p).1 h1, fun φ h => h2 φ ((isTest_iff U φ).2 h)⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨p, (isH10_iff U u p).2 h1, fun φ h => h2 φ ((isTest_iff U φ).1 h)⟩

private theorem hasGenerator_iff (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) :
    HasGenerator ν ψ P ↔ PlanarASD.HasGenerator ν ψ P := by
  unfold HasGenerator PlanarASD.HasGenerator
  simp only [isDirichletSolution_iff]
  exact Iff.rfl

private theorem isDiffusion_iff (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) :
    IsDiffusion ν ψ P ↔ PlanarASD.IsDiffusion ν ψ P :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, (hasGenerator_iff ν ψ P).1 d⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, b, c, (hasGenerator_iff ν ψ P).2 d⟩⟩

private theorem theoremA_iff : TheoremA ↔ PlanarASD.TheoremA.Stmt := by
  unfold TheoremA PlanarASD.TheoremA.Stmt
  simp only [isKernel_iff, isScaleMeasure_iff, isStream_iff, isCrossingExponent_iff]
  exact Iff.rfl

private theorem contourDimension_iff :
    ContourDimension ↔ PlanarASD.ContourDimension.Stmt := by
  unfold ContourDimension PlanarASD.ContourDimension.Stmt
  simp only [forExponents_iff, everyStream_iff]
  exact Iff.rfl

private theorem theoremB_iff : TheoremB ↔ PlanarASD.TheoremB.Stmt := by
  unfold TheoremB PlanarASD.TheoremB.Stmt
  simp only [forExponents_iff, everyStream_iff, meanInv_eq, coarseInv_eq]
  exact Iff.rfl

private theorem theoremCQuenched_iff (z ν : ℝ) (ψ : Plane → ℝ) :
    TheoremCQuenched z ν ψ ↔ PlanarASD.TheoremCQuenched z ν ψ := by
  unfold TheoremCQuenched PlanarASD.TheoremCQuenched
  simp only [isDiffusion_iff]
  exact Iff.rfl

private theorem theoremC_iff : TheoremC ↔ PlanarASD.TheoremC.Stmt := by
  unfold TheoremC PlanarASD.TheoremC.Stmt
  simp only [forExponents_iff, everyStream_iff, theoremCQuenched_iff]
  exact Iff.rfl

private theorem theoremD_iff : TheoremD ↔ PlanarASD.TheoremD.Stmt := by
  unfold TheoremD PlanarASD.TheoremD.Stmt
  simp only [forExponents_iff, everyStream_iff, isDiffusion_iff]
  exact Iff.rfl

/-- Theorem A, Corollary 1.1 and Theorems B, C and D, in that order. -/
public theorem main : TheoremA ∧ ContourDimension ∧ TheoremB ∧ TheoremC ∧ TheoremD :=
  ⟨theoremA_iff.2 PlanarASD.TheoremA.proof,
    contourDimension_iff.2 PlanarASD.ContourDimension.proof,
    theoremB_iff.2 PlanarASD.TheoremB.proof, theoremC_iff.2 PlanarASD.TheoremC.proof,
    theoremD_iff.2 PlanarASD.TheoremD.proof⟩

end PlanarASDComparator.Main
