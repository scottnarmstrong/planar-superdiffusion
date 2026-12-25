module

public import PlanarASD.Defs.Field
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import PlanarASD.Proofs.Gauss.Isonormal.Existence

/-! # Isonormal families: existence and first facts

Proofs of `exists_isonormal`, `noiseSpace_secondCountable`; §1.1,
§4.1, and the elementary facts about `IsIsonormal` that the other files use. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD

/-- On every separable real Hilbert space there is an isonormal family. -/
theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIsonormal W P := by
  obtain ⟨Ω, m, P, W, h1, h2, h3, h4, h5, -⟩ := Isonormal.exists_gaussianProcess_inner H
  exact ⟨Ω, m, P, W, h1, h2, h3, h4, h5⟩

/-- The noise space is separable. -/
theorem noiseSpace_secondCountable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    SecondCountableTopology (NoiseSpace μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  unfold NoiseSpace noiseMeasure
  infer_instance

section

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- The values of an isonormal family are square integrable. -/
theorem IsIsonormal.memLp (hW : IsIsonormal W P) (h : H) : MemLp (W h) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval h).memLp_two

/-- The path `ω ↦ (W g ω)_g` of an isonormal family is measurable. -/
theorem IsIsonormal.path_measurable (hW : IsIsonormal W P) : Measurable fun ω g => W g ω :=
  measurable_pi_iff.2 hW.measurable

/-- The covariance of an isonormal family is the inner product. -/
theorem IsIsonormal.covariance_eq (hW : IsIsonormal W P) (g h : H) :
    cov[W g, W h; P] = ⟪g, h⟫_ℝ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  rw [covariance_eq_sub (hW.memLp g) (hW.memLp h), hW.integral_eq_zero, zero_mul, sub_zero]
  exact hW.integral_mul g h

/-- `W (-h) = -W h` almost surely. -/
theorem IsIsonormal.neg_ae (hW : IsIsonormal W P) (h : H) : W (-h) =ᵐ[P] fun ω => -W h ω := by
  have h1 := hW.memLp h
  have h2 := hW.memLp (-h)
  have hi : Integrable (fun ω => (W (-h) ω + W h ω) ^ 2) P := (h2.add h1).integrable_sq
  have hz : ∫ ω, (W (-h) ω + W h ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (W (-h) ω + W h ω) ^ 2 =
        W (-h) ω * W (-h) ω + 2 * (W (-h) ω * W h ω) + W h ω * W h ω := fun ω => by ring
    simp_rw [e]
    rw [integral_add, integral_add, integral_const_mul, hW.integral_mul, hW.integral_mul,
      hW.integral_mul]
    · simp only [inner_neg_left, inner_neg_right]; ring
    · exact h2.integrable_mul h2
    · exact (h2.integrable_mul h1).const_mul 2
    · exact (h2.integrable_mul h2).add ((h2.integrable_mul h1).const_mul 2)
    · exact h1.integrable_mul h1
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi).1 hz
  filter_upwards [this] with ω hω
  have : W (-h) ω + W h ω = 0 := by simpa using hω
  linarith

/-- The values on two orthogonal sets of vectors form independent families. -/
theorem IsIsonormal.indepFun_of_orthogonal (hW : IsIsonormal W P) {S T : Set H}
    (hST : ∀ g ∈ S, ∀ h ∈ T, ⟪g, h⟫_ℝ = 0) :
    IndepFun (fun ω (g : S) => W g ω) (fun ω (h : T) => W h ω) P := by
  have hG : IsGaussianProcess (Sum.elim (fun g : S => W g) (fun h : T => W h)) P := by
    refine (hW.isGaussianProcess.comp_right
      (Sum.elim (Subtype.val : S → H) (Subtype.val : T → H))).congr fun t => ?_
    cases t <;> rfl
  refine hG.indepFun_of_covariance_eq_zero (fun g => (hW.measurable g).aemeasurable)
    (fun h => (hW.measurable h).aemeasurable) fun g h => ?_
  rw [hW.covariance_eq]
  exact hST g g.2 h h.2

/-- The values on pairwise orthogonal sets of vectors form independent families. -/
theorem IsIsonormal.iIndepFun_of_orthogonal (hW : IsIsonormal W P) {ι : Type*} {S : ι → Set H}
    (hS : Pairwise fun i j => ∀ g ∈ S i, ∀ h ∈ S j, ⟪g, h⟫_ℝ = 0) :
    iIndepFun (fun (i : ι) ω (g : S i) => W g ω) P := by
  have hG : IsGaussianProcess (fun (p : (i : ι) × S i) ω => W p.2 ω) P :=
    hW.isGaussianProcess.comp_right fun p : (i : ι) × S i => (p.2 : H)
  refine hG.iIndepFun_of_covariance_eq_zero (fun i g => (hW.measurable g).aemeasurable)
    fun i j hij g h => ?_
  rw [hW.covariance_eq]
  exact hS hij g g.2 h h.2

end

end PlanarASD
