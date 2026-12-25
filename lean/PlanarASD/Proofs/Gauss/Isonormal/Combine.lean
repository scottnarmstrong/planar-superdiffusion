module

public import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-! # Two independent noises give one noise

Proof of `IsIsonormal.combine`, for §1.1 and the proofs of Lemmas 4.3 and 10.8. With `B = 0`
it covers isometries, with the restrictions to a set and its complement it covers resampling, and
with `H' = ℝ^k` it covers finitely many independent normal variables. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace PlanarASD

variable {H H' Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}

/-- If `W` and `W'` are independent isonormal families and `⟪A g, A h⟫ + ⟪B g, B h⟫ = ⟪g, h⟫`,
then `h ↦ W (A h) + W' (B h)` is isonormal. -/
theorem IsIsonormal.combine [IsProbabilityMeasure P] {W' : H' → Ω → ℝ}
    (hW : IsIsonormal W P) (hW' : IsIsonormal W' P)
    (hind : IndepFun (fun ω g => W g ω) (fun ω g => W' g ω) P)
    (A : H →L[ℝ] H) (B : H →L[ℝ] H')
    (hAB : ∀ g h, ⟪A g, A h⟫_ℝ + ⟪B g, B h⟫_ℝ = ⟪g, h⟫_ℝ) :
    IsIsonormal (fun h ω => W (A h) ω + W' (B h) ω) P := by
  have hi : ∀ g g', IndepFun (W g) (W' g') P := fun g g' =>
    hind.comp (measurable_pi_apply g) (measurable_pi_apply g')
  have hc : ∀ g g', ∫ ω, W g ω * W' g' ω ∂P = 0 := fun g g' => by
    rw [(hi g g').integral_fun_mul_eq_mul_integral (hW.measurable g).aestronglyMeasurable
      (hW'.measurable g').aestronglyMeasurable, hW.integral_eq_zero, zero_mul]
  refine ⟨fun h => (hW.measurable _).add (hW'.measurable _), ⟨fun I => ?_⟩, fun h => ?_,
    fun g h => ?_⟩
  · have h1 : HasGaussianLaw (fun ω (i : I) => W (A i) ω) P :=
      (hW.isGaussianProcess.comp_right A).hasGaussianLaw I
    have h2 : HasGaussianLaw (fun ω (i : I) => W' (B i) ω) P :=
      (hW'.isGaussianProcess.comp_right B).hasGaussianLaw I
    have h3 : IndepFun (fun ω (i : I) => W (A i) ω) (fun ω (i : I) => W' (B i) ω) P :=
      IndepFun.comp (φ := fun (w : H → ℝ) (i : I) => w (A i))
        (ψ := fun (w : H' → ℝ) (i : I) => w (B i)) hind (by fun_prop) (by fun_prop)
    exact (h3.hasGaussianLaw h1 h2).add
  · rw [integral_add ((hW.memLp _).integrable (by norm_num))
      ((hW'.memLp _).integrable (by norm_num)), hW.integral_eq_zero, hW'.integral_eq_zero, add_zero]
  · have e : ∀ ω, (W (A g) ω + W' (B g) ω) * (W (A h) ω + W' (B h) ω) =
        (W (A g) ω * W (A h) ω + W' (B g) ω * W' (B h) ω) +
          (W (A g) ω * W' (B h) ω + W (A h) ω * W' (B g) ω) := fun ω => by ring
    simp_rw [e]
    have m : ∀ a b, Integrable (fun ω => W a ω * W b ω) P := fun a b =>
      (hW.memLp a).integrable_mul (hW.memLp b)
    have m' : ∀ a b, Integrable (fun ω => W' a ω * W' b ω) P := fun a b =>
      (hW'.memLp a).integrable_mul (hW'.memLp b)
    have n : ∀ a b, Integrable (fun ω => W a ω * W' b ω) P := fun a b =>
      (hW.memLp a).integrable_mul (hW'.memLp b)
    have s1 : Integrable (fun ω => W (A g) ω * W (A h) ω + W' (B g) ω * W' (B h) ω) P :=
      (m _ _).add (m' _ _)
    have s2 : Integrable (fun ω => W (A g) ω * W' (B h) ω + W (A h) ω * W' (B g) ω) P :=
      (n _ _).add (n _ _)
    rw [integral_add s1 s2, integral_add (m _ _) (m' _ _),
      integral_add (n _ _) (n _ _), hW.integral_mul, hW'.integral_mul, hc, hc, hAB]
    ring

end PlanarASD
