module

public import PlanarASD.Defs.Noise
public import PlanarASD.Proofs.Gauss.Isonormal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import PlanarASD.Proofs.Gauss.Isonormal.ShiftDensity

/-! # (4.3) and Lemma 4.5 for noise paths

Proofs of `IsIsonormal.cameronMartin` ((4.3), §4.1) and `IsIsonormal.relative` (Lemma 4.5). The
second one needs no independence: with `-h` in (4.3) the integral of `exp (W h + ‖h‖²/2)` over an
event that is invariant under the shift by `h` is `e^{‖h‖²}` times its probability. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD

namespace Isonormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The events of a subspace are events of the product σ-algebra. -/
theorem pathSigma_le (G : Submodule ℝ H) : pathSigma G ≤ MeasurableSpace.pi :=
  iSup₂_le fun g _ => (measurable_pi_apply g).comap_le

/-- Events of the coordinates orthogonal to `h` do not see the shift by `h`. -/
theorem noiseShift_mem_iff {h : H} {E : Set (H → ℝ)}
    (hE : MeasurableSet[pathSigma (Submodule.span ℝ {h})ᗮ] E) (w : H → ℝ) :
    noiseShift h w ∈ E ↔ w ∈ E := by
  let G := (Submodule.span ℝ {h})ᗮ
  let r : (H → ℝ) → (G → ℝ) := fun w g => w g
  have hle : pathSigma G ≤ MeasurableSpace.comap r MeasurableSpace.pi := by
    refine iSup₂_le fun g hg => ?_
    have : (fun w : H → ℝ => w g) = (fun v : G → ℝ => v ⟨g, hg⟩) ∘ r := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨g, hg⟩ : G)).comap_le
  obtain ⟨S, -, rfl⟩ := hle _ hE
  have : r (noiseShift h w) = r w := by
    funext g
    have : ⟪(g : H), h⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self h) g.2
    simp [r, noiseShift, this]
  simp only [Set.mem_preimage, this]

end Isonormal

open Isonormal

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- (4.3) for events of noise paths. -/
theorem IsIsonormal.cameronMartin (hW : IsIsonormal W P) (h : H)
    {B : Set (H → ℝ)} (hB : MeasurableSet B) :
    P {ω | noiseShift (-h) (fun g => W g ω) ∈ B} =
      ∫⁻ ω in {ω | (fun g => W g ω) ∈ B}, ENNReal.ofReal (Real.exp (-W h ω - ‖h‖ ^ 2 / 2)) ∂P := by
  have key := map_add_covariance_eq_withDensity hW.isGaussianProcess
    hW.integral_eq_zero hW.measurable (hW.memLp (-h)) (toLp_mem_gaussianSpace (hW.memLp (-h)))
  have h1 := congrArg (fun ν : Measure (H → ℝ) => ν B) key
  simp only [hW.integral_mul] at h1
  have hm : Measurable fun ω g => W g ω + ⟪g, -h⟫_ℝ :=
    measurable_pi_iff.2 fun g => (hW.measurable g).add_const _
  rw [Measure.map_apply hm hB, Measure.map_apply hW.path_measurable hB,
    withDensity_apply _ (hW.path_measurable hB)] at h1
  refine h1.trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hW.neg_ae h] with ω hω
  have hsq : ∫ ω', W (-h) ω' ^ 2 ∂P = ‖h‖ ^ 2 := by
    simp_rw [pow_two (W (-h) _)]
    rw [hW.integral_mul, inner_neg_neg, real_inner_self_eq_norm_sq]
  simp only [shiftDensity, hsq, hω]

/-- Lemma 4.5 for events of noise paths, without division. -/
theorem IsIsonormal.relative (hW : IsIsonormal W P) (h : H)
    {B E T : Set (H → ℝ)} (hB : MeasurableSet B)
    (hE : MeasurableSet[pathSigma (Submodule.span ℝ {h})ᗮ] E) (hBE : B ⊆ E)
    (hBT : ∀ w ∈ B, noiseShift h w ∈ T) :
    P {ω | (fun g => W g ω) ∈ B} ^ 2 ≤ ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
      P {ω | (fun g => W g ω) ∈ E} * P {ω | (fun g => W g ω) ∈ T} := by
  have hEm : MeasurableSet E := pathSigma_le _ _ hE
  let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((-W h ω - ‖h‖ ^ 2 / 2) / 2))
  let k : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((W h ω + ‖h‖ ^ 2 / 2) / 2))
  have hfm : Measurable f :=
    (Real.measurable_exp.comp ((((hW.measurable h).neg).sub_const _).div_const _)).ennreal_ofReal
  have hkm : Measurable k :=
    (Real.measurable_exp.comp (((hW.measurable h).add_const _).div_const _)).ennreal_ofReal
  have hfk : ∀ ω, f ω * k ω = 1 := fun ω => by
    simp only [f, k]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (-W h ω - ‖h‖ ^ 2 / 2) / 2 + (W h ω + ‖h‖ ^ 2 / 2) / 2 = 0 by ring]
    simp
  have hf2 : ∀ ω, f ω ^ 2 = ENNReal.ofReal (Real.exp (-W h ω - ‖h‖ ^ 2 / 2)) := fun ω => by
    simp only [f]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hk2 : ∀ ω, k ω ^ 2 = ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
      ENNReal.ofReal (Real.exp (W h ω - ‖h‖ ^ 2 / 2)) := fun ω => by
    simp only [k]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring
  set b := {ω | (fun g => W g ω) ∈ B} with hb
  have hbm : MeasurableSet b := hW.path_measurable hB
  have hbe : b ⊆ {ω | (fun g => W g ω) ∈ E} := fun ω hω => hBE hω
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict b) Real.HolderConjugate.two_two
    hfm.aemeasurable hkm.aemeasurable
  have e1 : ∫⁻ ω in b, f ω ^ 2 ∂P ≤ P {ω | (fun g => W g ω) ∈ T} := by
    simp_rw [hf2]
    rw [← hW.cameronMartin h hB]
    refine measure_mono fun ω hω => ?_
    have := hBT _ hω
    have e : noiseShift h (noiseShift (-h) fun g => W g ω) = fun g => W g ω := by
      funext g; simp [noiseShift, inner_neg_right]
    rwa [e] at this
  have e2 : ∫⁻ ω in b, k ω ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * P {ω | (fun g => W g ω) ∈ E} := by
    refine (lintegral_mono_set hbe).trans ?_
    simp_rw [hk2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have c := hW.cameronMartin (-h) hEm
    simp only [neg_neg, norm_neg, noiseShift_mem_iff hE] at c
    rw [c]
    refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).le
    filter_upwards [hW.neg_ae h] with ω hω
    rw [hω, neg_neg]
  have hone : ∫⁻ ω in b, (f * k) ω ∂P = P b := by
    simp only [Pi.mul_apply, hfk, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  rw [hone] at cs
  have sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc P b ^ 2 ≤ ((∫⁻ ω in b, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω in b, k ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ ω in b, f ω ^ 2 ∂P) * ∫⁻ ω in b, k ω ^ 2 ∂P := by
        rw [mul_pow, sq, sq]; simp only [ENNReal.rpow_two]
    _ ≤ P {ω | (fun g => W g ω) ∈ T} * (ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
          P {ω | (fun g => W g ω) ∈ E}) := mul_le_mul' e1 e2
    _ = _ := by ring

end PlanarASD
