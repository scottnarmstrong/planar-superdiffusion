module

public import PlanarASD.Statements.Crossings.Depth
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Gauss.Chaining.GaussianChaining
import PlanarASD.Proofs.Gauss.Comparison.StdNormal

/-! # The integration over translates of a lattice

Proof of `LatticeGauss.Stmt`, proof of Proposition 6.2. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

private theorem gaussianPDF_le {s : ℝ≥0} (hs : 0 < s) (x : ℝ) :
    gaussianPDF 0 (s ^ 2) x ≤ ENNReal.ofReal (s : ℝ)⁻¹ := by
  have hs' : (0 : ℝ) < s := hs
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  refine (mul_le_mul (inv_anti₀ hs' ?_) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le
    (by positivity)).trans_eq (mul_one _)
  · refine Real.le_sqrt_of_sq_le ?_
    push_cast
    nlinarith [Real.two_le_pi, sq_nonneg (s : ℝ)]
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- The density of `m` independent normal variables is at most `s⁻ᵐ`. -/
private theorem pi_gaussian_le {m : ℕ} {s : ℝ≥0} (hs : 0 < s) {E : Set (Fin m → ℝ)}
    (hE : MeasurableSet E) : Measure.pi (fun _ : Fin m => gaussianReal 0 (s ^ 2)) E ≤
      ENNReal.ofReal (s : ℝ)⁻¹ ^ m * volume E := by
  have hv : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  have hs' : (0 : ℝ) < s := hs
  set D := ENNReal.ofReal (s : ℝ)⁻¹ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hs
  have hDt : D ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : (gaussianReal 0 (s ^ 2)).withDensity (gaussianPDF 0 (s ^ 2))⁻¹ = volume := by
    rw [gaussianReal_of_var_ne_zero 0 hv]
    exact withDensity_inv_same (measurable_gaussianPDF _ _)
      (.of_forall fun x => (gaussianPDF_pos 0 hv x).ne')
      (.of_forall fun x => ENNReal.ofReal_ne_top)
  have : SigmaFinite ((gaussianReal 0 (s ^ 2)).withDensity (gaussianPDF 0 (s ^ 2))⁻¹) := by
    rw [hvol]
    infer_instance
  have hpi : (volume : Measure (Fin m → ℝ)) =
      (Measure.pi fun _ : Fin m => gaussianReal 0 (s ^ 2)).withDensity
        fun y => ∏ i, (gaussianPDF 0 (s ^ 2))⁻¹ (y i) := by
    rw [← Comparison.pi_withDensity (fun _ : Fin m => gaussianReal 0 (s ^ 2))
      (fun _ => (gaussianPDF 0 (s ^ 2))⁻¹) fun _ => (measurable_gaussianPDF _ _).inv]
    simp only [hvol]
    rfl
  have h1 : D⁻¹ ^ m * Measure.pi (fun _ : Fin m => gaussianReal 0 (s ^ 2)) E ≤ volume E := by
    rw [hpi, withDensity_apply _ hE, ← setLIntegral_const]
    refine lintegral_mono fun y => ?_
    calc D⁻¹ ^ m = ∏ _i : Fin m, D⁻¹ := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ => ENNReal.inv_le_inv.2 (gaussianPDF_le hs _)
  calc Measure.pi (fun _ : Fin m => gaussianReal 0 (s ^ 2)) E
      = D ^ m * (D⁻¹ ^ m * Measure.pi (fun _ : Fin m => gaussianReal 0 (s ^ 2)) E) := by
        rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hD0 hDt, one_pow, one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

/-- A Borel set with at most `K` points in every translate of the lattice `h ℤᵐ` has the volume
at most `K hᵐ`. -/
private theorem volume_le_of_lattice {m K : ℕ} {h : ℝ} (hh : 0 < h) {E : Set (Fin m → ℝ)}
    (hE : MeasurableSet E)
    (hK : ∀ a : Fin m → ℝ, {j : Fin m → ℤ | (fun i => a i + h * j i) ∈ E}.encard ≤ K) :
    volume E ≤ ENNReal.ofReal h ^ m * K := by
  let Q : Set (Fin m → ℝ) := pi univ fun _ => Ico 0 h
  have hQ : MeasurableSet Q := .univ_pi fun _ => measurableSet_Ico
  let τ : (Fin m → ℤ) → (Fin m → ℝ) → Fin m → ℝ := fun j a i => a i + h * j i
  have hτ : ∀ j, MeasurePreserving (τ j) volume volume := fun j =>
    measurePreserving_add_right volume fun i => h * (j i : ℝ)
  have hcov : E ⊆ ⋃ j : Fin m → ℤ, τ j '' (τ j ⁻¹' E ∩ Q) := by
    intro x hx
    refine mem_iUnion.2 ⟨fun i => ⌊x i / h⌋, fun i => x i - h * ⌊x i / h⌋, ⟨?_, fun i _ => ?_⟩, ?_⟩
    · simpa [τ] using hx
    · have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x i / h)) hh.le
      have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x i / h)) hh
      rw [mul_div_cancel₀ _ hh.ne'] at h1 h2
      constructor <;> simp only <;> linarith
    · funext i
      simp [τ]
  have himg : ∀ j, volume (τ j '' (τ j ⁻¹' E ∩ Q)) = volume (τ j ⁻¹' E ∩ Q) := fun j => by
    have h1 : τ j = (· + fun i => h * (j i : ℝ)) := rfl
    rw [h1, image_add_right, measure_preimage_add_right]
  calc volume E ≤ ∑' j, volume (τ j ⁻¹' E ∩ Q) := by
        refine (measure_mono hcov).trans ((measure_iUnion_le _).trans_eq ?_)
        exact tsum_congr himg
    _ = ∫⁻ a in Q, ∑' j, (τ j ⁻¹' E).indicator 1 a := by
        rw [lintegral_tsum fun j =>
          (measurable_one.indicator ((hτ j).measurable hE)).aemeasurable]
        refine tsum_congr fun j => ?_
        rw [lintegral_indicator_one ((hτ j).measurable hE),
          Measure.restrict_apply ((hτ j).measurable hE)]
    _ ≤ ∫⁻ _ in Q, (K : ℝ≥0∞) := by
        refine lintegral_mono fun a => ?_
        have h1 : ∑' j, (τ j ⁻¹' E).indicator (1 : (Fin m → ℝ) → ℝ≥0∞) a =
            ∑' j, {j | τ j a ∈ E}.indicator (fun _ => (1 : ℝ≥0∞)) j := rfl
        rw [h1, ← tsum_subtype, ENNReal.tsum_set_one]
        exact (ENat.toENNReal_le.2 (hK a)).trans_eq (by simp)
    _ = _ := by
        rw [setLIntegral_const, mul_comm]
        congr 1
        rw [show Q = pi univ fun _ => Ico 0 h from rfl, Real.volume_pi_Ico]
        simp

/-- **The integration over translates of a lattice**, proof of Proposition 6.2. -/
theorem LatticeGauss.proof : LatticeGauss.Stmt := by
  intro m K s h Λ A hs hh hΛ hA hK
  have hs' : (0 : ℝ) < s := hs
  set π := Measure.pi fun _ : Fin m => gaussianReal 0 (s ^ 2) with hπ
  have hc : MeasurableSet {t : Fin m → ℝ | ∀ i, |t i| ≤ Λ} := by
    simp only [ofPred_forall]
    exact .iInter fun i => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have htail : ∀ i, π {t | Λ < |t i|} ≤ ENNReal.ofReal (2 * Real.exp (-(Λ / s) ^ 2 / 2)) := by
    intro i
    have hmap : π.map (fun t => t i) = gaussianReal 0 (s ^ 2) :=
      (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 (s ^ 2)) i).map_eq
    have hset : MeasurableSet {x : ℝ | Λ < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have h1 := Chaining.measure_abs_gt_le (P := gaussianReal 0 (s ^ 2)) (Z := id) (c := s ^ 2)
      (IsGaussian.hasGaussianLaw_id) (by simp) (by
        have h := variance_id_gaussianReal (μ := 0) (v := s ^ 2)
        rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
        exact h.le) hΛ
    have h2 : π {t | Λ < |t i|} = gaussianReal 0 (s ^ 2) {x | Λ < |x|} := by
      rw [← hmap, Measure.map_apply (measurable_pi_apply i) hset]
      rfl
    rw [h2]
    refine h1.trans_eq ?_
    congr 3
    push_cast
    field_simp
  have hsub : A ⊆ (A ∩ {t | ∀ i, |t i| ≤ Λ}) ∪ ⋃ i, {t | Λ < |t i|} := by
    intro t ht
    by_cases hb : ∀ i, |t i| ≤ Λ
    · exact Or.inl ⟨ht, hb⟩
    · push Not at hb
      exact Or.inr (mem_iUnion.2 hb)
  have hmain : π (A ∩ {t | ∀ i, |t i| ≤ Λ}) ≤ ENNReal.ofReal ((h / s) ^ m * K) := by
    refine (pi_gaussian_le hs (hA.inter hc)).trans ?_
    refine (mul_le_mul_right (volume_le_of_lattice hh (hA.inter hc) hK) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc, ← mul_pow,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), inv_mul_eq_div]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add hmain ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => htail i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end PlanarASD
