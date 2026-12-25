module

public import PlanarASD.Proofs.Gauss.Comparison.StdNormal
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The exponential moment of one block

Tool for `Comparison`, the step "One block" of the proof of Lemma 6.6. The singular values of
the paper are replaced by Hölder's inequality with the squared norms of the rows as weights. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace PlanarASD.Comparison

private theorem linear_law {κ : Type*} [Fintype κ] (m : κ → ℝ) :
    (stdNormal κ).map (fun y => m ⬝ᵥ y) = gaussianReal 0 (∑ j, m j ^ 2).toNNReal := by
  classical
  have hi : ∀ j, MemLp (fun y : κ → ℝ => y j) 2 (stdNormal κ) :=
    fun j => (stdNormal_hasGaussianLaw.eval j).memLp_two
  have hL : HasGaussianLaw (fun y : κ → ℝ => m ⬝ᵥ y) (stdNormal κ) :=
    stdNormal_hasGaussianLaw.map_fun (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ m))
  have h0 : ∫ y, m ⬝ᵥ y ∂stdNormal κ = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun j _ => ((hi j).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul, stdNormal_integral_eval]
  rw [hL.map_eq_gaussianReal, h0, variance_of_integral_eq_zero hL.aemeasurable h0]
  congr 2
  have e : ∀ y : κ → ℝ, (m ⬝ᵥ y) ^ 2 = ∑ i, ∑ j, m i * m j * (y i * y j) := fun y => by
    rw [pow_two, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hij : ∀ i j, Integrable (fun y : κ → ℝ => m i * m j * (y i * y j)) (stdNormal κ) :=
    fun i j => ((hi i).integrable_mul (hi j)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hij i j]
  simp [integral_const_mul, stdNormal_integral_mul, pow_two]

/-- The constant of one block. -/
private noncomputable def blockK : ℝ := 1 + (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 4))

private theorem one_le_blockK : 1 ≤ blockK := by
  unfold blockK
  have : 0 ≤ (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 4)) := by positivity
  linarith

private theorem lintegral_exp_sq :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂gaussianReal 0 1 ≤ ENNReal.ofReal blockK := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 4))) x =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2)) := fun x => by
    simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one,
      mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _) (.of_forall fun x => by positivity),
    integral_const_mul, integral_gaussian]
  exact ENNReal.ofReal_le_ofReal (by unfold blockK; linarith)

/-- `E exp (|M U'|² / 4)` is bounded. -/
private theorem lintegral_exp_mulVec_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (hM : ∑ i, ∑ j, M i j ^ 2 ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ((M *ᵥ y) ⬝ᵥ (M *ᵥ y) / 4)) ∂stdNormal κ ≤
      ENNReal.ofReal blockK := by
  let p : ι → ℝ := fun i => ∑ j, M i j ^ 2
  have hp0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  let f : ι → (κ → ℝ) → ℝ≥0∞ := fun i y =>
    ENNReal.ofReal (Real.exp (((√(p i))⁻¹ * (M i ⬝ᵥ y)) ^ 2 / 4))
  have hd : ∀ m : κ → ℝ, Measurable fun y : κ → ℝ => m ⬝ᵥ y := fun m => by
    simp only [dotProduct]; fun_prop
  have hf : ∀ i, Measurable (f i) := fun i => by have := hd (M i); fun_prop
  have e : ∀ y, ENNReal.ofReal (Real.exp ((M *ᵥ y) ⬝ᵥ (M *ᵥ y) / 4)) = ∏ i, f i y ^ p i := by
    intro y
    have : ∀ i, f i y ^ p i = ENNReal.ofReal (Real.exp ((M i ⬝ᵥ y) ^ 2 / 4)) := fun i => by
      simp only [f]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      rcases (hp0 i).eq_or_lt with h | h
      · have hz : ∀ j, M i j = 0 := fun j => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (M i j)).1 h.symm j
            (Finset.mem_univ j)
          simpa using this
        have : M i ⬝ᵥ y = 0 := by simp [dotProduct, hz]
        simp [this]
      · rw [mul_pow, inv_pow, Real.sq_sqrt h.le]
        field_simp
    simp_rw [this]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.sum_div]
    simp only [dotProduct, mulVec, pow_two]
  simp_rw [e]
  have hK : 1 ≤ ENNReal.ofReal blockK := ENNReal.one_le_ofReal.2 one_le_blockK
  have hone : ∀ i, ∫⁻ y, f i y ∂stdNormal κ ≤ ENNReal.ofReal blockK := fun i => by
    rcases (hp0 i).eq_or_lt with h | h
    · simp only [f, ← h]
      simpa using hK
    · have h1 : ∀ y, f i y = ENNReal.ofReal
          (Real.exp (((fun j => (√(p i))⁻¹ * M i j) ⬝ᵥ y) ^ 2 / 4)) := fun y => by
        simp only [f, dotProduct, Finset.mul_sum, mul_assoc]
      simp_rw [h1]
      have h2 := linear_law fun j => (√(p i))⁻¹ * M i j
      have h3 : ∑ j, ((√(p i))⁻¹ * M i j) ^ 2 = 1 := by
        simp_rw [mul_pow, inv_pow, Real.sq_sqrt h.le]
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ h.ne'
      rw [h3, Real.toNNReal_one] at h2
      rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 2 / 4)))
        (by fun_prop) (hd _), h2]
      exact lintegral_exp_sq
  refine (lintegral_prod_rpow_le Finset.univ (fun i _ => (hf i).aemeasurable) hM
    fun i _ => hp0 i).trans ?_
  calc ∏ i, (∫⁻ y, f i y ∂stdNormal κ) ^ p i ≤ ∏ i, ENNReal.ofReal blockK ^ p i :=
        Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow (hone i) (hp0 i)
    _ = ENNReal.ofReal blockK ^ ∑ i, p i := by
        rw [ENNReal.ofReal_rpow_of_pos (by linarith [one_le_blockK]),
          Real.rpow_sum_of_pos (by linarith [one_le_blockK]),
          ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (by linarith [one_le_blockK]) _]
        exact Finset.prod_congr rfl fun i _ =>
          ENNReal.ofReal_rpow_of_pos (by linarith [one_le_blockK])
    _ ≤ ENNReal.ofReal blockK ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hK hM
    _ = _ := ENNReal.rpow_one _

private theorem lintegral_exp_mul (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gaussianReal 0 v =
      ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (.of_forall fun x => (Real.exp_pos _).le)]
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  simp only [mgf, id] at this
  rw [this]
  simp

/-- `E exp (|U · x| / 4)` for a fixed vector `x`. -/
private theorem lintegral_exp_abs_dot {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (|u ⬝ᵥ x| / 4)) ∂stdNormal ι ≤
      2 * ENNReal.ofReal (Real.exp (x ⬝ᵥ x / 4)) := by
  have hd : Measurable fun y : ι → ℝ => x ⬝ᵥ y := by simp only [dotProduct]; fun_prop
  have hv : ((∑ j, x j ^ 2).toNNReal : ℝ) = x ⬝ᵥ x := by
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp only [dotProduct, pow_two]
  have hx : 0 ≤ x ⬝ᵥ x := by rw [← hv]; exact NNReal.coe_nonneg _
  have h1 : ∀ u : ι → ℝ, ENNReal.ofReal (Real.exp (|u ⬝ᵥ x| / 4)) ≤
      ENNReal.ofReal (Real.exp (1 / 4 * (x ⬝ᵥ u))) +
        ENNReal.ofReal (Real.exp (-(1 / 4) * (x ⬝ᵥ u))) := fun u => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, dotProduct_comm u x]
    refine ENNReal.ofReal_le_ofReal ?_
    have p1 := Real.exp_pos (1 / 4 * (x ⬝ᵥ u))
    have p2 := Real.exp_pos (-(1 / 4) * (x ⬝ᵥ u))
    rcases abs_cases (x ⬝ᵥ u) with h | h
    · rw [h.1, show x ⬝ᵥ u / 4 = 1 / 4 * (x ⬝ᵥ u) by ring]; linarith
    · rw [h.1, show -(x ⬝ᵥ u) / 4 = -(1 / 4) * (x ⬝ᵥ u) by ring]; linarith
  have h2 : ∀ t : ℝ, t ^ 2 = 1 / 16 →
      ∫⁻ u, ENNReal.ofReal (Real.exp (t * (x ⬝ᵥ u))) ∂stdNormal ι ≤
        ENNReal.ofReal (Real.exp (x ⬝ᵥ x / 4)) := fun t ht => by
    rw [← lintegral_map (f := fun z : ℝ => ENNReal.ofReal (Real.exp (t * z))) (by fun_prop) hd,
      linear_law, lintegral_exp_mul, hv, ht]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left (by fun_prop), two_mul]
  exact add_le_add (h2 _ (by norm_num)) (h2 _ (by norm_num))

/-- The step "One block" of the proof of Lemma 6.6. -/
theorem exists_block_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ), ∑ i, ∑ j, M i j ^ 2 ≤ 1 →
    ∫⁻ q : (ι → ℝ) × (κ → ℝ), ENNReal.ofReal (Real.exp
      ((|q.1 ⬝ᵥ M *ᵥ q.2| + (M *ᵥ q.2) ⬝ᵥ (M *ᵥ q.2)) / 8))
        ∂(stdNormal ι).prod (stdNormal κ) ≤ ENNReal.ofReal K := by
  refine ⟨3 * blockK, by linarith [one_le_blockK], fun ι κ _ _ M hM => ?_⟩
  have m1 : Measurable fun q : (ι → ℝ) × (κ → ℝ) => q.1 ⬝ᵥ M *ᵥ q.2 := by
    simp only [dotProduct, mulVec]; fun_prop
  have m2 : Measurable fun y : κ → ℝ => (M *ᵥ y) ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hB := lintegral_exp_mulVec_sq M hM
  have h1 : ∀ q : (ι → ℝ) × (κ → ℝ), ENNReal.ofReal (Real.exp
      ((|q.1 ⬝ᵥ M *ᵥ q.2| + (M *ᵥ q.2) ⬝ᵥ (M *ᵥ q.2)) / 8)) ≤
      ENNReal.ofReal (Real.exp (|q.1 ⬝ᵥ M *ᵥ q.2| / 4)) +
        ENNReal.ofReal (Real.exp ((M *ᵥ q.2) ⬝ᵥ (M *ᵥ q.2) / 4)) := fun q => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    generalize |q.1 ⬝ᵥ M *ᵥ q.2| = a
    generalize (M *ᵥ q.2) ⬝ᵥ (M *ᵥ q.2) = b
    rcases le_total a b with h | h
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_prod_symm _ (by fun_prop),
    lintegral_prod_symm _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  have h2 : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (|x ⬝ᵥ M *ᵥ y| / 4)) ∂stdNormal ι ∂stdNormal κ ≤
      2 * ENNReal.ofReal blockK := by
    refine (lintegral_mono fun y => lintegral_exp_abs_dot (M *ᵥ y)).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    gcongr
  refine (add_le_add h2 hB).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

end PlanarASD.Comparison
