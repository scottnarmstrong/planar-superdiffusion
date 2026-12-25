module

public import PlanarASD.Proofs.Gauss.Comparison.StdNormal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The density of a Gaussian vector whose covariance is close to the identity

Tool for `Comparison`, the step "The density" of the proof of Lemma 6.6. The covariance
matrix is `1 + T`. We diagonalize `T`; the density is then a product over the eigenvalues. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace PlanarASD.Comparison

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

private theorem exists_diagonalization {T : Matrix ι ι ℝ} (hT : T.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (t : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = Uᵀ * diagonal t * U := by
  have hT' : T.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hT
  let V : Matrix ι ι ℝ := hT'.eigenvectorUnitary
  have h1 : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').1 hT'.eigenvectorUnitary.2
  have h2 : V * star V = 1 := (Matrix.mem_unitaryGroup_iff).1 hT'.eigenvectorUnitary.2
  have h3 : T = V * diagonal hT'.eigenvalues * star V := by
    have := hT'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have hs : star V = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hs] at h1 h2 h3
  exact ⟨Vᵀ, hT'.eigenvalues, by simpa using h2, by simpa using h1, by simpa using h3⟩

private theorem gaussianReal_eq_withDensity {t : ℝ} (ht : 0 < 1 + t) :
    gaussianReal 0 (1 + t).toNNReal = (gaussianReal 0 1).withDensity fun z =>
      ENNReal.ofReal (Real.exp (-(Real.log (1 + t)) / 2 + z ^ 2 * (t / (1 + t)) / 2)) := by
  have hv : (1 + t).toNNReal ≠ 0 := by simpa using ht
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext z
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), Real.coe_toNNReal _ ht.le,
    mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 1
  have e : Real.exp (-z ^ 2 / 2 + (-(Real.log (1 + t)) / 2 + z ^ 2 * (t / (1 + t)) / 2)) =
      (√(1 + t))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 + t))) := by
    rw [← Real.exp_log (Real.sqrt_pos.2 ht), ← Real.exp_neg, ← Real.exp_add,
      Real.log_sqrt ht.le]
    congr 1
    field_simp
    ring
  rw [e, Real.sqrt_mul (by positivity), mul_inv]
  ring

omit [DecidableEq ι] in
private theorem integral_linear_mul {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, ∫ ω, X ω i * X ω j ∂P = S i j) (c d : ι → ℝ) :
    ∫ ω, (c ⬝ᵥ X ω) * (d ⬝ᵥ X ω) ∂P = c ⬝ᵥ S *ᵥ d := by
  have hi : ∀ i j, Integrable (fun ω => c i * d j * (X ω i * X ω j)) P :=
    fun i j => ((hX i).integrable_mul (hX j)).const_mul _
  have e : ∀ ω, (c ⬝ᵥ X ω) * (d ⬝ᵥ X ω) = ∑ i, ∑ j, c i * d j * (X ω i * X ω j) := fun ω => by
    simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hS]
  ring

/-- The law of the coordinates in a basis that diagonalizes the covariance. -/
private theorem map_mulVec {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (h0 : ∀ i, ∫ ω, X ω i ∂P = 0) (S U : Matrix ι ι ℝ)
    (hS : ∀ i j, ∫ ω, X ω i * X ω j ∂P = S i j) (v : ι → ℝ≥0)
    (hv : U * S * Uᵀ = diagonal fun i => (v i : ℝ)) :
    P.map (fun ω => U *ᵥ X ω) = Measure.pi fun i => gaussianReal 0 (v i) := by
  have := hX.isProbabilityMeasure
  have h2 : ∀ i, MemLp (fun ω => X ω i) 2 P := fun i => (hX.eval i).memLp_two
  have hL : HasGaussianLaw (fun ω => U *ᵥ X ω) P :=
    hX.map_fun (LinearMap.toContinuousLinearMap (Matrix.mulVecLin U))
  refine map_eq_pi_of_diagonal hL (fun i => ?_) v fun i j => ?_
  · simp only [mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ => ((h2 j).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul, h0]
  · have h := integral_linear_mul h2 S hS (U i) (U j)
    refine h.trans ?_
    have := congrFun (congrFun hv i) j
    rw [diagonal_apply] at this
    rw [← this, Matrix.mul_assoc, mul_apply]
    simp [dotProduct, mulVec, mul_apply]

private theorem sub_log_le {t : ℝ} (ht : t ^ 2 ≤ 1 / 4) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ 2 * t ^ 2 := by
  have h := abs_le_of_sq_le_sq' (show t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by linarith) (by norm_num)
  have hp : 0 < 1 + t := by linarith [h.1]
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.one_sub_inv_le_log_of_pos hp
  refine ⟨by linarith, ?_⟩
  have : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by field_simp; ring
  have h3 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg t, h.1]
  linarith

/-- The step "The density" of the proof of Lemma 6.6. -/
theorem exists_density {T : Matrix ι ι ℝ} (hT : T.IsSymm) (hdiag : ∀ i, T i i = 0)
    (hHS : ∑ i, ∑ j, T i j ^ 2 ≤ 1 / 4) {Y : Ω → ι → ℝ} (hY : HasGaussianLaw Y P)
    (h0 : ∀ i, ∫ ω, Y ω i ∂P = 0)
    (hcov : ∀ i j, ∫ ω, Y ω i * Y ω j ∂P = (if i = j then 1 else 0) + T i j) :
    ∃ f : (ι → ℝ) → ℝ, Measurable f ∧
      P.map Y = (stdNormal ι).withDensity (fun y => ENNReal.ofReal (Real.exp (f y))) ∧
      ∀ y, 2 * |f y| ≤ 1 + |y ⬝ᵥ T *ᵥ y| + 2 * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)) := by
  obtain ⟨U, t, hU1, hU2, hTU⟩ := exists_diagonalization hT
  have htr : ∑ i, t i = 0 := by
    have h : T.trace = 0 := by simp [Matrix.trace, hdiag]
    rw [hTU, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one,
      trace_diagonal] at h
    exact h
  have hsq : ∑ i, t i ^ 2 ≤ 1 / 4 := by
    refine le_trans (le_of_eq ?_) hHS
    have h : (T * Tᵀ).trace = ∑ i, ∑ j, T i j ^ 2 := by
      simp [Matrix.trace, mul_apply, pow_two]
    have hTT : T * Tᵀ = Uᵀ * (diagonal t * diagonal t * U) := by
      rw [hT.eq]
      nth_rw 1 [hTU]
      rw [hTU]
      calc Uᵀ * diagonal t * U * (Uᵀ * diagonal t * U)
          = Uᵀ * diagonal t * (U * Uᵀ) * diagonal t * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← h, hTT, trace_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one, diagonal_mul_diagonal,
      trace_diagonal]
    simp [pow_two]
  have ht : ∀ i, t i ^ 2 ≤ 1 / 4 := fun i =>
    (Finset.single_le_sum (f := fun i => t i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hsq
  have hpos : ∀ i, 1 / 2 ≤ 1 + t i := fun i => by
    have := abs_le_of_sq_le_sq' (show t i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by linarith [ht i]) (by norm_num)
    linarith [this.1]
  let l : ι → ℝ → ℝ := fun i z =>
    -(Real.log (1 + t i)) / 2 + z ^ 2 * (t i / (1 + t i)) / 2
  let g : (ι → ℝ) → ℝ := fun z => ∑ i, l i (z i)
  have hg : Measurable g := by fun_prop
  have hUm : Measurable fun y : ι → ℝ => U *ᵥ y :=
    measurable_pi_iff.2 fun i => by simp only [mulVec, dotProduct]; fun_prop
  have hUm' : Measurable fun y : ι → ℝ => Uᵀ *ᵥ y :=
    measurable_pi_iff.2 fun i => by simp only [mulVec, dotProduct]; fun_prop
  refine ⟨fun y => g (U *ᵥ y), hg.comp hUm, ?_, fun y => ?_⟩
  · -- both laws are computed in the coordinates `U y`
    have m1 : P.map (fun ω => U *ᵥ Y ω) =
        Measure.pi fun i => gaussianReal 0 (1 + t i).toNNReal := by
      refine map_mulVec hY h0 (1 + T) U (fun i j => ?_) _ ?_
      · rw [hcov, Matrix.add_apply, Matrix.one_apply]
      · have e : ∀ i, (((1 + t i).toNNReal : ℝ≥0) : ℝ) = 1 + t i := fun i =>
          Real.coe_toNNReal _ (by linarith [hpos i])
        simp only [e]
        have e2 : U * T * Uᵀ = diagonal t := by
          rw [hTU]
          calc U * (Uᵀ * diagonal t * U) * Uᵀ
              = (U * Uᵀ) * diagonal t * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU2, Matrix.mul_one, Matrix.one_mul]
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hU2, e2, ← diagonal_one,
          diagonal_add]
    have m2 : (stdNormal ι).map (fun y => U *ᵥ y) = stdNormal ι := by
      refine map_mulVec stdNormal_hasGaussianLaw stdNormal_integral_eval 1 U (fun i j => ?_)
        (fun _ => 1) ?_
      · rw [stdNormal_integral_mul, Matrix.one_apply]
      · rw [Matrix.mul_one, hU2]; simp
    have m3 : (Measure.pi fun i => gaussianReal 0 (1 + t i).toNNReal) =
        (stdNormal ι).withDensity fun z => ENNReal.ofReal (Real.exp (g z)) := by
      have e : ∀ i, gaussianReal 0 (1 + t i).toNNReal = (gaussianReal 0 1).withDensity
          fun z => ENNReal.ofReal (Real.exp (l i z)) :=
        fun i => gaussianReal_eq_withDensity (by linarith [hpos i])
      have : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity
          fun z => ENNReal.ofReal (Real.exp (l i z))) := fun i => by rw [← e]; infer_instance
      simp_rw [e]
      rw [pi_withDensity _ _ fun i => by fun_prop]
      unfold stdNormal
      congr 1
      funext z
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
    have hYm : AEMeasurable Y P := hY.aemeasurable
    have back : ∀ y : ι → ℝ, Uᵀ *ᵥ (U *ᵥ y) = y := fun y => by
      rw [mulVec_mulVec, hU1, one_mulVec]
    have key : (P.map Y).map (fun y => U *ᵥ y) = ((stdNormal ι).withDensity
        fun y => ENNReal.ofReal (Real.exp (g (U *ᵥ y)))).map fun y => U *ᵥ y := by
      rw [AEMeasurable.map_map_of_aemeasurable hUm.aemeasurable hYm]
      refine m1.trans (m3.trans ?_)
      ext B hB
      rw [Measure.map_apply hUm hB, withDensity_apply _ (hUm hB), withDensity_apply _ hB]
      nth_rw 1 [← m2]
      exact setLIntegral_map hB (by fun_prop) hUm
    have key2 := congrArg (Measure.map fun y => Uᵀ *ᵥ y) key
    rw [Measure.map_map hUm' hUm, Measure.map_map hUm' hUm] at key2
    have : (fun y => Uᵀ *ᵥ y) ∘ (fun y => U *ᵥ y) = (id : (ι → ℝ) → ι → ℝ) := funext back
    rwa [this, Measure.map_id, Measure.map_id] at key2
  · set z := U *ᵥ y with hz
    have q1 : y ⬝ᵥ T *ᵥ y = ∑ i, t i * z i ^ 2 := by
      rw [hTU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hz]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have q2 : (T *ᵥ y) ⬝ᵥ (T *ᵥ y) = ∑ i, t i ^ 2 * z i ^ 2 := by
      have : T *ᵥ y = Uᵀ *ᵥ (diagonal t *ᵥ z) := by
        rw [hTU, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [this, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU2, one_mulVec]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e : 2 * g z = ∑ i, (t i - Real.log (1 + t i)) + ∑ i, t i * z i ^ 2 -
        ∑ i, t i ^ 2 / (1 + t i) * z i ^ 2 := by
      have h' : 2 * g z = 2 * g z + ∑ i, t i := by rw [htr, add_zero]
      rw [h', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : 1 + t i ≠ 0 := by linarith [hpos i]
      simp only [l]
      field_simp
      ring
    have b1 : 0 ≤ ∑ i, (t i - Real.log (1 + t i)) :=
      Finset.sum_nonneg fun i _ => (sub_log_le (ht i)).1
    have b2 : ∑ i, (t i - Real.log (1 + t i)) ≤ 1 := by
      refine (Finset.sum_le_sum fun i _ => (sub_log_le (ht i)).2).trans ?_
      rw [← Finset.mul_sum]; linarith
    have b3 : 0 ≤ ∑ i, t i ^ 2 / (1 + t i) * z i ^ 2 := Finset.sum_nonneg fun i _ => by
      have := hpos i
      positivity
    have b4 : ∑ i, t i ^ 2 / (1 + t i) * z i ^ 2 ≤ 2 * ∑ i, t i ^ 2 * z i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_iff₀ (by linarith [hpos i])]
      nlinarith [sq_nonneg (t i), hpos i]
    rw [q1, q2]
    change 2 * |g z| ≤ _
    rw [show 2 * |g z| = |2 * g z| by rw [abs_mul, abs_two], e, abs_le]
    have b5 := neg_abs_le (∑ i, t i * z i ^ 2)
    have b6 := le_abs_self (∑ i, t i * z i ^ 2)
    constructor <;> linarith

end PlanarASD.Comparison
