module

public import PlanarASD.Defs.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Comparison.StdNormal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Small-ball bound for finitely many values of an isonormal family, the "bounded density" of
the proof of Proposition 7.1. Used for `OneScale`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.OneSquare

/-- The standard normal law on `ℝ^n` has a density that is at most one. -/
theorem stdNormal_le_volume : ∀ n : ℕ,
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) ≤ (volume : Measure (Fin n → ℝ))
  | 0 => by
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1 => by
    have h1 : gaussianReal 0 1 ≤ (volume : Measure ℝ) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
      rw [Pi.one_apply, gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
      have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
        have := Real.two_le_pi
        norm_num
        linarith
      have h3 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
        exact neg_nonpos.2 (sq_nonneg _)
      exact (mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
    have e1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
    have e2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← e1.map_eq, ← e2.map_eq]
    exact Measure.map_mono (Measure.prod_mono h1 (stdNormal_le_volume n))
      (MeasurableEquiv.measurable _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}

/-- A linear relation between vectors holds almost surely for the values of the family. -/
theorem ae_sum_eq_zero (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → H)
    (h0 : ∑ a, c a • v a = 0) : ∀ᵐ ω ∂P, ∑ a, c a * W (v a) ω = 0 := by
  have hm : ∀ a, MemLp (fun ω => c a * W (v a) ω) 2 P := fun a => (hW.memLp _).const_mul _
  have hi : ∀ a b, Integrable (fun ω => c a * W (v a) ω * (c b * W (v b) ω)) P :=
    fun a b => (hm a).integrable_mul (hm b)
  have hs : MemLp (fun ω => ∑ a, c a * W (v a) ω) 2 P := memLp_finsetSum _ fun a _ => hm a
  have hz : ∫ ω, (∑ a, c a * W (v a) ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (∑ a, c a * W (v a) ω) ^ 2 =
        ∑ a, ∑ b, c a * W (v a) ω * (c b * W (v b) ω) := fun ω => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    have h1 : ⟪∑ a, c a • v a, ∑ b, c b • v b⟫ = 0 := by rw [h0, inner_zero_left]
    rw [sum_inner] at h1
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h1
    rw [integral_finsetSum _ fun b _ => hi a b, inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e2 : ∀ ω, c a * W (v a) ω * (c b * W (v b) ω) =
        c a * c b * (W (v a) ω * W (v b) ω) := fun ω => by ring
    simp_rw [e2]
    rw [integral_const_mul, hW.integral_mul, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]
  have h := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hs.integrable_sq).1 hz
  filter_upwards [h] with ω hω
  exact pow_eq_zero_iff two_ne_zero |>.1 hω

/-- **The small-ball bound.** If the vectors `g (i+1) - g 0` are linearly independent, then the
increments of the family have a bounded density. -/
theorem exists_smallBall (hW : IsIsonormal W P) {n : ℕ} (g : Fin (n + 1) → H)
    (hli : LinearIndependent ℝ fun i : Fin n => g i.succ - g 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 ≤ η →
      P {ω | ∀ i : Fin n, |W (g i.succ) ω - W (g 0) ω| ≤ η} ≤ ENNReal.ofReal (C * η ^ n) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set h : Fin n → H := fun i => g i.succ - g 0 with hh
  set V := Submodule.span ℝ (Set.range h) with hV
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
  have hdim : Module.finrank ℝ V = n := by
    rw [hV, finrank_span_eq_card hli, Fintype.card_fin]
  set b : OrthonormalBasis (Fin n) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim) with hb
  set hV' : Fin n → V := fun i => ⟨h i, Submodule.subset_span (Set.mem_range_self i)⟩ with hhV
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b.repr (hV' i) j with hM
  have hrep : ∀ i, h i = ∑ j, M i j • (b j : H) := by
    intro i
    have h1 := congrArg (Subtype.val : V → H) (b.sum_repr (hV' i))
    rw [Submodule.coe_sum] at h1
    exact h1.symm
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    change ∑ i, c i • h i = 0
    simp_rw [hrep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul]
    have h1 : ∑ i, c i * M i j = 0 := congrFun hc j
    rw [h1, zero_smul]
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' M with hL
  have hLdet : LinearMap.det L ≠ 0 := by rwa [hL, LinearMap.det_toLin']
  refine ⟨|(LinearMap.det L)⁻¹| * 2 ^ n, by positivity, fun η hη => ?_⟩
  set Z : Ω → Fin n → ℝ := fun ω j => W (b j : H) ω with hZ
  have hZm : Measurable Z := measurable_pi_iff.2 fun j => hW.measurable _
  have hZg : HasGaussianLaw Z P :=
    ((hW.isGaussianProcess.comp_right fun j : Fin n => (b j : H)).hasGaussianLaw
      Finset.univ).map_fun (ContinuousLinearMap.pi fun j : Fin n =>
        ContinuousLinearMap.proj (R := ℝ) (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin n))))
  have hlaw : P.map Z = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    refine Comparison.map_eq_pi_of_diagonal hZg (fun j => hW.integral_eq_zero _) (fun _ => 1)
      fun i j => ?_
    rw [hW.integral_mul, ← Submodule.coe_inner, b.inner_eq_ite]
    simp
  set box : Set (Fin n → ℝ) := Set.Icc (fun _ => -η) (fun _ => η) with hbox
  have hboxm : MeasurableSet box := measurableSet_Icc
  have hae : ∀ᵐ ω ∂P, ∀ i, W (g i.succ) ω - W (g 0) ω = L (Z ω) i := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := ae_sum_eq_zero hW (Sum.elim (fun a : Fin 2 => if a = 0 then 1 else -1)
      (fun j => -M i j)) (Sum.elim (fun a : Fin 2 => if a = 0 then g i.succ else g 0)
      (fun j => (b j : H))) (by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [Sum.elim_inl, Sum.elim_inr, one_ne_zero, ite_true, ite_false, one_smul,
          neg_smul, Finset.sum_neg_distrib]
        rw [← hrep, hh, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self])
    filter_upwards [h1] with ω hω
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hω
    simp only [Sum.elim_inl, Sum.elim_inr, one_ne_zero, ite_true, ite_false, one_mul,
      neg_mul, Finset.sum_neg_distrib] at hω
    have e : L (Z ω) i = ∑ j, M i j * Z ω j := by
      rw [hL, Matrix.toLin'_apply]
      rfl
    rw [e]
    simp only [hZ]
    linarith
  have hsub : {ω | ∀ i : Fin n, |W (g i.succ) ω - W (g 0) ω| ≤ η} ≤ᵐ[P] Z ⁻¹' (L ⁻¹' box) := by
    filter_upwards [hae] with ω hω (h1 : ∀ i : Fin n, |W (g i.succ) ω - W (g 0) ω| ≤ η)
    change L (Z ω) ∈ box
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hω i]
      exact (abs_le.1 (h1 i)).1
    · rw [← hω i]
      exact (abs_le.1 (h1 i)).2
  have hLm : MeasurableSet (L ⁻¹' box) :=
    L.continuous_of_finiteDimensional.measurable hboxm
  refine (measure_mono_ae hsub).trans ?_
  rw [← Measure.map_apply hZm hLm, hlaw]
  refine (stdNormal_le_volume n _).trans ?_
  rw [Measure.addHaar_preimage_linearMap volume hLdet, hbox, Real.volume_Icc_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show η - -η = 2 * η by ring, mul_pow, mul_assoc]

end PlanarASD.OneSquare
