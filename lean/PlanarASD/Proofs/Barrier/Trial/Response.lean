module

public import PlanarASD.Proofs.Barrier.Trial.Energy
public import PlanarASD.Proofs.Inverse.AssemblyVariational
public import PlanarASD.Proofs.PDE.Spaces.Facts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! `BarrierResponse.Stmt`, §8.4, proof of Proposition 8.1: on the square of side one with
centre `(1,0)` a barrier pair bounds `e₁·C_ν(S)e₁` from below by the inverse of its cost. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Trial

private theorem gradient_apply_zero (g : Plane → ℝ) (x : Plane) : ∇ g x 0 = fderiv ℝ g x e₁ := by
  have h : ⟪∇ g x, e₁⟫ = fderiv ℝ g x e₁ := by
    rw [gradient]
    exact InnerProductSpace.toDual_symm_apply
  rw [← h, real_inner_comm, inner_e₁]

/-- The integral of `∂₁V` over the square `(1/2, 3/2) × (-1/2, 1/2)`, if `V` is one on its left
side and zero on its right side. -/
private theorem integral_partial_square {V : Plane → ℝ} (hV : ContDiff ℝ 1 V)
    (hl : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), V (WithLp.toLp 2 ![1 / 2, y]) = 1)
    (hr : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), V (WithLp.toLp 2 ![3 / 2, y]) = 0) :
    ∫ x in openSquare e₁ 1, fderiv ℝ V x e₁ = -1 := by
  set Φ : ℝ × ℝ → Plane := fun q => WithLp.toLp 2 ![q.1, q.2] with hΦ
  have hΦm : MeasurePreserving Φ volume volume := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm
    exact h1
  have hΦe : MeasurableEmbedding Φ :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurableEmbedding
  have hpre : Φ ⁻¹' openSquare e₁ 1 =
      Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    ext q
    simp only [openSquare, mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, hΦ, e₁, mem_prod,
      mem_Ioo, abs_lt]
    simp only [PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ite_true, one_ne_zero, ite_false]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set g : Plane → ℝ := fun x => fderiv ℝ V x e₁ with hg
  have hgc : Continuous g := (hV.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hΦc : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hint : IntegrableOn (fun q => g (Φ q))
      (Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) (volume.prod volume) :=
    ((hgc.comp hΦc).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hline : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      ∫ t in Ioo (1 / 2 : ℝ) (3 / 2), g (Φ (t, y)) = -1 := by
    intro y hy
    have hd : ∀ t : ℝ, HasDerivAt (fun s => V (Φ (s, y))) (g (Φ (t, y))) t := by
      intro t
      have h1 : HasDerivAt (fun s => Φ (s, y)) e₁ t := by
        have h : HasDerivAt (fun s : ℝ => ![s, y]) ![1, 0] t := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · exact hasDerivAt_id t
          · exact hasDerivAt_const t y
        have h2 := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
          ).hasFDerivAt.comp_hasDerivAt t h
        refine h2.congr_deriv (PiLp.ext fun i => ?_)
        fin_cases i <;> simp [e₁]
      exact ((hV.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((hgc.comp (hΦc.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)]
    simp only [hΦ, hl y hy, hr y hy, zero_sub]
  rw [← hΦm.setIntegral_preimage_emb hΦe g, hpre, Measure.volume_eq_prod,
    setIntegral_prod _ hint, integral_integral_swap (by
      rw [Measure.prod_restrict]; exact hint),
    setIntegral_congr_fun measurableSet_Ioo hline, setIntegral_const, Real.volume_real_Ioo]
  norm_num

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial

/-- A barrier pair bounds `e₁·C_ν(S)e₁` from below, proof of Proposition 8.1. -/
theorem BarrierResponse.proof : BarrierResponse.Stmt := by
  intro V q hVq f ν hν
  change 1 ≤ ENNReal.ofReal (responseForm (openSquare e₁ 1) ν f e₁) *
    ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ V) q x)
  set S := openSquare e₁ 1 with hS
  have := InverseAsm.isFiniteMeasure_square e₁ one_pos
  have hVt : IsTest univ V := by
    have hbd : Bornology.IsBounded (openSquare 0 3 : Set Plane) :=
      Spaces.isBounded_openSquare 0 3
    refine ⟨hVq.contDiff, ?_, subset_univ _⟩
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport V)
      (hbd.subset hVq.support)
  have hVH : IsH1 S V (∇ V) := H1Restrict.proof univ S (InverseAsm.isOpen_openSquare _ _)
    (subset_univ _) V _ (IsTest.isH1 hVt univ Subset.rfl)
  have hqm : MemLp q 2 (volume.restrict S) := by
    obtain ⟨C, hC⟩ := hVq.bounded_flux
    exact MemLp.of_bound hVq.measurable_flux.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  have hdiv : ∀ φ, IsTest S φ → ∫ x in S, ⟪q x, ∇ φ x⟫ = 0 := by
    intro φ hφ
    have hφu : IsTest univ φ := ⟨hφ.contDiff, hφ.compact, subset_univ _⟩
    have h := hVq.divergence_free (fun _ => 1) ⟨0, LipschitzWith.const 1⟩ φ hφu
    simp only [one_mul] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h]
    intro x hx
    have : ∇ φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hc => hx (hφ.support hc)), map_zero]
    rw [this, inner_zero_right]
  obtain ⟨u, p, hu, h10, hmean⟩ := exists_solution e₁ hν f hVH
  have hrep := Replacement.proof e₁ 1 ν one_pos hν f f.continuous.continuousOn V u (∇ V) q p hVH
    hqm hdiv hu h10
  have hp0 : (∫ x in S, p x) 0 = -1 := by
    rw [hmean]
    have hi : Integrable (∇ V) (volume.restrict S) := hVH.gradMemLp.integrable one_le_two
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hi
    change ∫ x in S, ∇ V x 0 = (∫ x in S, ∇ V x) 0 at h
    rw [← h]
    simp only [gradient_apply_zero]
    refine integral_partial_square (hVq.contDiff.of_le (by exact_mod_cast le_top))
      (fun y hy => hVq.eq_one _ fun i => ?_) fun y hy => ?_
    · fin_cases i
      · show |1 / 2 - (0 : ℝ)| ≤ 1 / 2
        norm_num
      · show |y - (0 : ℝ)| ≤ 1 / 2
        rw [sub_zero, abs_le]
        exact ⟨hy.1.le, hy.2.le⟩
    · refine image_eq_zero_of_notMem_tsupport fun hc => ?_
      have h := hVq.support hc 0
      change |3 / 2 - (0 : ℝ)| < 3 / 2 at h
      norm_num at h
  obtain ⟨hpos, hE, hone⟩ := one_le_responseForm_mul e₁ hν f hu (σ := -1) (by norm_num) hp0
  have hcost : ∀ x, 0 ≤ costDensity ν f (∇ V) q x := fun x => by
    have := inv_nonneg.mpr hν.le
    unfold costDensity
    positivity
  have hint : Integrable (costDensity ν f (∇ V) q) (volume.restrict S) := by
    by_contra h
    rw [integral_undef h] at hrep
    linarith
  have hle : ENNReal.ofReal (ν * ∫ x in S, ‖p x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ V) q x) := by
    refine (ENNReal.ofReal_le_ofReal hrep).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hcost)]
    exact setLIntegral_le_lintegral _ _
  refine le_trans ?_ (mul_le_mul_right hle _)
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hone

end PlanarASD
