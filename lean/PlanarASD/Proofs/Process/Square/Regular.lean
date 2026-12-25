module

public import PlanarASD.Proofs.Process.Square.Basics

/-! # Laplace transform and smoothing of the evolution in a square

Proofs of `EvolutionResolvent.Stmt` and `EvolutionSmoothing.Stmt` (§12.1). -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace PlanarASD

open SquareSemi

/-- The resolvent is the Laplace transform of the semigroup (§12.1, proof of Lemma 12.8). -/
theorem EvolutionResolvent.proof : EvolutionResolvent.Stmt := by
  intro ν lam l ψ f g w u z hν hlam hψ hf hg hu hw
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  obtain ⟨p, hu⟩ := hu
  set F := hf.toLp f
  set G := hg.toLp g
  set α : PositiveShift := ⟨lam, hlam⟩
  have hint := (semigroup h).integrableOn_laplaceIntegrand hlam F
  have e : ∀ t ∈ Ioi (0 : ℝ), ⟪G, (semigroup h).laplaceIntegrand lam F t⟫ =
      Real.exp (-lam * t) * ∫ x in openSquare z l, g x * u t x := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [StronglyContinuousContractionSemigroup.laplaceIntegrand_apply, real_inner_smul_right]
    exact congrArg _ (inner_HU hg.coeFn_toLp (evolution_eq_orbit h hf hu ht0.le).symm)
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun (hint.const_inner (𝕜 := ℝ) G) e measurableSet_Ioi
  · have hwe : w =ᵐ[volume.restrict (openSquare z l)] res h α F := res_of_solution h α hf hw
    have hres : ∫ t in Ioi (0 : ℝ), (semigroup h).laplaceIntegrand lam F t = res h α F := by
      rw [← resolvent_semigroup]
      rfl
    rw [← inner_HU hg.coeFn_toLp hwe.symm, ← hres, ← integral_inner hint G]
    exact setIntegral_congr_fun measurableSet_Ioi e

/-- Smoothing in time by the energy method. -/
theorem EvolutionSmoothing.proof : EvolutionSmoothing.Stmt := by
  intro ν l m ψ f u z hν hψ hm hf hu t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  have hs' : Stream (openSquare z l) ψ (max m 0) := by
    refine ⟨le_max_right _ _, hs.meas, ?_⟩
    filter_upwards [ae_restrict_mem (Spaces.isOpen_openSquare z l).measurableSet] with x hx
    exact (hm x hx).trans (le_max_left _ _)
  set h := setting_square hν hs'
  obtain ⟨p, hu⟩ := hu
  set F := hf.toLp f with hF
  obtain ⟨g', hg', hbd⟩ := smoothing h F ht
  set g : HU (openSquare z l) := g' - orbit h F t with hg
  have hut := evolution_eq_orbit h hf hu ht.le
  refine ⟨g, Lp.memLp _, ?_, ?_⟩
  · have hm' : (orbit h F t, Γ h g') ∈ V (openSquare z l) := by
      rw [← hg']
      exact res_mem h one' g'
    refine ⟨Γ h g', (mem_V.1 hm').congr_ae hut.symm (ae_eq_refl _), fun φ hφ => ?_⟩
    have e := R_eqn h g' (test_mem_V hφ)
    rw [hg'] at e
    have e' : form ν h.stream (Γ h g') (testGrad hφ) = ⟪g, testFun hφ⟫ := by
      rw [hg, inner_sub_left]
      linear_combination e
    rw [zero_mul, zero_add, integral_flux h.stream (ae_eq_refl _) (coeFn_testGrad hφ), e',
      inner_HU (ae_eq_refl _) (coeFn_testFun hφ)]
  · rcases eq_empty_or_nonempty (openSquare z l) with hE | ⟨x, hx⟩
    · have h0 : ∀ φ : Plane → ℝ, eLpNorm φ 2 (volume.restrict (openSquare z l)) = 0 := by
        intro φ
        rw [hE, Measure.restrict_empty, eLpNorm_measure_zero]
      rw [h0]
      exact zero_le
    · have hm0 : max m 0 = m := max_eq_left ((abs_nonneg _).trans (hm x hx))
      have hbd' : ‖orbit h F t - g'‖ ≤ (1 + m / ν) / t * ‖F‖ :=
        hbd.trans (le_of_eq (by rw [hm0]))
      have e1 : eLpNorm g 2 (volume.restrict (openSquare z l)) = ‖orbit h F t - g'‖ₑ := by
        rw [← Lp.enorm_def, hg, ← enorm_neg, neg_sub]
      have e2 : eLpNorm f 2 (volume.restrict (openSquare z l)) = ‖F‖ₑ := by
        rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp]
      rw [e1, e2, ← ofReal_norm, ← ofReal_norm]
      have hc : 0 ≤ (1 + m / ν) / t := by
        have : 0 ≤ m := (abs_nonneg _).trans (hm x hx)
        positivity
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal hbd'

end PlanarASD
