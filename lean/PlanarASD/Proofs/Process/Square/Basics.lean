module

public import PlanarASD.Proofs.Process.Square.Setting

/-! # Existence, uniqueness, energy identity and continuity of the evolution in a square

Proofs of `EvolutionExists.Stmt`, `EvolutionUnique.Stmt`, `EvolutionEnergy.Stmt`,
`EvolutionContinuous.Stmt` (§12.1). -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarASD

open SquareSemi

/-- The evolution in a square exists, §12.1. -/
theorem EvolutionExists.proof : EvolutionExists.Stmt := by
  intro ν l ψ f z hν hψ _ hf
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  obtain ⟨u, p, hu, -⟩ := exists_evolution (setting_square hν hs) hf
  exact ⟨u, p, hu⟩

/-- The evolution in a square is unique, §12.1. -/
theorem EvolutionUnique.proof : EvolutionUnique.Stmt := by
  intro ν l ψ f u v z hν hψ hf hu hv t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  obtain ⟨p, hu⟩ := hu
  obtain ⟨q, hv⟩ := hv
  exact (evolution_eq_orbit (setting_square hν hs) hf hu ht).trans
    (evolution_eq_orbit (setting_square hν hs) hf hv ht).symm

/-- The energy identity (12.1), §12.1. -/
theorem EvolutionEnergy.proof : EvolutionEnergy.Stmt := by
  intro ν l ψ f u p z hν hψ hf hu t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  set F := hf.toLp f with hF
  have hut : eLpNorm (u t) 2 (volume.restrict (openSquare z l)) = ‖orbit h F t‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (evolution_eq_orbit h hf hu ht)]
  have hf' : eLpNorm f 2 (volume.restrict (openSquare z l)) = ‖F‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hp : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      eLpNorm (p s) 2 (volume.restrict (openSquare z l)) = ‖gradOrbit h F s‖ₑ := by
    filter_upwards [hu.isH10, ae_restrict_mem measurableSet_Ioi] with s hH hs'
    have hs0 : 0 < s := hs'
    have h1 : IsH10 (openSquare z l) (orbit h F s) (p s) :=
      hH.congr_ae (evolution_eq_orbit h hf hu hs0.le) (ae_eq_refl _)
    have h2 := h1.toIsH1.grad_unique h.isOpen (mem_V.1 (orbit_mem_V h F hs0)).toIsH1
    rw [Lp.enorm_def, eLpNorm_congr_ae h2]
  obtain ⟨hi, he⟩ := integrableOn_sq_grad h F ht
  have hint : ∫⁻ s in Ioc 0 t, eLpNorm (p s) 2 (volume.restrict (openSquare z l)) ^ 2 =
      ENNReal.ofReal (∫ s in Ioc 0 t, ‖gradOrbit h F s‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hp] with s hs'
    rw [hs', ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h0 : 0 ≤ ∫ s in Ioc 0 t, ‖gradOrbit h F s‖ ^ 2 := integral_nonneg fun s => sq_nonneg _
  have h2ν : (0 : ℝ) ≤ 2 * ν := by positivity
  rw [hut, hf', hint, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul h2ν,
    ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg h2ν h0), he]

/-- `u ∈ C([0,∞); L²(Λ))`, §12.1. -/
theorem EvolutionContinuous.proof : EvolutionContinuous.Stmt := by
  intro ν l ψ f u z hν hψ hf hu t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  set F := hf.toLp f with hF
  obtain ⟨p, hu⟩ := hu
  have key : ∀ s, 0 ≤ s → eLpNorm (fun x => u s x - u t x) 2 (volume.restrict (openSquare z l)) =
      ‖orbit h F s - orbit h F t‖ₑ := by
    intro s hs'
    rw [Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [evolution_eq_orbit h hf hu hs', evolution_eq_orbit h hf hu ht,
      Lp.coeFn_sub (orbit h F s) (orbit h F t)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  have hc : Tendsto (fun s => ‖orbit h F s - orbit h F t‖ₑ) (𝓝 t) (𝓝 0) := by
    have := (((continuous_orbit h F).sub (continuous_const (y := orbit h F t))).enorm).tendsto t
    simpa using this
  refine ⟨?_, fun ht0 => ?_⟩
  · refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact (key s (ht.trans hs')).symm
  · refine hc.congr' ?_
    filter_upwards [Ioi_mem_nhds ht0] with s hs'
    exact (key s (le_of_lt hs')).symm

end PlanarASD
