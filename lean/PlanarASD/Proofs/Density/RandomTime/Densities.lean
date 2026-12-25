module

public import PlanarASD.Defs.RandomTime
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Process.DensityMeasurable

/-! # The density at a random time

Measurability, the law and the mass of `timeDensity` (§12.3), and one measurable function for
the densities of almost all streams (Proposition 12.4). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

variable {P : Kernel Plane Path} {p : ℝ → Plane → Plane → ℝ} {θ : Measure ℝ≥0}

theorem measurable_eval_time : Measurable fun q : ℝ≥0 × Path => q.2 q.1 := by
  have h : Continuous fun q : ℝ≥0 × Path => q.2 q.1 :=
    continuous_eval.comp (continuous_snd.prodMk continuous_fst)
  exact h.measurable

/-- The density with the value zero at the time zero is measurable. -/
theorem measurable_density (hp : IsTransitionDensity P p) :
    Measurable fun q : ℝ≥0 × Plane × Plane =>
      if 0 < q.1 then ENNReal.ofReal (p q.1 q.2.1 q.2.2) else 0 := by
  have h1 : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane))).indicator
      fun q : ℝ × Plane × Plane => p q.1 q.2.1 q.2.2) := by
    have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane))) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    classical
    rw [← piecewise_eq_indicator]
    exact hp.continuousOn.measurable_piecewise continuousOn_const hm
  have h2 : Measurable fun q : ℝ≥0 × Plane × Plane => ((q.1 : ℝ), q.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  convert (h1.comp h2).ennreal_ofReal using 1
  funext q
  by_cases h : 0 < q.1
  · have h' : ((q.1 : ℝ), q.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane)) :=
      ⟨NNReal.coe_pos.2 h, mem_univ _⟩
    rw [ite_eq_left h, Function.comp_apply, indicator_of_mem h']
  · have h' : ((q.1 : ℝ), q.2) ∉ Ioi (0 : ℝ) ×ˢ (univ : Set (Plane × Plane)) :=
      fun h2 => h (NNReal.coe_pos.1 h2.1)
    rw [ite_eq_right h, Function.comp_apply, indicator_of_notMem h', ENNReal.ofReal_zero]

theorem ae_pos (hθ : θ {0} = 0) : ∀ᵐ t ∂θ, 0 < t := by
  have h1 : ∀ᵐ s ∂θ, s ∉ ({0} : Set ℝ≥0) := measure_eq_zero_iff_ae_notMem.1 hθ
  filter_upwards [h1] with s hs
  exact pos_iff_ne_zero.2 hs

theorem timeDensity_eq (hθ : θ {0} = 0) (p : ℝ → Plane → Plane → ℝ) (x y : Plane) :
    timeDensity p θ x y = ∫⁻ t : ℝ≥0, (if 0 < t then ENNReal.ofReal (p t x y) else 0) ∂θ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  rw [ite_eq_left ht]

theorem measurable_timeDensity [SFinite θ] (hp : IsTransitionDensity P p) (hθ : θ {0} = 0) :
    Measurable fun q : Plane × Plane => timeDensity p θ q.1 q.2 := by
  simp only [timeDensity_eq hθ]
  exact Measurable.lintegral_prod_left' (measurable_density hp)

/-- The law of the particle at a random time, §12.3. -/
theorem lintegral_mul_timeDensity [SFinite θ] (hp : IsTransitionDensity P p) (hθ : θ {0} = 0)
    (x : Plane) {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y * timeDensity p θ x y = ∫⁻ t : ℝ≥0, ∫⁻ X, G (X t) ∂(P x) ∂θ := by
  simp only [timeDensity_eq hθ]
  have hm := measurable_density hp
  have h1 : ∀ y, G y * ∫⁻ t : ℝ≥0, (if 0 < t then ENNReal.ofReal (p t x y) else 0) ∂θ =
      ∫⁻ t : ℝ≥0, G y * (if 0 < t then ENNReal.ofReal (p t x y) else 0) ∂θ := fun y =>
    (lintegral_const_mul _ (hm.comp ((measurable_id (α := ℝ≥0)).prodMk
      (measurable_const (a := (x, y)))))).symm
  simp only [h1]
  have hm2 : Measurable fun q : Plane × ℝ≥0 =>
      G q.1 * (if 0 < q.2 then ENNReal.ofReal (p q.2 x q.1) else 0) :=
    (hG.comp measurable_fst).mul (hm.comp (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst)))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  simp only [ite_eq_left ht]
  have hmt : Measurable fun y => ENNReal.ofReal (p t x y) := by
    have : Measurable fun y => (if 0 < t then ENNReal.ofReal (p t x y) else 0) :=
      hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simpa only [ite_eq_left ht] using this
  rw [← lintegral_map hG (ContinuousMap.measurable_eval t), hp.law t ht x,
    lintegral_withDensity_eq_lintegral_mul _ hmt hG]
  exact lintegral_congr fun y => mul_comm _ _

theorem lintegral_timeDensity [IsMarkovKernel P] [IsProbabilityMeasure θ]
    (hp : IsTransitionDensity P p) (hθ : θ {0} = 0) (x : Plane) :
    ∫⁻ y, timeDensity p θ x y = 1 := by
  have h := lintegral_mul_timeDensity hp hθ x (G := fun _ => 1) measurable_const
  simpa using h

theorem setLIntegral_timeDensity [SFinite θ] (hp : IsTransitionDensity P p) (hθ : θ {0} = 0)
    (x : Plane) {B : Set Plane} (hB : MeasurableSet B) :
    ∫⁻ y in B, timeDensity p θ x y = ∫⁻ t : ℝ≥0, P x {X | X t ∈ B} ∂θ := by
  have h := lintegral_mul_timeDensity hp hθ x (G := B.indicator 1) (measurable_one.indicator hB)
  rw [← lintegral_indicator hB]
  convert h using 1
  · refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B <;> simp [hy]
  · refine lintegral_congr fun t => ?_
    exact (lintegral_indicator_one (ContinuousMap.measurable_eval t hB)).symm

/-- The transition density is unique. -/
theorem density_unique {p' : ℝ → Plane → Plane → ℝ} (hp : IsTransitionDensity P p)
    (hp' : IsTransitionDensity P p') {t : ℝ} (ht : 0 < t) (x y : Plane) :
    p t x y = p' t x y := by
  have h1 : Continuous fun y => p t x y := by
    have := hp.continuousOn.comp_continuous (f := fun y : Plane => (t, x, y)) (by fun_prop)
      fun y => ⟨ht, mem_univ _⟩
    exact this
  have h2 : Continuous fun y => p' t x y := by
    have := hp'.continuousOn.comp_continuous (f := fun y : Plane => (t, x, y)) (by fun_prop)
      fun y => ⟨ht, mem_univ _⟩
    exact this
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  have h3 := (hp.law _ ht' x).symm.trans (hp'.law _ ht' x)
  rw [Real.coe_toNNReal t ht.le] at h3
  have h4 : (fun y => ENNReal.ofReal (p t x y)) =ᵐ[volume] fun y => ENNReal.ofReal (p' t x y) :=
    (withDensity_eq_iff_of_sigmaFinite h1.measurable.ennreal_ofReal.aemeasurable
      h2.measurable.ennreal_ofReal.aemeasurable).1 h3
  have h5 : (fun y => p t x y) =ᵐ[volume] fun y => p' t x y := by
    filter_upwards [h4] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (hp.nonneg t ht x y) (hp'.nonneg t ht x y)).1 hy
  exact congrFun ((h1.ae_eq_iff_eq volume h2).1 h5) y

theorem timeDensity_congr {p' : ℝ → Plane → Plane → ℝ} (hp : IsTransitionDensity P p)
    (hp' : IsTransitionDensity P p') (hθ : θ {0} = 0) (x y : Plane) :
    timeDensity p θ x y = timeDensity p' θ x y := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  rw [density_unique hp hp' (NNReal.coe_pos.2 ht)]

/-- One measurable function for the densities of all streams at a random time. -/
theorem exists_streamDensity {ν : ℝ} (hν : 0 < ν) [SFinite θ] (hθ : θ {0} = 0) :
    ∃ g : C(Plane, ℝ) × Plane × Plane → ℝ≥0∞, Measurable g ∧
      ∀ (ψ : C(Plane, ℝ)) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ), IsSublinear ψ →
        IsDiffusion ν ψ P → IsTransitionDensity P p →
          ∀ x y, timeDensity p θ x y = g (ψ, x, y) := by
  obtain ⟨Q, hQ⟩ := StreamKernelExists.proof ν hν
  obtain ⟨q, hq, hqd⟩ := DensityMeasurable.proof ν Q hν hQ
  refine ⟨fun a => ∫⁻ t : ℝ≥0, ENNReal.ofReal (q (a.1, t, a.2.1, a.2.2)) ∂θ, ?_,
    fun ψ P p hψ hP hp x y => ?_⟩
  · refine Measurable.lintegral_prod_left'
      (f := fun b : ℝ≥0 × C(Plane, ℝ) × Plane × Plane =>
        ENNReal.ofReal (q (b.2.1, b.1, b.2.2.1, b.2.2.2))) (hq.comp ?_).ennreal_ofReal
    fun_prop
  · have h1 := hqd ψ hψ
    rw [← DiffusionUnique.proof ν ψ _ _ hν ψ.continuous hP (hQ.isDiffusion ψ hψ)] at h1
    exact timeDensity_congr hp h1 hθ x y

end PlanarASD.RandomTime
