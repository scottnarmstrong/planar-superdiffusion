module

public import PlanarASD.Proofs.Process.Square.Smoothing
public import PlanarASD.Proofs.Process.Square.Version
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The orbit of the semigroup solves the equation

Tool for §12.1: `t ↦ 𝖳_t f` is in the solution class `IsEvolution`, and satisfies the energy
identity (12.1). -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarASD.SquareSemi

variable {U : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M) (F : HU U)

/-- `(1 - 𝓛_ν) 𝖳_t F`, for `t > 0`. -/
noncomputable def src (t : ℝ) : HU U :=
  if ht : 0 < t then (smoothing h F ht).choose else 0

theorem R_src {t : ℝ} (ht : 0 < t) : R h (src h F t) = orbit h F t := by
  rw [src, dite_eq_left ht]
  exact (smoothing h F ht).choose_spec.1

theorem R_injective {a b : HU U} (hab : R h a = R h b) : a = b := by
  refine sub_eq_zero.1 (eq_zero_of_res_eq_zero h (lam := one') ?_)
  rw [map_sub, sub_eq_zero]
  exact hab

theorem src_eq_orbit {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    src h F t = orbit h (src h F s) (t - s) := by
  refine R_injective h ?_
  rw [R_src h F (hs.trans_le hst), ← orbit_R, R_src h F hs,
    orbit_orbit h F hs.le (sub_nonneg.2 hst), sub_add_cancel]

theorem continuousOn_src : ContinuousOn (src h F) (Ioi 0) := by
  intro t ht
  have h2 : 0 < t / 2 := half_pos ht
  have e : src h F =ᶠ[𝓝 t] fun s => orbit h (src h F (t / 2)) (s - t / 2) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    exact src_eq_orbit h F h2 (le_of_lt hs)
  refine (ContinuousAt.congr ?_ e.symm).continuousWithinAt
  exact ((continuous_orbit h _).comp (continuous_id.sub continuous_const)).continuousAt

/-- `∂_t 𝖳_t F = 𝖳_t F - (1 - 𝓛_ν) 𝖳_t F`. -/
theorem hasDerivAt_orbit {t : ℝ} (ht : 0 < t) :
    HasDerivAt (orbit h F) (orbit h F t - src h F t) t := by
  have h2 : 0 < t / 2 := half_pos ht
  set g := src h F (t / 2) with hg
  have d := hasDerivAt_orbit_R h g (s := t - t / 2) (by linarith)
  have e : orbit h F =ᶠ[𝓝 t] fun s => orbit h (R h g) (s - t / 2) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    have hs' : t / 2 < s := hs
    rw [hg, R_src h F h2, orbit_orbit h F h2.le (by linarith), sub_add_cancel]
  have e2 : orbit h (R h g - g) (t - t / 2) = orbit h F t - src h F t := by
    rw [orbit_sub, ← src_eq_orbit h F h2 (half_le_self ht.le)]
    congr 1
    rw [hg, R_src h F h2, orbit_orbit h F h2.le (by linarith), sub_add_cancel]
  rw [e2] at d
  exact (d.comp_sub_const t (t / 2)).congr_of_eventuallyEq e

/-- `∇𝖳_t F`. -/
noncomputable def gradOrbit (t : ℝ) : KU U := Γ h (src h F t)

theorem continuousOn_gradOrbit : ContinuousOn (gradOrbit h F) (Ioi 0) :=
  (Γ h).continuous.comp_continuousOn (continuousOn_src h F)

theorem orbit_mem_V {t : ℝ} (ht : 0 < t) : (orbit h F t, gradOrbit h F t) ∈ V U := by
  have := res_mem h one' (src h F t)
  change (R h (src h F t), gradOrbit h F t) ∈ V U at this
  rwa [R_src h F ht] at this

theorem energy_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => -‖orbit h F s‖ ^ 2) (2 * ν * ‖gradOrbit h F t‖ ^ 2) t := by
  have d := (hasDerivAt_norm_sq (hasDerivAt_orbit h F ht)).neg
  have e : ⟪orbit h F t, orbit h F t - src h F t⟫ = -(ν * ‖gradOrbit h F t‖ ^ 2) := by
    rw [real_inner_comm, ← R_src h F ht, inner_gen, gradOrbit]
  rw [e] at d
  exact d.congr_deriv (by ring)

theorem integrableOn_sq_grad {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => ‖gradOrbit h F s‖ ^ 2) (Ioc 0 t) ∧
      ‖orbit h F t‖ ^ 2 + 2 * ν * ∫ s in Ioc 0 t, ‖gradOrbit h F s‖ ^ 2 = ‖F‖ ^ 2 := by
  have hc : ContinuousOn (fun s => -‖orbit h F s‖ ^ 2) (Icc 0 t) :=
    ((continuous_orbit h F).norm.pow 2).neg.continuousOn
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => -‖orbit h F s‖ ^ 2)
      (2 * ν * ‖gradOrbit h F s‖ ^ 2) s := fun s hs => energy_deriv h F hs.1
  have hν := h.pos
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun s _ => by positivity
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hi)
  rw [intervalIntegral.integral_of_le ht, integral_const_mul, orbit_zero] at e
  refine ⟨?_, by linarith⟩
  have := hi.const_mul (2 * ν)⁻¹
  refine this.congr (Eventually.of_forall fun s => ?_)
  change (2 * ν)⁻¹ * (2 * ν * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem memLp_gradOrbit (t : ℝ) : MemLp (gradOrbit h F) 2 (volume.restrict (Ioc 0 t)) := by
  have hm : AEStronglyMeasurable (gradOrbit h F) (volume.restrict (Ioc 0 t)) :=
    ((continuousOn_gradOrbit h F).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  rcases le_total 0 t with ht | ht
  · exact (integrableOn_sq_grad h F ht).1
  · rw [Ioc_eq_empty (not_lt.2 ht), Measure.restrict_empty]
    exact integrable_zero_measure

theorem inner_orbit_eqn {y : HU U × KU U} (hy : y ∈ V U) {t : ℝ} (ht : 0 ≤ t) :
    ⟪orbit h F t, y.1⟫ = ⟪F, y.1⟫ - ∫ s in Ioc 0 t, form ν h.stream (gradOrbit h F s) y.2 := by
  have hc : ContinuousOn (fun s => ⟪orbit h F s, y.1⟫) (Icc 0 t) :=
    ((continuous_orbit h F).inner continuous_const).continuousOn
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => ⟪orbit h F s, y.1⟫)
      (-form ν h.stream (gradOrbit h F s) y.2) s := by
    intro s hs
    have d := (hasDerivAt_orbit h F hs.1).inner ℝ (hasDerivAt_const s y.1)
    refine d.congr_deriv ?_
    rw [inner_zero_right, zero_add, gradOrbit, form_grad h _ hy, R_src h F hs.1, neg_neg]
  have hi : IntegrableOn (fun s => -form ν h.stream (gradOrbit h F s) y.2) (Ioc 0 t) := by
    have := (formL ν h.stream y.2).integrable_comp
      ((memLp_gradOrbit h F t).integrable one_le_two)
    refine this.neg.congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.neg_apply, formL_apply]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hi)
  rw [intervalIntegral.integral_of_le ht, integral_neg, orbit_zero] at e
  linarith

/-- The orbit of the semigroup is in the solution class of §12.1. -/
theorem exists_evolution {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃ (u : ℝ → Plane → ℝ) (p : ℝ → Plane → Plane), IsEvolution ν ψ U f u p ∧
      (∀ t, u t = ⇑(orbit h (hf.toLp f) t)) ∧
      ∀ t, 0 < t → p t =ᵐ[volume.restrict U] gradOrbit h (hf.toLp f) t := by
  set F := hf.toLp f with hF
  obtain ⟨p, hpm, hp⟩ := exists_version (gradOrbit h F) (continuousOn_gradOrbit h F)
  refine ⟨fun t => ⇑(orbit h F t), p, ?_, fun t => rfl, hp⟩
  have hnorm : ∀ t, 0 < t → eLpNorm (p t) 2 (volume.restrict U) = ‖gradOrbit h F t‖ₑ :=
    fun t ht => by rw [Lp.enorm_def, eLpNorm_congr_ae (hp t ht)]
  refine ⟨fun t _ => Lp.memLp _, hpm.aestronglyMeasurable, ?_, fun T => ?_, fun φ hφ t ht => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mem_V.1 (orbit_mem_V h F ht)).congr_ae (ae_eq_refl _) (hp t ht).symm
  · have e : ∫⁻ t in Ioc 0 T, eLpNorm (p t) 2 (volume.restrict U) ^ 2 =
        ∫⁻ t in Ioc 0 T, ‖‖gradOrbit h F t‖ ^ 2‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hnorm t ht.1, enorm_pow, enorm_norm]
    rw [e]
    exact ((memLp_gradOrbit h F T).integrable_norm_pow two_ne_zero).2
  · have e := inner_orbit_eqn h F (test_mem_V hφ) ht
    dsimp only at e ⊢
    rw [inner_HU (ae_eq_refl _) (coeFn_testFun hφ),
      inner_HU hf.coeFn_toLp (coeFn_testFun hφ)] at e
    rw [e]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    exact (integral_flux h.stream (hp s hs.1).symm (coeFn_testGrad hφ).symm.symm).symm

end PlanarASD.SquareSemi
