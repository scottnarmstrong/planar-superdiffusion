module

public import PlanarASD.Proofs.PDE.Resolvent.Basic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # Poincaré, Ladyzhenskaya and Nash inequalities in `H¹₀(U)`

Tools for §12.1. All three inequalities come from the Gagliardo-Nirenberg-Sobolev inequality
`‖φ‖_{L²} ≤ C ‖∇φ‖_{L¹}` of Mathlib, applied to `φ` and to `φ²`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

variable {U : Set Plane}

/-- The constant of the Sobolev inequality `W^{1,1} ⊂ L²` in the plane. -/
@[expose] noncomputable def sobolevConst : ℝ≥0 :=
  eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2

theorem eLpNorm_le_sobolev {φ : Plane → ℝ} (hφ : IsTest U φ) :
    eLpNorm φ 2 volume ≤ sobolevConst * eLpNorm (∇ φ) 1 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure Plane) (hφ.contDiff.of_le (by simp))
    hφ.compact (p := 2) (by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast NNReal.HolderConjugate.two_two)
  refine h.trans (le_of_eq ?_)
  rw [sobolevConst]
  congr 1
  refine eLpNorm_congr_norm_ae ?_ ?_ (ae_of_all _ fun x => (norm_gradient φ x).symm)
  · exact (hφ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
  · exact (continuous_gradient hφ.contDiff).aestronglyMeasurable

theorem gradient_eq_zero {φ : Plane → ℝ} (hφ : IsTest U φ) {x : Plane} (hx : x ∉ U) :
    ∇ φ x = 0 := by
  ext i
  rw [gradient_apply]
  exact isTest_eq_zero (isTest_partial hφ _) hx

/-- Convergence in `L²` gives convergence of the norms. -/
theorem tendsto_eLpNorm_of_sub {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {f : ℕ → Plane → E} {f' : Plane → E} (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm f' 2 μ)) := by
  have t := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f' hf').2 h).enorm
  simpa only [Lp.enorm_toLp] using t

/-- The Poincaré inequality for test functions, in a set of finite measure. -/
private theorem poincare_isTest {φ : Plane → ℝ} (hφ : IsTest U φ) :
    eLpNorm φ 2 (volume.restrict U) ≤
      sobolevConst * volume U ^ (1 / 2 : ℝ) * eLpNorm (∇ φ) 2 (volume.restrict U) := by
  have hm := (continuous_gradient hφ.contDiff).aestronglyMeasurable (μ := volume)
  have h1 : eLpNorm (∇ φ) 1 volume = eLpNorm (∇ φ) 1 (volume.restrict U) := by
    refine (eLpNorm_restrict_eq_of_support_subset hm fun x hx => ?_).symm
    by_contra h
    exact hx (gradient_eq_zero hφ h)
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (p := 1) (q := 2)
    (by simp) hm.restrict
  calc eLpNorm φ 2 (volume.restrict U) ≤ eLpNorm φ 2 volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ sobolevConst * eLpNorm (∇ φ) 1 volume := eLpNorm_le_sobolev hφ
    _ ≤ sobolevConst * (eLpNorm (∇ φ) 2 (volume.restrict U) * volume U ^ (1 / 2 : ℝ)) := by
      rw [h1]
      gcongr
      refine h2.trans (le_of_eq ?_)
      rw [Measure.restrict_apply_univ]
      norm_num
    _ = _ := by ring

/-- The Poincaré inequality in `H¹₀(U)`, for a set `U` of finite measure. -/
theorem poincare {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p)
    (hf : volume U ≠ ⊤) : eLpNorm u 2 (volume.restrict U) ≤
      sobolevConst * volume U ^ (1 / 2 : ℝ) * eLpNorm p 2 (volume.restrict U) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  have t1 := tendsto_eLpNorm_of_sub (fun n => memLp_of_isTest (hφ n) 2 _) hu.memLp h1
  have t2 := tendsto_eLpNorm_of_sub (fun n => memLp_gradient_of_isTest (hφ n) 2 _) hu.gradMemLp h2
  refine le_of_tendsto_of_tendsto' t1 (ENNReal.Tendsto.const_mul t2 (Or.inr ?_))
    fun n => poincare_isTest (hφ n)
  exact ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)

theorem sq_eLpNorm_two {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane} {f : Plane → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by simp) hf
  simpa using this

/-- Ladyzhenskaya's inequality for test functions. -/
private theorem ladyzhenskaya_isTest {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫⁻ x in U, ‖φ x‖ₑ ^ 4 ≤ (2 * sobolevConst * (eLpNorm φ 2 (volume.restrict U) *
      eLpNorm (∇ φ) 2 (volume.restrict U))) ^ 2 := by
  have hc := hφ.contDiff.continuous
  have hφ2 : IsTest U (fun x => φ x * φ x) := isTest_mul hφ hφ.contDiff
  have h1 := eLpNorm_le_sobolev hφ2
  have hg x : ∇ (fun x => φ x * φ x) x = (2 * φ x) • ∇ φ x := by
    rw [gradient_mul hφ.contDiff hφ.contDiff, ← add_smul]; ring_nf
  have h2 : eLpNorm (∇ fun x => φ x * φ x) 1 volume ≤ 2 * (eLpNorm φ 2 (volume.restrict U) *
      eLpNorm (∇ φ) 2 (volume.restrict U)) := by
    rw [eLpNorm_one_eq_lintegral_enorm (continuous_gradient hφ2.contDiff).aestronglyMeasurable]
    calc ∫⁻ x, ‖∇ (fun x => φ x * φ x) x‖ₑ = ∫⁻ x in U, ‖∇ (fun x => φ x * φ x) x‖ₑ := by
          refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
          by_contra h
          exact hx (by simp [hg, isTest_eq_zero hφ h])
      _ = ∫⁻ x in U, 2 * ((fun x => ‖φ x‖ₑ) * fun x => ‖∇ φ x‖ₑ) x := by
          refine lintegral_congr fun x => ?_
          rw [hg, enorm_smul, enorm_mul, mul_assoc]
          simp [Real.enorm_eq_ofReal]
      _ = 2 * ∫⁻ x in U, ((fun x => ‖φ x‖ₑ) * fun x => ‖∇ φ x‖ₑ) x :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ _ := by
          gcongr
          refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            hc.enorm.aemeasurable
            (continuous_gradient hφ.contDiff).enorm.aemeasurable).trans (le_of_eq ?_)
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hc.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
              (continuous_gradient hφ.contDiff).aestronglyMeasurable]
          simp
  calc ∫⁻ x in U, ‖φ x‖ₑ ^ 4 ≤ ∫⁻ x, ‖φ x‖ₑ ^ 4 := setLIntegral_le_lintegral _ _
    _ = eLpNorm (fun x => φ x * φ x) 2 volume ^ 2 := by
      rw [sq_eLpNorm_two hφ2.contDiff.continuous.aestronglyMeasurable]
      refine lintegral_congr fun x => ?_
      rw [enorm_mul]; ring
    _ ≤ _ := by
      refine pow_le_pow_left₀ zero_le (h1.trans ?_) 2
      calc _ ≤ (sobolevConst : ℝ≥0∞) * (2 * _) := by gcongr
        _ = _ := by ring

/-- Ladyzhenskaya's inequality `‖u‖_{L⁴}² ≤ C ‖u‖_{L²} ‖∇u‖_{L²}` in `H¹₀(U)`. -/
theorem ladyzhenskaya {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) :
    ∫⁻ x in U, ‖u x‖ₑ ^ 4 ≤ (2 * sobolevConst * (eLpNorm u 2 (volume.restrict U) *
      eLpNorm p 2 (volume.restrict U))) ^ 2 := by
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  obtain ⟨ns, hns, hae⟩ := exists_subseq_tendsto_ae h1
  have t1 := (tendsto_eLpNorm_of_sub (fun n => memLp_of_isTest (hφ n) 2 _) hu.memLp h1).comp
    hns.tendsto_atTop
  have t2 := (tendsto_eLpNorm_of_sub (fun n => memLp_gradient_of_isTest (hφ n) 2 _) hu.gradMemLp
    h2).comp hns.tendsto_atTop
  have t3 := ENNReal.Tendsto.pow (n := 2) (ENNReal.Tendsto.const_mul (a := 2 * sobolevConst)
    (ENNReal.Tendsto.mul t1 (Or.inr hu.gradMemLp.ne) t2 (Or.inr hu.memLp.ne))
    (Or.inr (by finiteness)))
  calc ∫⁻ x in U, ‖u x‖ₑ ^ 4 = ∫⁻ x in U, liminf (fun n => ‖φ (ns n) x‖ₑ ^ 4) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        exact ((ENNReal.continuous_pow 4).continuousAt.tendsto.comp hx.enorm).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x in U, ‖φ (ns n) x‖ₑ ^ 4) atTop :=
        lintegral_liminf_le' fun n => ((hφ _).contDiff.continuous.enorm.measurable.pow_const
      4).aemeasurable
    _ ≤ liminf _ atTop := liminf_le_liminf (Eventually.of_forall fun n => ladyzhenskaya_isTest
        (hφ (ns n)))
    _ = _ := t3.liminf_eq

/-- The square of the `L²` norm as an integral. -/
theorem toReal_eLpNorm_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane} {f : Plane → E}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) μ := hf.aestronglyMeasurable.norm.pow 2
  rw [← ENNReal.toReal_pow, sq_eLpNorm_two hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) hm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The Poincaré inequality with integrals. -/
theorem poincare_integral {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p)
    (hf : volume U ≠ ⊤) :
    ∫ x in U, u x ^ 2 ≤ sobolevConst ^ 2 * (volume U).toReal * ∫ x in U, ‖p x‖ ^ 2 := by
  have h := ENNReal.toReal_mono (by finiteness [hu.gradMemLp.ne]) (poincare hu hf)
  have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  rw [toReal_eLpNorm_sq hu.memLp, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_pow,
    toReal_eLpNorm_sq hu.gradMemLp, mul_pow, ← ENNReal.toReal_rpow, ← Real.rpow_mul_natCast
      ENNReal.toReal_nonneg] at h2
  simpa using h2

/-- Nash's inequality in the plane, §12.1, for `H¹₀` of any set. -/
theorem nash_inequality : ∃ C : ℝ, 0 < C ∧ ∀ (U : Set Plane) (u : Plane → ℝ)
    (p : Plane → Plane), IsH10 U u p → IntegrableOn u U →
    (∫ x in U, u x ^ 2) ^ 2 ≤ C * (∫ x in U, |u x|) ^ 2 * ∫ x in U, ‖p x‖ ^ 2 := by
  refine ⟨4 * sobolevConst ^ 2 + 1, by positivity, fun U u p hu hi => ?_⟩
  have hL := ladyzhenskaya hu
  have h2 := hu.memLp
  have h2' := hu.gradMemLp
  set a := eLpNorm u 2 (volume.restrict U) with ha
  set b := eLpNorm p 2 (volume.restrict U) with hb
  set I := ∫⁻ x in U, ‖u x‖ₑ with hI
  have hIf : I ≠ ⊤ := hi.hasFiniteIntegral.ne
  have hm := h2.aestronglyMeasurable.enorm
  -- Hölder's inequality between `L¹` and `L⁴`
  have key : (a ^ 2) ^ 3 ≤ I ^ 2 * (2 * sobolevConst * (a * b)) ^ 2 := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U) (p := 3 / 2) (q := 3)
      (Real.holderConjugate_iff.2 (by norm_num)) (hm.pow_const (2 / 3 : ℝ))
      (hm.pow_const (4 / 3 : ℝ))
    have e1 : a ^ 2 = ∫⁻ x in U,
        ((fun x => ‖u x‖ₑ ^ (2 / 3 : ℝ)) * fun x => ‖u x‖ₑ ^ (4 / 3 : ℝ)) x := by
      rw [ha, sq_eLpNorm_two h2.aestronglyMeasurable]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_natCast]
      norm_num
    rw [← e1] at h
    simp only [← ENNReal.rpow_mul] at h
    have e2 (x : Plane) : ‖u x‖ₑ ^ (4 / 3 * 3 : ℝ) = ‖u x‖ₑ ^ 4 := by
      rw [← ENNReal.rpow_natCast]; norm_num
    have e3 (x : Plane) : ‖u x‖ₑ ^ (2 / 3 * (3 / 2) : ℝ) = ‖u x‖ₑ := by norm_num
    simp only [e2, e3] at h
    calc (a ^ 2) ^ 3 ≤ (I ^ (1 / (3 / 2) : ℝ) * (∫⁻ x in U, ‖u x‖ₑ ^ 4) ^ (1 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ zero_le h 3
      _ = I ^ 2 * ∫⁻ x in U, ‖u x‖ₑ ^ 4 := by
          rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
          norm_num
      _ ≤ _ := by gcongr
  have keyR := ENNReal.toReal_mono (by finiteness [h2.ne, h2'.ne]) key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
    at keyR
  have i1 : ∫ x in U, u x ^ 2 = a.toReal ^ 2 := by simpa using (toReal_eLpNorm_sq h2).symm
  have i2 : ∫ x in U, ‖p x‖ ^ 2 = b.toReal ^ 2 := (toReal_eLpNorm_sq h2').symm
  have i3 : ∫ x in U, |u x| = I.toReal := by
    simpa using integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable
  rw [i1, i2, i3]
  rcases (ENNReal.toReal_nonneg (a := a)).eq_or_lt with h0 | h0
  · rw [← h0]; simp; positivity
  · have h3 : a.toReal ^ 2 * (a.toReal ^ 2) ^ 2 ≤
        a.toReal ^ 2 * (4 * sobolevConst ^ 2 * I.toReal ^ 2 * b.toReal ^ 2) := by
      nlinarith [keyR]
    refine (le_of_mul_le_mul_left h3 (by positivity)).trans ?_
    gcongr
    linarith

end PlanarASD.Resolvent
