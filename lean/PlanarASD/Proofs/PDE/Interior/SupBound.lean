module

public import PlanarASD.Proofs.PDE.Resolvent.Equation
public import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import PlanarASD.Proofs.PDE.Resolvent.Truncation

/-! # The supremum of a solution with zero boundary values

Tool for `InteriorHolder.Stmt` (§12.1). If
`-∇·((νI + ψJ)∇w) = g` in `U`, `w ∈ H¹₀(U)` and `|g| ≤ K`, then `|w| ≤ C K |U| / ν` with an absolute
constant. The proof tests with `(w - k)⁺` and iterates over the levels `k` (Stampacchia); the stream
does not enter, because `Jξ · ξ = 0`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Interior

open Resolvent

variable {U : Set Plane} {ν K : ℝ} {ψ : Plane → ℝ}

/-- `‖w‖_{L²} ≤ C ‖∇w‖_{L¹}` in `H¹₀(U)`. -/
theorem eLpNorm_le_grad_one {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r)
    (hU : volume U ≠ ⊤) : eLpNorm w 2 (volume.restrict U) ≤
      sobolevConst * eLpNorm r 1 (volume.restrict U) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have t1 := tendsto_eLpNorm_of_sub (fun n => memLp_of_isTest (hφ n) 2 _) hw.memLp h1
  have c : volume U ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU
  have t2 : Tendsto (fun n => sobolevConst * (eLpNorm (fun x => ∇ (φ n) x - r x) 2
      (volume.restrict U) * volume U ^ (1 / 2 : ℝ) + eLpNorm r 1 (volume.restrict U))) atTop
      (𝓝 (sobolevConst * (0 * volume U ^ (1 / 2 : ℝ) + eLpNorm r 1 (volume.restrict U)))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.mul_const h2 (Or.inr c)).add_const _)
      (Or.inr (by simp))
  rw [zero_mul, zero_add] at t2
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => ?_
  have hm := (continuous_gradient (hφ n).contDiff).aestronglyMeasurable (μ := volume)
  calc eLpNorm (φ n) 2 (volume.restrict U) ≤ eLpNorm (φ n) 2 volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ sobolevConst * eLpNorm (∇ (φ n)) 1 volume := eLpNorm_le_sobolev (hφ n)
    _ = sobolevConst * eLpNorm (∇ (φ n)) 1 (volume.restrict U) := by
      rw [eLpNorm_restrict_eq_of_support_subset hm fun x hx => ?_]
      by_contra h
      exact hx (gradient_eq_zero (hφ n) h)
    _ ≤ _ := by
      gcongr
      have e : ∇ (φ n) = (fun x => ∇ (φ n) x - r x) + r := by ext x : 1; simp
      conv_lhs => rw [e]
      refine (eLpNorm_add_le le_rfl).trans ?_
      gcongr
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (p := 1) (q := 2)
        (by simp) (hm.restrict.sub hw.gradMemLp.aestronglyMeasurable)
      refine this.trans (le_of_eq ?_)
      rw [Measure.restrict_apply_univ]
      norm_num
      rfl

/-- The Cauchy-Schwarz inequality for a function that vanishes outside `A`. -/
private theorem sq_integral_norm_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    [IsFiniteMeasure μ] {f : Plane → E} (hf : MemLp f 2 μ) {A : Set Plane} (hA : MeasurableSet A)
    (h0 : ∀ x ∉ A, f x = 0) : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ μ.real A * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have m1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const 1).indicator hA
  have h := abs_real_inner_le_norm (m1.toLp _) (hf.norm.toLp _)
  rw [inner_toLp_eq m1 hf.norm] at h
  have e1 : ∫ x, ⟪A.indicator (fun _ => (1 : ℝ)) x, ‖f x‖⟫ ∂μ = ∫ x, ‖f x‖ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, h0 x hx]
  rw [e1] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm_sq m1,
    toReal_eLpNorm_sq hf.norm] at h2
  have e2 : ∫ x, ‖A.indicator (fun _ => (1 : ℝ)) x‖ ^ 2 ∂μ = μ.real A := by
    have : (fun x => ‖A.indicator (fun _ => (1 : ℝ)) x‖ ^ 2) = A.indicator fun _ => (1 : ℝ) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [this, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [e2] at h2
  simpa only [norm_norm] using h2

/-- The estimate on one level. -/
private theorem level_bound (hU : volume U ≠ ⊤) (hν : 0 < ν) (hK : 0 ≤ K) {g w : Plane → ℝ}
    {p : Plane → Plane} (hwm : Measurable w) (hg : MemLp g 2 (volume.restrict U))
    (hgK : ∀ᵐ x ∂volume.restrict U, g x ≤ K) (hw : IsH10 U w p)
    (h : ∀ η r, IsH10 U η r → ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, g x * η x)
    {k : ℝ} (hk : 0 ≤ k) : ∫ x in U, max (w x - k) 0 ≤
      sobolevConst ^ 2 * K / ν * (volume.restrict U).real {x | k < w x} ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hη := isH10_sub_posPart hw hk
  have hA : MeasurableSet {x | k < w x} := measurableSet_lt measurable_const hwm
  set a := (volume.restrict U).real {x | k < w x} with ha
  set r : Plane → Plane := fun x => (if k < w x then (1 : ℝ) else 0) • p x with hr
  set I := ∫ x in U, max (w x - k) 0 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => le_max_right _ _
  have h1 : I ^ 2 ≤ a * ∫ x in U, max (w x - k) 0 ^ 2 := by
    have := sq_integral_norm_le hη.memLp hA fun x hx => max_eq_right (by
      have hx : ¬ k < w x := hx
      linarith)
    simpa only [Real.norm_of_nonneg (le_max_right _ (0 : ℝ))] using this
  have h2 : (∫ x in U, ‖r x‖) ^ 2 ≤ a * ∫ x in U, ‖r x‖ ^ 2 :=
    sq_integral_norm_le hη.gradMemLp hA fun x hx => by
      have hx : ¬ k < w x := hx
      simp [hr, hx]
  have h3 : ∫ x in U, max (w x - k) 0 ^ 2 ≤ sobolevConst ^ 2 * (∫ x in U, ‖r x‖) ^ 2 := by
    have m1 := hη.gradMemLp.mono_exponent (p := 1) (by simp)
    have := ENNReal.toReal_mono (by finiteness [m1.ne]) (eLpNorm_le_grad_one hη hU)
    have := pow_le_pow_left₀ ENNReal.toReal_nonneg this 2
    rw [toReal_eLpNorm_sq hη.memLp, ENNReal.toReal_mul, mul_pow, ENNReal.coe_toReal,
      eLpNorm_one_eq_lintegral_enorm m1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm m1.aestronglyMeasurable] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have h4 : ν * ∫ x in U, ‖r x‖ ^ 2 ≤ K * I := by
    have e := h _ _ hη
    have e1 : ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ν * ∫ x in U, ‖r x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hr]
      split_ifs
      · rw [one_smul, inner_flux_self]
      · simp
    rw [← e1, e, hI, ← integral_const_mul]
    refine integral_mono_ae (integrable_mul_of_memLp hg hη.memLp)
      ((hη.memLp.integrable (by simp)).const_mul K) ?_
    filter_upwards [hgK] with x hx
    exact mul_le_mul_of_nonneg_right hx (le_max_right _ _)
  have ha0 : 0 ≤ a := measureReal_nonneg
  have h5 : I * I ≤ I * (sobolevConst ^ 2 * K / ν * a ^ 2) := by
    calc I * I = I ^ 2 := by ring
      _ ≤ a * (sobolevConst ^ 2 * (a * (ν⁻¹ * (K * I)))) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) ha0)
        refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ ha0))
          (by positivity)
        rwa [← div_eq_inv_mul, le_div_iff₀' hν]
      _ = _ := by ring
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left h5 h0

/-- An upper bound for a solution in `H¹₀(U)`. -/
theorem ae_le_of_source (hU : volume U ≠ ⊤) (hν : 0 < ν) (hK : 0 ≤ K) {g w : Plane → ℝ}
    {p : Plane → Plane} (hg : MemLp g 2 (volume.restrict U))
    (hgK : ∀ᵐ x ∂volume.restrict U, g x ≤ K) (hw : IsH10 U w p)
    (h : ∀ η r, IsH10 U η r → ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, g x * η x) :
    ∀ᵐ x ∂volume.restrict U, w x ≤ 8 * sobolevConst ^ 2 * (volume U).toReal * K / ν := by
  -- a measurable representative
  obtain ⟨w', hw'm, hae⟩ := hw.memLp.aestronglyMeasurable.aemeasurable
  have hw' := isH10_congr hw hae (EventuallyEq.refl _ _)
  suffices H : ∀ᵐ x ∂volume.restrict U,
      w' x ≤ 8 * sobolevConst ^ 2 * (volume U).toReal * K / ν by
    filter_upwards [H, hae] with x h1 h2
    rwa [h2]
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  set A := (volume U).toReal with hA
  set M := sobolevConst ^ 2 * K / ν with hM
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  let a (k : ℝ) : ℝ := (volume.restrict U).real {x | k < w' x}
  have key (d : ℝ) (hd : 8 * M * A < d) : ∀ᵐ x ∂volume.restrict U, w' x ≤ d := by
    have hd0 : 0 < d := lt_of_le_of_lt (by positivity) hd
    have it (j : ℕ) : a (d * (1 - (1 / 2) ^ j)) ≤ A * (1 / 4) ^ j := by
      induction j with
      | zero =>
        simp only [pow_zero, mul_one]
        refine (measureReal_mono (Set.subset_univ _)).trans (le_of_eq ?_)
        rw [Measure.real, Measure.restrict_apply_univ]
      | succ j ih =>
        have hk : 0 ≤ d * (1 - (1 / 2) ^ j) :=
          mul_nonneg hd0.le (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
        have hl := level_bound hU hν hK hw'm hg hgK hw' h hk
        have hmark := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict U)
          (f := fun x => max (w' x - d * (1 - (1 / 2) ^ j)) 0)
          (ae_of_all _ fun x => le_max_right _ _)
          ((isH10_sub_posPart hw' hk).memLp.integrable (by simp)) (d * (1 / 2) ^ (j + 1))
        have hsub : a (d * (1 - (1 / 2) ^ (j + 1))) ≤ (volume.restrict U).real
            {x | d * (1 / 2) ^ (j + 1) ≤ max (w' x - d * (1 - (1 / 2) ^ j)) 0} := by
          refine measureReal_mono fun x hx => ?_
          have hx : d * (1 - (1 / 2) ^ (j + 1)) < w' x := hx
          refine Set.mem_ofPred_eq ▸ le_max_of_le_left ?_
          have : d * (1 / 2) ^ j = 2 * (d * (1 / 2) ^ (j + 1)) := by ring
          linarith
        have hq : 0 < d * (1 / 2 : ℝ) ^ (j + 1) := by positivity
        have h1 : d * (1 / 2) ^ (j + 1) * a (d * (1 - (1 / 2) ^ (j + 1))) ≤
            M * (A * (1 / 4) ^ j) ^ 2 := by
          refine (mul_le_mul_of_nonneg_left hsub hq.le).trans (hmark.trans (hl.trans ?_))
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg ih 2) hM0
        have h2 : M * (A * (1 / 4) ^ j) ^ 2 ≤ d * (1 / 2) ^ (j + 1) * (A * (1 / 4) ^ (j + 1)) := by
          have e1 : (1 / 4 : ℝ) ^ j = (1 / 2) ^ j * (1 / 2) ^ j := by
            rw [← mul_pow]; norm_num
          have hq1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hq0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
          rw [pow_succ (1 / 2 : ℝ) j, pow_succ (1 / 4 : ℝ) j, e1]
          generalize (1 / 2 : ℝ) ^ j = q at hq0 hq1
          have h3 : 8 * M * A * q ≤ d := (mul_le_of_le_one_right (by positivity) hq1).trans hd.le
          have h4 : 0 ≤ A * q ^ 3 / 8 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h3 h4]
        exact le_of_mul_le_mul_left (h1.trans h2) hq
    have h0 : a d = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have t : Tendsto (fun j : ℕ => A * (1 / 4 : ℝ) ^ j) atTop (𝓝 (A * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A
      rw [mul_zero] at t
      refine ge_of_tendsto' t fun j => (measureReal_mono fun x hx => ?_).trans (it j)
      refine lt_of_le_of_lt (mul_le_of_le_one_right hd0.le (sub_le_self _ (by positivity))) hx
    have h1 := (measureReal_eq_zero_iff (by finiteness)).1 h0
    rw [ae_iff]
    simpa only [not_le] using h1
  have e : 8 * sobolevConst ^ 2 * A * K / ν = 8 * M * A := by rw [hM]; ring
  rw [e]
  have := ae_all_iff.2 fun n : ℕ => key (8 * M * A + 1 / ((n : ℝ) + 1)) (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  filter_upwards [this] with x hx
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (8 * M * A)
  rw [add_zero] at t
  exact ge_of_tendsto' t hx

/-- The bound for `|w|`. -/
theorem ae_abs_le_of_source (hU : volume U ≠ ⊤) (hν : 0 < ν) (hK : 0 ≤ K) {g w : Plane → ℝ}
    {p : Plane → Plane} (hg : MemLp g 2 (volume.restrict U))
    (hgK : ∀ᵐ x ∂volume.restrict U, |g x| ≤ K) (hw : IsH10 U w p)
    (h : ∀ η r, IsH10 U η r → ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, g x * η x) :
    ∀ᵐ x ∂volume.restrict U, |w x| ≤ 8 * sobolevConst ^ 2 * (volume U).toReal * K / ν := by
  have h1 := ae_le_of_source hU hν hK hg (hgK.mono fun x hx => (le_abs_self _).trans hx) hw h
  have h2 := ae_le_of_source (ψ := ψ) hU hν hK hg.neg
    (hgK.mono fun x hx => (neg_le_abs _).trans hx) (isH10_neg hw) fun η r hη => by
      simp only [flux_neg, inner_neg_left, Pi.neg_apply, neg_mul, integral_neg]
      rw [h η r hη]
  filter_upwards [h1, h2] with x a b
  exact abs_le.2 ⟨by linarith, a⟩

end PlanarASD.Interior
