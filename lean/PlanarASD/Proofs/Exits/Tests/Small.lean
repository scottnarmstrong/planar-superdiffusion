module

public import PlanarASD.Proofs.Exits.Tests.Basic
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.PDE.Spaces.Skew
public import PlanarASD.Proofs.Exits.AssemblyDensity
import PlanarASD.Proofs.PDE.Spaces.Rot
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! `TestsSmall.Stmt`: Lemma 13.6 for the mesh squares of side `l < r^{1-2ζ}`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.ExitTests

theorem norm_le_two_mul {v : Plane} {a : ℝ} (h : ∀ i, |v i| ≤ a) : ‖v‖ ≤ 2 * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  nlinarith [sq_nonneg a]

/-- `L²`-orthogonality of the rotated gradient of a test function to all gradients. -/
theorem integral_rot_gradient_test {U : Set Plane} {V φ : Plane → ℝ} (hV : IsTest U V)
    (hφ : IsTest univ φ) (c : ℝ) : ∫ x, ⟪c • rot (∇ V x), ∇ φ x⟫ = 0 := by
  have h := hφ.isH10.integral_inner_rot (hV.isH1 univ (subset_univ _))
  rw [setIntegral_univ] at h
  simp only [real_inner_smul_left, integral_const_mul, h, mul_zero]

/-- `T_l ≤ r^{-γ} l²`, so `l² / T_l ≥ r^γ`. -/
theorem rpow_le_div_relaxTime {γ α r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
    r ^ γ ≤ l ^ 2 / relaxTime γ α r l := by
  have h1 : 0 < relaxTime γ α r l := by
    unfold relaxTime unitTime
    exact mul_pos (pow_pos hl 2) (lt_min (Real.rpow_pos_of_pos hr _)
      (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hl _)))
  have h2 : relaxTime γ α r l ≤ l ^ 2 * r ^ (-γ) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg l)
  rw [le_div_iff₀ h1]
  refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [Real.rpow_neg hr.le, mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne',
    mul_one]

/-- The fixed function `V₁` of the proof of Lemma 13.6. -/
private theorem exists_fixed : ∃ V₁ : Plane → ℝ, IsTest (openSquare 0 1) V₁ ∧
    (∀ x, V₁ x ∈ Icc (0 : ℝ) 1) ∧ 0 < ∫ x, V₁ x := by
  let f : ContDiffBump (0 : Plane) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, fun x => ⟨f.nonneg, f.le_one⟩,
    f.integral_pos⟩
  intro x hx
  rw [f.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hx
  intro i
  rw [PiLp.zero_apply, sub_zero, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans_lt (hx.trans_lt (show (1 / 4 : ℝ) < 1 / 2 by norm_num))

/-- The pair on one small square, for a stream that oscillates little on it. -/
private theorem small_square {γ α ξ r ν l o A : ℝ} {f : Plane → ℝ}
    {V₁ : Plane → ℝ} (hV₁ : IsTest (openSquare 0 1) V₁) (h01 : ∀ x, V₁ x ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (hl : 0 < l) (hν : 0 < ν) (c : Plane)
    (hosc : ∀ x ∈ openSquare c l, |f x - f c| ≤ o) (hA : ν + ν⁻¹ * o ^ 2 ≤ A)
    (hcost : A * ∫ y, ‖∇ V₁ y‖ ^ 2 ≤ r ^ (-ξ) * r ^ γ) (hint : r ^ ξ ≤ ∫ y, V₁ y) :
    ∃ (V : Plane → ℝ) (q : Plane → Plane), IsTest (openSquare c l) V ∧ Measurable q ∧
      (∃ C : ℝ, ∀ x, ‖q x‖ ≤ C) ∧ tsupport q ⊆ openSquare c l ∧
      (∀ φ : Plane → ℝ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0) ∧
      (∀ x, V x ∈ Icc (0 : ℝ) 1) ∧ r ^ ξ * l ^ 2 ≤ ∫ x in openSquare c l, V x ∧
      ∫ x in openSquare c l, costDensity ν f (∇ V) q x ≤
        r ^ (-ξ) * (l ^ 2 / relaxTime γ α r l) := by
  set V : Plane → ℝ := fun x => V₁ (l⁻¹ • (-c + x)) with hVdef
  have hV : IsTest (openSquare c l) V := by
    have := isTest_rescale hV₁ c hl
    rwa [one_mul] at this
  set q : Plane → Plane := fun x => f c • rot (∇ V x) with hq
  have hqc : Continuous q :=
    (Spaces.continuous_rot.comp hV.continuous_gradient).const_smul (f c)
  have hqs : tsupport q ⊆ openSquare c l := by
    refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans hV.support)
    intro h0
    refine hx ?_
    simp only [hq, gradient, h0, map_zero]
    rw [← Spaces.rotL_apply, map_zero, smul_zero]
  have hqcs : HasCompactSupport q := by
    refine hV.compact.of_isClosed_subset (isClosed_tsupport q) ?_
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport V)
    by_contra h0
    refine hx ?_
    have : ∇ V x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ h0, map_zero]
    simp only [hq, this]
    rw [← Spaces.rotL_apply, map_zero, smul_zero]
  refine ⟨V, q, hV, hqc.measurable, hqc.bounded_above_of_compact_support hqcs, hqs,
    fun φ hφ => integral_rot_gradient_test hV hφ (f c), fun x => h01 _, ?_, ?_⟩
  · have e : ∫ x in openSquare c l, V x = l ^ 2 * ∫ y, V₁ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hV.support h)]
      exact integral_rescale V₁ c hl
    rw [e, mul_comm (l ^ 2)]
    exact mul_le_mul_of_nonneg_right hint (sq_nonneg l)
  · have hgrad : ∀ x, ‖∇ V x‖ ^ 2 = (l⁻¹) ^ 2 * ‖∇ V₁ (l⁻¹ • (-c + x))‖ ^ 2 := by
      intro x
      rw [hVdef, gradient_rescale (hV₁.contDiff.differentiable (by simp)) c l x, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
    have hi : IntegrableOn (fun x => ‖∇ V x‖ ^ 2) (openSquare c l) :=
      ((hV.memLp_gradient 2 _).integrable_norm_pow two_ne_zero)
    have htot : ∫ x, ‖∇ V x‖ ^ 2 = ∫ y, ‖∇ V₁ y‖ ^ 2 := by
      simp only [hgrad]
      rw [integral_const_mul, integral_rescale (fun y => ‖∇ V₁ y‖ ^ 2) c hl, ← mul_assoc,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hl.ne'), one_mul]
    have hsq : ∫ x in openSquare c l, ‖∇ V x‖ ^ 2 ≤ ∫ y, ‖∇ V₁ y‖ ^ 2 := by
      rw [← htot]
      refine setIntegral_le_integral ?_ (Eventually.of_forall fun x => sq_nonneg _)
      exact (hV.memLp_gradient 2 volume).integrable_norm_pow two_ne_zero
    have hA0 : 0 ≤ A := le_trans (by positivity) hA
    have hpt : ∀ x ∈ openSquare c l, costDensity ν f (∇ V) q x ≤ A * ‖∇ V x‖ ^ 2 := by
      intro x hx
      have e : q x - f x • rot (∇ V x) = (f c - f x) • rot (∇ V x) := by
        rw [sub_smul]
      have h1 : (f c - f x) ^ 2 ≤ o ^ 2 := by
        rw [sq_le_sq, abs_sub_comm]
        exact (hosc x hx).trans (le_abs_self o)
      rw [costDensity, e, norm_smul, Spaces.norm_rot, mul_pow, Real.norm_eq_abs, sq_abs]
      calc ν * ‖∇ V x‖ ^ 2 + ν⁻¹ * ((f c - f x) ^ 2 * ‖∇ V x‖ ^ 2)
          ≤ ν * ‖∇ V x‖ ^ 2 + ν⁻¹ * (o ^ 2 * ‖∇ V x‖ ^ 2) := by gcongr
        _ = (ν + ν⁻¹ * o ^ 2) * ‖∇ V x‖ ^ 2 := by ring
        _ ≤ A * ‖∇ V x‖ ^ 2 := by gcongr
    have hm : ∫ x in openSquare c l, costDensity ν f (∇ V) q x ≤
        ∫ x in openSquare c l, A * ‖∇ V x‖ ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hi.const_mul A) ?_
      · exact add_nonneg (mul_nonneg hν.le (sq_nonneg _))
          (mul_nonneg (inv_nonneg.2 hν.le) (sq_nonneg _))
      · filter_upwards [ae_restrict_mem (Spaces.isOpen_openSquare c l).measurableSet] with x hx
        exact hpt x hx
    refine hm.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hsq hA0).trans (hcost.trans ?_)
    exact mul_le_mul_of_nonneg_left (rpow_le_div_relaxTime hr hl) (Real.rpow_nonneg hr.le _)

end PlanarASD.ExitTests

namespace PlanarASD

open PlanarASD.ExitTests

/-- **Lemma 13.6**, the squares of side `l < r^{1-2ζ}`. -/
theorem TestsSmall.proof : TestsSmall.Stmt := by
  intro φ μ _ hφ hμ γ hγ α _ _ ξ N ζ hξ _ hN hζ hζ'
  have hζξ : ζ < ξ / 10 := hζ'.trans_le (min_le_left _ _)
  have hζγ : ζ < γ / 2 := hζ'.trans_le (min_le_right _ _)
  have hγ0 : 0 < γ := hγ.1
  have hγ1 : γ < 1 := hγ.2
  have hζ2 : ζ < 1 / 2 := by linarith
  set b := min ζ (min (γ / 2) (1 - γ)) with hb
  have hb0 : 0 < b := lt_min hζ (lt_min (half_pos hγ0) (by linarith))
  have hbζ : b ≤ ζ := min_le_left _ _
  have hbγ : b ≤ γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbγ' : b ≤ 1 - γ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, C, hc, hH⟩ := StreamHolder.proof φ μ hφ hμ b hb0
  obtain ⟨V₁, hV₁, h01, hV₁pos⟩ := exists_fixed
  set D := ∫ y, ‖∇ V₁ y‖ ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun y => sq_nonneg _
  have h2ζ : 0 < 2 * ζ := by linarith
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧
      81 * max C 1 * Real.exp (-(c * r ^ (-(2 * ζ)))) ≤ r ^ (N + 4) ∧
      7 * D * r ^ (ξ - 8 * ζ) ≤ 1 ∧ 1 * r ^ ξ ≤ ∫ y, V₁ y := by
    refine Eventually.and ?_ ((eventually_exp_le hc h2ζ _ _).and
      ((eventually_mul_rpow_le (by linarith) _ one_pos).and
        (eventually_mul_rpow_le hξ 1 hV₁pos)))
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
  obtain ⟨r₁, hr₁, hr⟩ := exists_threshold ev
  refine ⟨r₁, hr₁, ?_⟩
  intro Ω _ P _ ψ hψ r hrt hrr ν hν
  have hr0 : 0 < r := IsTriadic.pos hrt
  obtain ⟨hr1, hexp, hcost, hint⟩ := hr r hr0 hrr
  rw [one_mul] at hint
  set R : ℝ := (r ^ 2)⁻¹ with hR
  have hR1 : 1 ≤ R := (one_le_inv₀ (pow_pos hr0 2)).2 (pow_le_one₀ hr0.le hr1)
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  -- the Hölder events on the unit balls
  have key := fun m : Fin 2 → ℤ => hH (γ - ζ) γ (by linarith) (by linarith) (by linarith) Ω P ψ hψ
    (meshCentre 1 m) 2 two_pos
  choose M hMm hM hMe using key
  set bad : Set Ω := {ω | ¬ ∀ m : Fin 2 → ℤ, ∀ x ∈ Metric.closedBall (meshCentre 1 m) 2,
    ∀ y ∈ Metric.closedBall (meshCentre 1 m) 2,
      |ψ ω x - ψ ω y| ≤ M m ω * 2 ^ (γ - (γ - ζ)) * ‖x - y‖ ^ (γ - ζ)} with hbad
  have hbad0 : P bad = 0 := by
    have := ae_all_iff.2 hM
    exact ae_iff.1 this
  set box := meshBox (R + 1) 1 with hbox
  set B : Set Ω := toMeasurable P bad ∪ ⋃ m ∈ box, {ω | r ^ (-ζ) < M m ω} with hBdef
  have hBm : MeasurableSet B := (measurableSet_toMeasurable _ _).union
    (box.measurableSet_biUnion fun m _ => measurableSet_lt measurable_const (hMm m))
  refine ⟨B, hBm, ?_, fun ω hω => ?_⟩
  · set p := max C 1 * Real.exp (-(c * r ^ (-(2 * ζ)))) with hp
    have hp0 : 0 ≤ p := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (Real.exp_pos _).le
    have htail : ∀ m, P {ω | r ^ (-ζ) < M m ω} ≤ ENNReal.ofReal p := by
      intro m
      set t := r ^ (-ζ) with ht
      have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
      have ht2 : t ^ 2 = r ^ (-(2 * ζ)) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        push_cast
        ring
      have hsub : {ω | t < M m ω} ⊆ {ω | ENNReal.ofReal (Real.exp (c * t ^ 2)) ≤
          ENNReal.ofReal (Real.exp (c * M m ω ^ 2))} := by
        intro ω (h : t < M m ω)
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 h.le 2) hc.le
      have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (c * M m ω ^ 2)) :=
        (((hMm m).pow_const 2).const_mul c).exp.ennreal_ofReal
      have hmar := mul_meas_ge_le_lintegral₀ (μ := P) hmeas.aemeasurable
        (ENNReal.ofReal (Real.exp (c * t ^ 2)))
      have hA : ENNReal.ofReal (Real.exp (c * t ^ 2)) * P {ω | t < M m ω} ≤
          ENNReal.ofReal (max C 1) :=
        (mul_le_mul_right (measure_mono hsub) _).trans
          (hmar.trans ((hMe m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      have hep : ENNReal.ofReal (Real.exp (c * t ^ 2)) * ENNReal.ofReal p =
          ENNReal.ofReal (max C 1) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hp, ← ht2, mul_left_comm,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [← hep] at hA
      exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 hA
    have hcard : (box.card : ℝ) ≤ 81 * R ^ 2 := by
      refine (card_meshBox_le (by linarith) one_pos).trans ?_
      rw [div_one]
      have h1 : 2 * (R + 1) + 5 ≤ 9 * R := by linarith
      exact (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by ring)
    have hsum : P B ≤ ENNReal.ofReal (box.card * p) := by
      refine (measure_union_le _ _).trans ?_
      rw [measure_toMeasurable, hbad0, zero_add]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m _ => htail m).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    have hR2 : R ^ 2 * r ^ (N + 4) = r ^ N := by
      rw [Real.rpow_add hr0, hR, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    calc (box.card : ℝ) * p ≤ 81 * R ^ 2 * p := mul_le_mul_of_nonneg_right hcard hp0
      _ = R ^ 2 * (81 * max C 1 * Real.exp (-(c * r ^ (-(2 * ζ))))) := by rw [hp]; ring
      _ ≤ R ^ 2 * r ^ (N + 4) := mul_le_mul_of_nonneg_left hexp (sq_nonneg R)
      _ = r ^ N := hR2
  · intro l k hlt hl1 hlI hsub
    have hl0 : 0 < l := IsTriadic.pos hlt
    have hlr : l < r ^ (1 - 2 * ζ) := hlI
    set x₀ := meshCentre l k with hx₀
    have hx₀R : ∀ i, |x₀ i| ≤ R := by
      have hc : x₀ ∈ meshSquare l k := fun i => by
        rw [hx₀, sub_self, abs_zero]
        positivity
      intro i
      have := hsub hc i
      rw [PiLp.zero_apply, sub_zero] at this
      exact this.trans_eq (by ring)
    set m : Fin 2 → ℤ := fun i => ⌊x₀ i⌋ with hm
    have hmc : ∀ i, |x₀ i - meshCentre 1 m i| ≤ 1 / 2 := by
      intro i
      have h1 := Int.floor_le (x₀ i)
      have h2 := Int.lt_floor_add_one (x₀ i)
      change |x₀ i - 1 * ((m i : ℝ) + 1 / 2)| ≤ 1 / 2
      rw [abs_le, hm]
      constructor <;> simp only [] <;> linarith
    have hmbox : m ∈ box := by
      refine mem_meshBox one_pos fun y hy i => ?_
      have h1 : |y i - meshCentre 1 m i| ≤ 1 / 2 := hy i
      have h2 := abs_sub_le (y i) (meshCentre 1 m i) (x₀ i)
      rw [abs_sub_comm (meshCentre 1 m i)] at h2
      have h3 := abs_sub_abs_le_abs_sub (y i) (x₀ i)
      have h4 := hmc i
      have h5 := hx₀R i
      rw [PiLp.zero_apply, sub_zero]
      linarith
    have hωm : M m ω ≤ r ^ (-ζ) := by
      by_contra h
      exact hω (Or.inr (mem_biUnion hmbox (not_le.1 h)))
    have hωb : ω ∉ bad := fun h => hω (Or.inl (subset_toMeasurable _ _ h))
    have hω' := not_not.1 hωb m
    have hosc : ∀ x ∈ openSquare x₀ l, |ψ ω x - ψ ω x₀| ≤ 2 * r ^ (γ - 4 * ζ) := by
      intro x hx
      have hxx : ‖x - x₀‖ ≤ l := by
        refine (norm_le_two_mul (a := l / 2) fun i => ?_).trans_eq (by ring)
        rw [PiLp.sub_apply]
        exact (hx i).le
      have hcc : ‖x₀ - meshCentre 1 m‖ ≤ 1 := by
        refine (norm_le_two_mul (a := 1 / 2) fun i => ?_).trans_eq (by ring)
        rw [PiLp.sub_apply]
        exact hmc i
      have hx₀B : x₀ ∈ Metric.closedBall (meshCentre 1 m) 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith
      have hxB : x ∈ Metric.closedBall (meshCentre 1 m) 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub x x₀ (meshCentre 1 m)
        linarith
      have h := hω' x hxB x₀ hx₀B
      have h2 : (2 : ℝ) ^ (γ - (γ - ζ)) ≤ 2 := by
        rw [sub_sub_cancel]
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : ζ ≤ 1)).trans_eq ?_
        rw [Real.rpow_one]
      have h3 : ‖x - x₀‖ ^ (γ - ζ) ≤ r ^ (γ - 3 * ζ) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (hxx.trans hlr.le) (by linarith)).trans ?_
        rw [← Real.rpow_mul hr0.le]
        refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_
        nlinarith
      have hz : 0 ≤ r ^ (-ζ) := Real.rpow_nonneg hr0.le _
      calc |ψ ω x - ψ ω x₀| ≤ M m ω * 2 ^ (γ - (γ - ζ)) * ‖x - x₀‖ ^ (γ - ζ) := h
        _ ≤ r ^ (-ζ) * 2 * r ^ (γ - 3 * ζ) :=
            mul_le_mul (mul_le_mul hωm h2 (Real.rpow_nonneg zero_le_two _) hz) h3
              (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hz zero_le_two)
        _ = 2 * r ^ (γ - 4 * ζ) := by
            rw [mul_comm (r ^ (-ζ)), mul_assoc, ← Real.rpow_add hr0]
            ring_nf
    have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
    have hν0 : 0 < ν := hrγ.trans_le hν.1
    have hν3 : ν ≤ 3 * r ^ γ := by
      refine hν.2.le.trans ?_
      rw [Real.mul_rpow (by norm_num) hr0.le]
      refine mul_le_mul_of_nonneg_right ?_ hrγ.le
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1.le).trans_eq (Real.rpow_one _)
    set A := 7 * r ^ (γ - 8 * ζ) with hAdef
    have hA : ν + ν⁻¹ * (2 * r ^ (γ - 4 * ζ)) ^ 2 ≤ A := by
      have h1 : r ^ γ ≤ r ^ (γ - 8 * ζ) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      have h2 : ν⁻¹ ≤ (r ^ γ)⁻¹ := inv_anti₀ hrγ hν.1
      have h3 : (r ^ γ)⁻¹ * (2 * r ^ (γ - 4 * ζ)) ^ 2 = 4 * r ^ (γ - 8 * ζ) := by
        have e : (r ^ (γ - 4 * ζ)) ^ 2 = r ^ γ * r ^ (γ - 8 * ζ) := by
          rw [sq, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
          ring_nf
        rw [mul_pow, e]
        field_simp
        ring
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (2 * r ^ (γ - 4 * ζ)))
      rw [h3] at h4
      rw [hAdef]
      linarith
    have hcost' : A * D ≤ r ^ (-ξ) * r ^ γ := by
      have e : r ^ (γ - 8 * ζ) = r ^ (ξ - 8 * ζ) * (r ^ (-ξ) * r ^ γ) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
        ring_nf
      have h0 : 0 ≤ r ^ (-ξ) * r ^ γ := mul_nonneg (Real.rpow_nonneg hr0.le _) hrγ.le
      calc A * D = 7 * D * r ^ (ξ - 8 * ζ) * (r ^ (-ξ) * r ^ γ) := by rw [hAdef, e]; ring
        _ ≤ 1 * (r ^ (-ξ) * r ^ γ) := mul_le_mul_of_nonneg_right hcost h0
        _ = r ^ (-ξ) * r ^ γ := one_mul _
    exact small_square (γ := γ) (α := α) hV₁ h01 hr0 hl0 hν0 x₀ hosc hA
      hcost' hint

end PlanarASD
