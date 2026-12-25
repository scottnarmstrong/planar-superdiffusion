module

public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Semicontinuity.Basic
import PlanarASD.Proofs.Closing.Close3

/-! # The norms on many annuli

Proofs of `AnnulusNormFacts.Stmt` (§6.6), `NormCount.Stmt` and `NormTail.Stmt` (Lemma 6.9). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

/-! ## The norm of one annulus -/

theorem measurable_holderNorm {β : ℝ} (hβ : 0 < β) (K : Set Plane) :
    Measurable fun f : C(Plane, ℝ) => holderNorm β K f := by
  have hev : ∀ x : Plane, Continuous fun f : C(Plane, ℝ) => f x := fun x => continuous_eval_const x
  have h1 : LowerSemicontinuous fun f : C(Plane, ℝ) => ⨆ x ∈ K, ‖f x‖ₑ :=
    lowerSemicontinuous_biSup fun x _ => (hev x).enorm.lowerSemicontinuous
  have h2 : LowerSemicontinuous fun f : C(Plane, ℝ) =>
      ⨆ x ∈ K, ⨆ y ∈ K, ‖f x - f y‖ₑ / edist x y ^ β := by
    refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_biSup fun y _ => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, enorm_zero, ENNReal.zero_div]
      exact lowerSemicontinuous_const
    · refine Continuous.lowerSemicontinuous ?_
      refine (ENNReal.continuous_div_const _ ?_).comp ((hev x).sub (hev y)).enorm
      simp [ENNReal.rpow_eq_zero_iff, hxy, hβ.not_gt]
  exact h1.measurable.add h2.measurable

theorem continuous_rebase (γ : ℝ) (z : Plane) (r : ℝ) : Continuous (rebase γ z r) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : C(Plane, ℝ) × Plane => r ^ (-γ) * (q.1 (z + r • q.2) - q.1 z)
  fun_prop

private theorem holderNorm_congr {β : ℝ} {K : Set Plane} {f g : Plane → ℝ}
    (h : ∀ x ∈ K, f x = g x) : holderNorm β K f = holderNorm β K g := by
  unfold holderNorm
  congr 1
  · exact biSup_congr fun x hx => by rw [h x hx]
  · exact biSup_congr fun x hx => biSup_congr fun y hy => by rw [h x hx, h y hy]

/-- The bounds that the norm contains. -/
private theorem le_of_holderNorm_le {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) {K : Set Plane}
    {f : Plane → ℝ} (h : holderNorm β K f ≤ ENNReal.ofReal M) {x : Plane} (hx : x ∈ K) :
    |f x| ≤ M ∧ ∀ y ∈ K, |f x - f y| ≤ M * ‖x - y‖ ^ β := by
  have h1 : ‖f x‖ₑ ≤ ENNReal.ofReal M :=
    (le_iSup₂_of_le (f := fun x (_ : x ∈ K) => ‖f x‖ₑ) x hx le_rfl).trans
      (le_self_add.trans h)
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at h1
    exact h1
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero]
    positivity
  have h2 : ‖f x - f y‖ₑ / edist x y ^ β ≤ ENNReal.ofReal M := by
    refine le_trans ?_ (le_add_self.trans h)
    exact le_iSup₂_of_le (f := fun x (_ : x ∈ K) => ⨆ y ∈ K, ‖f x - f y‖ₑ / edist x y ^ β) x hx
      (le_iSup₂_of_le (f := fun y (_ : y ∈ K) => ‖f x - f y‖ₑ / edist x y ^ β) y hy le_rfl)
  rw [ENNReal.div_le_iff (by simp [ENNReal.rpow_eq_zero_iff, hxy, hβ.not_gt])
    (ENNReal.rpow_ne_top_of_nonneg hβ.le (edist_ne_top x y)), edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le, ← ENNReal.ofReal_mul hM, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), dist_eq_norm] at h2
  exact h2

/-- **Step `u.Xj`**, §6.6. -/
theorem AnnulusNormFacts.proof : AnnulusNormFacts.Stmt := by
  intro γ j hγ
  have hr : (0 : ℝ) < 3 ^ j := by positivity
  have hr1 : (3 : ℝ) ^ (j - 1) = 3 ^ j * (1 / 3) := by
    rw [zpow_sub_one₀ (by norm_num)]
    norm_num
  refine ⟨(measurable_holderNorm (by linarith) _).comp (continuous_rebase γ 0 _).measurable,
    fun f g hfg => holderNorm_congr fun x hx => ?_, fun f M hM h x hx => ?_⟩
  · have h1 : (0 : Plane) + (3 : ℝ) ^ j • x ∈ annulus 0 ((3 : ℝ) ^ (j - 1)) ((3 : ℝ) ^ j) := by
      have h2 : ‖(3 : ℝ) ^ j • x‖ = 3 ^ j * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      have h3 := hx.1
      have h4 := hx.2
      rw [sub_zero] at h3 h4
      simp only [annulus, mem_ofPred_eq, zero_add, sub_zero, h2, hr1]
      exact ⟨mul_le_mul_of_nonneg_left h3 hr.le, mul_le_of_le_one_right hr.le h4⟩
    change _ * (f _ - f 0) = _ * (g _ - g 0)
    rw [hfg _ h1]
  · have hmem : ∀ x ∈ annulus 0 ((3 : ℝ) ^ (j - 1)) ((3 : ℝ) ^ j),
        ((3 : ℝ) ^ j)⁻¹ • x ∈ annulus 0 (1 / 3) 1 := by
      rintro x ⟨h1, h2⟩
      rw [sub_zero] at h1 h2
      simp only [annulus, mem_ofPred_eq, sub_zero]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, inv_mul_eq_div, le_div_iff₀ hr,
        div_le_one hr]
      exact ⟨by linarith, h2⟩
    have hrγ : (0 : ℝ) < ((3 : ℝ) ^ j) ^ γ := Real.rpow_pos_of_pos hr γ
    have hval : ∀ x : Plane, f x - f 0 =
        ((3 : ℝ) ^ j) ^ γ * rebase γ 0 ((3 : ℝ) ^ j) f (((3 : ℝ) ^ j)⁻¹ • x) := by
      intro x
      change _ = _ * (((3 : ℝ) ^ j) ^ (-γ) * (f (0 + (3 : ℝ) ^ j • ((3 : ℝ) ^ j)⁻¹ • x) - f 0))
      rw [smul_inv_smul₀ hr.ne', zero_add, Real.rpow_neg hr.le, mul_inv_cancel_left₀ hrγ.ne']
    obtain ⟨h1, h2⟩ := le_of_holderNorm_le (by linarith) hM h (hmem x hx)
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hval, abs_mul, abs_of_pos hrγ]
      exact mul_le_mul_of_nonneg_left h1 hrγ.le
    · have h3 := h2 _ (hmem y hy)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le] at h3
      rw [show f x - f y = (f x - f 0) - (f y - f 0) by ring, hval x, hval y, ← mul_sub, abs_mul,
        abs_of_pos hrγ, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hrγ.le

/-! ## The number of families -/

private theorem sum_exp_le_one (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, Real.exp (-(a : ℝ) ^ 2) ≤ 1 := by
  have h1 : ∑ a ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ a = 1 - (1 / 2) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by lia), ih, pow_succ]
      ring
  refine (Finset.sum_le_sum fun a ha => ?_).trans (h1.le.trans (by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) M]))
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.1 ha).1
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-(a : ℝ) ^ 2) ≤ Real.exp (a * (-1)) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-1) ^ a := Real.exp_nat_mul _ _
    _ ≤ (1 / 2) ^ a := pow_le_pow_left₀ (Real.exp_pos _).le h2 a

/-- **Lemma 6.9, number**. -/
theorem NormCount.proof : NormCount.Stmt := by
  classical
  intro ι _ V hV
  set S : Set (ι → ℕ) := {w | (∀ j, 1 ≤ w j) ∧ ∑ j, (w j : ℝ) ^ 2 ≤ V} with hS
  set T : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 ⌊V⌋₊ with hT
  have hST : S ⊆ T := by
    rintro w ⟨h1, h2⟩
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      ⟨h1 j, Nat.le_floor ?_⟩)
    have h3 : (1 : ℝ) ≤ w j := by exact_mod_cast h1 j
    have h4 := Finset.single_le_sum (fun i _ => sq_nonneg ((w i : ℝ))) (Finset.mem_univ j)
    nlinarith
  have hfin : S.Finite := T.finite_toSet.subset hST
  have hcard : ((hfin.toFinset.card : ℕ) : ℝ) ≤ Real.exp V := by
    calc ((hfin.toFinset.card : ℕ) : ℝ) = ∑ w ∈ hfin.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ hfin.toFinset, Real.exp V * ∏ j, Real.exp (-(w j : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have h2 := ((Set.Finite.mem_toFinset hfin).1 hw).2
          rw [← Real.exp_sum, ← Real.exp_add]
          refine Real.one_le_exp ?_
          simp only [Finset.sum_neg_distrib]
          linarith
      _ ≤ ∑ w ∈ T, Real.exp V * ∏ j, Real.exp (-(w j : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => hST ((Set.Finite.mem_toFinset
            hfin).1 hw)) fun w _ _ => by positivity
      _ = Real.exp V * ∏ _j : ι, ∑ a ∈ Finset.Icc 1 ⌊V⌋₊, Real.exp (-(a : ℝ) ^ 2) := by
          rw [Finset.prod_univ_sum, Finset.mul_sum]
      _ ≤ Real.exp V * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos V).le
          exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun _ _ => sum_exp_le_one _
      _ = Real.exp V := mul_one _
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-! ## The tail -/

private theorem annulusNorm_eq (γ : ℝ) (j : ℤ) (f : C(Plane, ℝ)) :
    annulusNorm γ j f = holderNorm (γ / 2) (annulus 0 (1 / 3) 1)
      (rebase γ 0 1 (rebase γ 0 ((3 : ℝ) ^ j) f)) := by
  refine holderNorm_congr fun x _ => ?_
  have h0 : rebase γ 0 ((3 : ℝ) ^ j) f 0 = 0 := by simp [rebase]
  change _ = (1 : ℝ) ^ (-γ) *
    (rebase γ 0 ((3 : ℝ) ^ j) f (0 + (1 : ℝ) • x) - rebase γ 0 ((3 : ℝ) ^ j) f 0)
  rw [h0, Real.one_rpow, one_smul, zero_add, sub_zero, one_mul]

/-- The norm on `K(1/3,1)` is bounded by the constant of a Hölder bound in the unit disk. -/
private theorem holderNorm_rebase_le {γ N : ℝ} (hγ : 0 < γ) {f : C(Plane, ℝ)}
    (h : ∀ x ∈ Metric.closedBall (0 : Plane) 1, ∀ y ∈ Metric.closedBall (0 : Plane) 1,
      |f x - f y| ≤ N * ‖x - y‖ ^ (γ / 2)) :
    holderNorm (γ / 2) (annulus 0 (1 / 3) 1) (rebase γ 0 1 f) ≤ 2 * ENNReal.ofReal N := by
  have hr : ∀ x : Plane, rebase γ 0 1 f x = f x - f 0 := fun x => by
    change (1 : ℝ) ^ (-γ) * (f (0 + (1 : ℝ) • x) - f 0) = _
    rw [Real.one_rpow, one_smul, zero_add, one_mul]
  have hb : ∀ x ∈ annulus 0 (1 / 3) 1, x ∈ Metric.closedBall (0 : Plane) 1 := fun x hx => by
    simpa using hx.2
  have hN : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (N * t) = ENNReal.ofReal N * ENNReal.ofReal t :=
    fun t ht => ENNReal.ofReal_mul' ht
  rw [two_mul]
  refine add_le_add (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_)
  · rw [hr, ← ofReal_norm]
    have h1 := h x (hb x hx) 0 (by simp)
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx.2
    rw [sub_zero] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [hN _ (by positivity)]
    refine mul_le_of_le_one_right' ?_
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one (norm_nonneg _) hx1 (by linarith)
  · refine ENNReal.div_le_of_le_mul ?_
    rw [hr, hr, sub_sub_sub_cancel_right, ← ofReal_norm, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ← hN _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h x (hb x hx) y (hb y hy))

/-- **Lemma 6.9, tail**. -/
theorem NormTail.proof : NormTail.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  set b₀ := min (a / 2) (1 - b) with hb₀
  have hb₀0 : 0 < b₀ := lt_min (by linarith) (by linarith)
  obtain ⟨c, C₀, hc, hhol⟩ := StreamHolder.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨q, hq, hprod⟩ := ProductAnnuli.proof φ μ hφ hμ b₀ hb₀0 1
  have hq0 : 0 < q := by linarith
  -- `D` bounds the moment, `c'` is the exponent
  set c' := c / (8 * q) with hc'
  have hc'0 : 0 < c' := by positivity
  set D : ℝ := max 1 (Real.exp (c / 4) * C₀) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨c', Real.log D / c' + 1, hc'0, by have := Real.log_nonneg hD1; positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ J v hv
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ < 1 := hγ.2.trans_lt hb
  have hbγ : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨by linarith [min_le_left (a / 2) (1 - b), hγ.1],
      by linarith [min_le_right (a / 2) (1 - b), hγ.2]⟩
  have hψm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  obtain ⟨N, hNm, hN, hNE⟩ := hhol (γ / 2) γ (by linarith [min_le_left (a / 2) (1 - b), hγ.1])
    (by linarith [min_le_left (a / 2) (1 - b), hγ.1]) hbγ.2 Ω P ψ hψ 0 1 one_pos
  -- the function of one annulus
  let g : ℝ≥0∞ → ℝ≥0∞ := fun X => ENNReal.ofReal (Real.exp (c' * ((1 + X) ^ 2).toReal))
  have hgm : Measurable g := by
    simp only [g]
    fun_prop
  let G : C(Plane, ℝ) → ℝ≥0∞ := fun f =>
    holderNorm (γ / 2) (annulus 0 (1 / 3) 1) (rebase γ 0 1 f)
  have hGm : Measurable G :=
    (measurable_holderNorm (by linarith) _).comp (continuous_rebase γ 0 1).measurable
  have hrm : ∀ j : ℤ, Measurable fun ω => rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) := fun j =>
    (continuous_rebase γ 0 _).measurable.comp hψm
  have hlaw : ∀ (j : ℤ) (h : C(Plane, ℝ) → ℝ≥0∞), Measurable h →
      ∫⁻ ω, h (rebase γ 0 ((3 : ℝ) ^ j) (ψ ω)) ∂P = ∫⁻ ω, h (ψ ω) ∂P := fun j h hh => by
    rw [← lintegral_map hh (hrm j), ← lintegral_map hh hψm,
      (StreamInvariance.proof φ μ hφ hμ γ ⟨hγ0, hγ1⟩ Ω P ψ hψ).1 0 j]
  have hGN : ∀ᵐ ω ∂P, G (ψ ω) ≤ 2 * ENNReal.ofReal (N ω) := by
    filter_upwards [hN] with ω hω
    exact holderNorm_rebase_le hγ0 fun x hx y hy => by simpa using hω x hx y hy
  -- almost surely the norms are finite
  have hfin : ∀ᵐ ω ∂P, ∀ j ∈ J, annulusNorm γ j (ψ ω) < ∞ := by
    refine (Finset.eventually_all J).2 fun j _ => ?_
    have h1 : ∀ᵐ f ∂(P.map ψ), G f < ∞ := by
      refine (ae_map_iff hψm.aemeasurable (measurableSet_lt hGm measurable_const)).2 ?_
      filter_upwards [hGN] with ω hω
      exact hω.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
    rw [← (StreamInvariance.proof φ μ hφ hμ γ ⟨hγ0, hγ1⟩ Ω P ψ hψ).1 0 j] at h1
    filter_upwards [(ae_map_iff (hrm j).aemeasurable
      (measurableSet_lt hGm measurable_const)).1 h1] with ω hω
    rw [annulusNorm_eq]
    exact hω
  -- the moment of order `q`
  have hmom : ∀ j : ℤ, ∫⁻ ω, g (annulusNorm γ j (ψ ω)) ^ q ∂P ≤ ENNReal.ofReal D := by
    intro j
    simp only [annulusNorm_eq γ j]
    rw [hlaw j (fun f => g (G f) ^ q) ((hgm.comp hGm).pow_const q)]
    have hpt : ∀ᵐ ω ∂P, g (G (ψ ω)) ^ q ≤
        ENNReal.ofReal (Real.exp (c / 4)) * ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by
      filter_upwards [hGN] with ω hω
      simp only [g]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : G (ψ ω) ≠ ∞ :=
        (hω.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)).ne
      have h2 : (G (ψ ω)).toReal ≤ 2 * max (N ω) 0 := by
        have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hω
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofNat] at h3
      have h4 : ((1 + G (ψ ω)) ^ 2).toReal = (1 + (G (ψ ω)).toReal) ^ 2 := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_add (by simp) h1, ENNReal.toReal_one]
      have h5 : max (N ω) 0 ^ 2 ≤ N ω ^ 2 := by
        rcases le_total (N ω) 0 with h | h
        · rw [max_eq_right h]
          nlinarith [sq_nonneg (N ω)]
        · rw [max_eq_left h]
      have h6 : (0 : ℝ) ≤ (G (ψ ω)).toReal := ENNReal.toReal_nonneg
      have h7 : (1 + (G (ψ ω)).toReal) ^ 2 ≤ 2 + 8 * N ω ^ 2 := by
        nlinarith [sq_nonneg (1 - (G (ψ ω)).toReal), pow_le_pow_left₀ h6 h2 2]
      rw [h4]
      calc c' * (1 + (G (ψ ω)).toReal) ^ 2 * q ≤ c' * (2 + 8 * N ω ^ 2) * q := by gcongr
        _ = c / 4 + c * N ω ^ 2 := by
          rw [hc']
          field_simp
          ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right hNE _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  -- the product inequality
  have hpr : ∫⁻ ω, ∏ j ∈ J, g (annulusNorm γ j (ψ ω)) ∂P ≤ ENNReal.ofReal D ^ J.card := by
    have h1 := hprod γ hbγ Ω P ψ hψ 0 (J.map (Equiv.subRight (1 : ℤ)).toEmbedding)
      (fun i f => g (annulusNorm γ (i + 1) f))
      (fun i _ => hgm.comp (AnnulusNormFacts.proof γ (i + 1) hγ0).1) (fun i _ => by
        have h2 := (AnnulusNormFacts.proof γ (i + 1) hγ0).2.1
        rw [add_sub_cancel_right] at h2
        intro f f' hff
        exact congrArg g (h2 f f' hff))
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, Equiv.subRight_apply,
      sub_add_cancel] at h1
    refine h1.trans ((Finset.prod_le_prod fun j _ => ?_).trans_eq (Finset.prod_const _))
    calc (∫⁻ ω, g (annulusNorm γ j (ψ ω)) ^ q ∂P) ^ (1 / q)
        ≤ ENNReal.ofReal D ^ (1 / q) := ENNReal.rpow_le_rpow (hmom j) (by positivity)
      _ ≤ ENNReal.ofReal D ^ (1 : ℝ) := by
          refine ENNReal.rpow_le_rpow_of_exponent_le ?_ ((div_le_one hq0).2 hq)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hD1
      _ = ENNReal.ofReal D := ENNReal.rpow_one _
  -- Markov's inequality
  set y := c' * ((Real.log D / c' + 1) * J.card + v) with hy
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ENNReal.ofReal ((Real.log D / c' + 1) * J.card + v) <
      ∑ j ∈ J, (1 + annulusNorm γ j (ψ ω)) ^ 2} →
      ω ∈ {ω | ENNReal.ofReal (Real.exp y) ≤ ∏ j ∈ J, g (annulusNorm γ j (ψ ω))} := by
    filter_upwards [hfin] with ω hω h
    have h1 : ∀ j ∈ J, (1 + annulusNorm γ j (ψ ω)) ^ 2 ≠ ∞ := fun j hj =>
      ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨by simp, (hω j hj).ne⟩)
    have h2 := (ENNReal.ofReal_lt_iff_lt_toReal (by
      have := Real.log_nonneg hD1; positivity) (ENNReal.sum_ne_top.2 h1)).1 h
    rw [ENNReal.toReal_sum h1] at h2
    change _ ≤ ∏ j ∈ J, ENNReal.ofReal _
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2.le hc'0.le))
  have hexp : ENNReal.ofReal (Real.exp y) ≠ 0 := by simpa using Real.exp_pos y
  refine (measure_mono_ae hsub).trans ?_
  have hmark := (mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω =>
    ∏ j ∈ J, g (annulusNorm γ j (ψ ω))) (Finset.measurable_fun_prod _ fun j _ =>
      hgm.comp ((AnnulusNormFacts.proof γ j hγ0).1.comp hψm)).aemeasurable
        (ENNReal.ofReal (Real.exp y))).trans hpr
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hexp) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_div_of_pos (Real.exp_pos y)] at hmark
  refine hmark.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (Real.exp_pos y), ← Real.exp_add]
  calc D ^ J.card = Real.exp (J.card * Real.log D) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : y = J.card * Real.log D + c' * J.card + c' * v := by
          rw [hy]
          field_simp
        have h2 : 0 ≤ c' * J.card := by positivity
        linarith

end PlanarASD
