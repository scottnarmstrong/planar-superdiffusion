module

public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Statements.Crossings.Compare
public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Proofs.Counting.OneSquare.Pin
public import PlanarASD.Proofs.Counting.OneSquare.Tail
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proof of `OneSquare` (Lemma 7.3), from `CrossPower`, `CrossingLayers` with
`(p,q) = (1,0)` and `ConcentricComparison` with a disk as the middle region. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

namespace OneSquare

/-- The event `ω_Q ≥ b` is measurable. -/
theorem measurableSet_le_roughness (γ b r : ℝ) (k : Fin 2 → ℤ) :
    MeasurableSet {f : C(Plane, ℝ) | b ≤ roughness γ f r k} :=
  (isClosed_le continuous_const (continuous_const.add (continuous_const.mul
    (continuous_osc (isCompact_closedBall (meshCentre r k) (2 * r)))))).measurableSet

/-- The event `ω_Q ≥ b` depends on the increments near the square. -/
theorem dependsOnInc_le_roughness (γ b r : ℝ) (k : Fin 2 → ℤ) :
    DependsOnInc (meshCentre r k) (Metric.closedBall (meshCentre r k) (2 * r))
      (· ∈ {f : C(Plane, ℝ) | b ≤ roughness γ f r k}) := by
  intro f g hfg
  set z := meshCentre r k with hz
  have h : osc g (Metric.closedBall z (2 * r)) = osc f (Metric.closedBall z (2 * r)) := by
    have e : g '' Metric.closedBall z (2 * r) =
        (fun v => v + (g z - f z)) '' (f '' Metric.closedBall z (2 * r)) := by
      rw [image_image]
      refine image_congr fun x hx => ?_
      have := hfg x hx
      linarith
    unfold osc
    rw [e]
    exact (isometry_add_right (g z - f z)).diam_image _
  change (b ≤ roughness γ f r k) = (b ≤ roughness γ g r k)
  unfold roughness
  rw [← hz, h]

/-- The smallest power of `3` above `x`. -/
theorem exists_triadic_above {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, x ≤ (3 : ℝ) ^ n ∧ (3 : ℝ) ^ n < 3 * x := by
  have h3 : (3 : ℝ) ^ Real.logb 3 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx
  refine ⟨⌈Real.logb 3 x⌉, ?_, ?_⟩
  · conv_lhs => rw [← h3]
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
  · have h4 : (3 : ℝ) ^ (Real.logb 3 x + 1) = 3 * x := by
      rw [Real.rpow_add (by norm_num), h3, Real.rpow_one, mul_comm]
    rw [← h4, ← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one _)

/-- The number `K` of the proof of Lemma 7.3 as a power `3^{g+1}`. -/
theorem exists_gap {A ξ c γ h₀ : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (hγ : 0 < γ) (hh : 0 < h₀) :
    ∃ g : ℕ, 3 ≤ g ∧ A * (3 : ℝ) ^ (-(ξ * g)) ≤ c ∧
      12 * ((3 : ℝ) ^ (g + 1)) ^ (-γ) ≤ h₀ := by
  have key : ∀ a : ℝ, 0 < a → Tendsto (fun g : ℕ => (3 : ℝ) ^ (-(a * g))) atTop (𝓝 0) := by
    intro a ha
    have h1 : (3 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) (-a)) h1
    refine h2.congr fun g => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
  have t1 : Tendsto (fun g : ℕ => A * (3 : ℝ) ^ (-(ξ * g))) atTop (𝓝 0) := by
    simpa using (key ξ hξ).const_mul A
  have t2 : Tendsto (fun g : ℕ => 12 * ((3 : ℝ) ^ (g + 1)) ^ (-γ)) atTop (𝓝 0) := by
    have h := ((key γ hγ).comp (tendsto_add_atTop_nat 1)).const_mul 12
    rw [mul_zero] at h
    refine h.congr fun g => ?_
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_neg, mul_comm γ]
  obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 3).and ((t1.eventually (ge_mem_nhds hc)).and
    (t2.eventually (ge_mem_nhds hh)))).exists
  exact ⟨g, h1, h2, h3⟩

/-- The sum over the dyadic values of `ω_Q`, proof of Lemma 7.3. -/
theorem summable_dyadic (M : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ M * Real.exp (-c * ((2 : ℝ) ^ j) ^ 2) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul M hc).comp_injective
    (Nat.pow_right_injective le_rfl : Function.Injective fun j : ℕ => 2 ^ j)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ j ≤ (2 ^ j) ^ 2 := le_self_pow₀ h1 (by norm_num)
  have := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

/-- A power `3^{-αn}` that is bounded from above has `α ≥ 0`. -/
theorem exponent_nonneg {α C : ℝ} (h : ∀ n : ℕ, 1 ≤ n → (3 : ℝ) ^ (-(α * n)) ≤ C) : 0 ≤ α := by
  by_contra! hα
  have h1 : 1 < (3 : ℝ) ^ (-α) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n, hn, hn1⟩ := (((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop C).and
    (eventually_ge_atTop 1)).exists
  have h2 := h n hn1
  rw [← neg_mul, Real.rpow_mul (by norm_num), Real.rpow_natCast] at h2
  exact absurd (hn.trans_le h2) (lt_irrefl _)

/-- The heights at which `I*_Q(h)` occurs, for one function. -/
theorem volume_heights_le {f : C(Plane, ℝ)} {γ r ρ : ℝ} {k : Fin 2 → ℤ} (hr : 0 < r) :
    volume {h : ℝ | HasArms f r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)} ≤
      ENNReal.ofReal (6 * roughness γ f r k * r ^ γ) := by
  set z := meshCentre r k with hz
  set w := 3 * roughness γ f r k * r ^ γ with hw
  have h : {h : ℝ | HasArms f r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)} ⊆
      Icc (f z - w) (f z + w) := by
    intro h hh
    have h1 := abs_le.1 (ArmsPin.proof f γ r ρ h k hr hh).1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [Real.volume_Icc]
  congr 1
  rw [hw]
  ring

theorem measurableSet_heights (f : C(Plane, ℝ)) (t r ρ : ℝ) (k : Fin 2 → ℤ) :
    MeasurableSet {h : ℝ | HasArms f r ρ k (h - t) (h + t)} :=
  ((isOpen_hasArms r ρ k).preimage
    (show Continuous fun h : ℝ => (f, h - t, h + t) by fun_prop)).measurableSet

end OneSquare

open OneSquare

/-- **Lemma 7.3**. -/
theorem OneSquare.proof_of (hP : CrossPower.Stmt) (hL : CrossingLayers.Stmt)
    (hC : ConcentricComparison.Stmt) : OneSquare.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ρ hρ m
  obtain ⟨h₁, C₁, hh₁, hC₁, hP⟩ := hP φ μ hφ hμ γ hγ α hα
  obtain ⟨h₂, A, hh₂, hA, hL⟩ := hL φ μ hφ hμ γ γ hγ.1 hγ.2
  obtain ⟨ξ, cc, C₃, hξ, hcc, hC₃, hC⟩ := hC φ μ hφ hμ γ γ hγ.1 hγ.2
  obtain ⟨c₄, C₄, hc₄, hC₄, hT⟩ := RoughnessTail.proof φ μ hφ hμ γ hγ
  obtain ⟨g, hg3, hgA, hgh⟩ := exists_gap (A := A) hξ hcc hγ.1 (lt_min hh₁ hh₂)
  set K : ℝ := (3 : ℝ) ^ (g + 1) with hK
  set N : ℕ := ⌈α / γ⌉₊ with hN
  set Q : ℝ := (9 * K / ρ) ^ α with hQ
  have hK0 : 0 < K := by positivity
  have hρ0 : 0 < ρ := hρ.1
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  set D : ℝ := max (C₃ * C₁ * √C₄ * Q) (C₄ * Q) with hD
  have hD0 : 0 < D := lt_max_of_lt_right (by positivity)
  have hS := summable_dyadic (m + 1 + N) (show (0 : ℝ) < c₄ / 2 by positivity)
  set S := ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (m + 1 + N) * Real.exp (-(c₄ / 2) * ((2 : ℝ) ^ j) ^ 2) with hSd
  have hS0 : 0 ≤ S := tsum_nonneg fun j => by positivity
  refine ⟨6 * 2 ^ (m + 1) * D * S + 1, by positivity, fun Ω _ P _ ψ hψ r hr hrρ k => ?_⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have hα0 : 0 ≤ α := by
    refine exponent_nonneg (C := C₁) fun n hn => ?_
    have h1 := (hP Ω P ψ hψ 0 1 n ⟨0, by simp⟩ hn).2
    have h2 := h1.trans measureReal_le_one
    rwa [inv_mul_le_iff₀ hC₁, mul_one] at h2
  have hψm : Measurable ψ := by
    obtain ⟨W, -, hW⟩ := hψ
    exact hW.measurable
  set z := meshCentre r k with hz
  have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
  -- the event of one dyadic value of `ω_Q`
  have key : ∀ j : ℕ, ∃ G : Set Ω, MeasurableSet G ∧
      (∀ ω h, HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ) →
        (2 : ℝ) ^ j ≤ roughness γ (ψ ω) r k → roughness γ (ψ ω) r k < 2 ^ (j + 1) → ω ∈ G) ∧
      P.real G ≤ D * ((2 : ℝ) ^ j) ^ N * Real.exp (-(c₄ / 2) * ((2 : ℝ) ^ j) ^ 2) * r ^ α := by
    intro j
    set b : ℝ := 2 ^ j with hb
    have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
    have hb0 : 0 < b := by linarith
    set x := K * b ^ (1 / γ) * r with hx
    have hbγ : 1 ≤ b ^ (1 / γ) := Real.one_le_rpow hb1 (by have := hγ.1; positivity)
    have hx0 : 0 < x := by positivity
    obtain ⟨ns, hs1, hs2⟩ := exists_triadic_above hx0
    obtain ⟨nt, ht1, ht2⟩ : ∃ n : ℤ, (3 : ℝ) ^ n ≤ ρ ∧ ρ < 3 * (3 : ℝ) ^ n := by
      obtain ⟨n, h1, h2⟩ := exists_triadic_above (show (0 : ℝ) < ρ⁻¹ by positivity)
      refine ⟨-n, ?_, ?_⟩
      · rw [zpow_neg]
        exact inv_le_of_inv_le₀ hρ0 h1
      · rw [zpow_neg, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
        have := mul_lt_mul_of_pos_left h2 hρ0
        rwa [mul_left_comm, mul_inv_cancel₀ hρ0.ne', mul_one] at this
    set s : ℝ := (3 : ℝ) ^ ns with hs
    set t : ℝ := (3 : ℝ) ^ nt with ht
    have hs0 : 0 < s := by positivity
    have ht0 : 0 < t := by positivity
    set B : Set C(Plane, ℝ) := {f | b ≤ roughness γ f r k} with hB
    have hBm : MeasurableSet B := measurableSet_le_roughness γ b r k
    have hPB : P.real {ω | ψ ω ∈ B} ≤ C₄ * Real.exp (-(c₄ * b ^ 2)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hT Ω P ψ hψ r k b hr0 hb1)
    have hbN : (b ^ (1 / γ)) ^ α ≤ b ^ N := by
      rw [← Real.rpow_mul hb0.le, ← Real.rpow_natCast b N, one_div_mul_eq_div]
      exact Real.rpow_le_rpow_of_exponent_le hb1 (Nat.le_ceil _)
    have hQr : (9 * K * b ^ (1 / γ) * r / ρ) ^ α ≤ Q * b ^ N * r ^ α := by
      have e : 9 * K * b ^ (1 / γ) * r / ρ = 9 * K / ρ * b ^ (1 / γ) * r := by ring
      rw [e, Real.mul_rpow (by positivity) hr0.le,
        Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    have hexp : Real.exp (-(c₄ * b ^ 2)) ≤ Real.exp (-(c₄ / 2) * b ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ c₄ * b ^ 2 := by positivity
      linarith
    have hrα : 0 ≤ r ^ α := Real.rpow_nonneg hr0.le _
    rcases lt_or_ge s t with hst | hst
    · have hnst : ns < nt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hst
      set n : ℕ := (nt - ns).toNat with hn
      have hn1 : 1 ≤ n := by lia
      have htn : (3 : ℝ) ^ n * s = t := by
        rw [hs, ht, ← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        lia
      have hsγ : 0 < s ^ γ := Real.rpow_pos_of_pos hs0 _
      set h := 12 * b * r ^ γ / s ^ γ with hh
      have hh0 : 0 ≤ h := by positivity
      have hsh : s ^ γ * h = 12 * b * r ^ γ := by
        rw [hh]
        field_simp
      have hle : h ≤ min h₁ h₂ := by
        refine le_trans ?_ hgh
        rw [hh, div_le_iff₀ hsγ, Real.rpow_neg hK0.le]
        have h1 : x ^ γ ≤ s ^ γ := Real.rpow_le_rpow hx0.le hs1 hγ.1.le
        have h2 : x ^ γ = K ^ γ * b * r ^ γ := by
          rw [hx, Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow hK0.le (by positivity),
            ← Real.rpow_mul hb0.le, one_div_mul_cancel hγ.1.ne', Real.rpow_one]
        have hKγ : 0 < K ^ γ := Real.rpow_pos_of_pos hK0 _
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1
          (show (0 : ℝ) ≤ 12 * (K ^ γ)⁻¹ by positivity)
        refine le_trans (le_of_eq ?_) h3
        field_simp
      set E : Set C(Plane, ℝ) := crossingAt z s t (-(12 * b * r ^ γ)) with hE
      have hEm : MeasurableSet E := (isOpen_crossingAt z s t _).measurableSet
      refine ⟨{ω | ψ ω ∈ E} ∩ {ω | ψ ω ∈ B}, (hψm hEm).inter (hψm hBm),
        fun ω u hu hbω hωb => ⟨?_, hbω⟩, ?_⟩
      · have h2r : 2 * r ≤ s := by
          have h1 : K * r ≤ x := by
            rw [hx]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0.le hbγ) hr0.le
          have h2 : (2 : ℝ) ≤ K := by
            have : (3 : ℝ) ^ 1 ≤ 3 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
            rw [hK]
            linarith
          exact (mul_le_mul_of_nonneg_right h2 hr0.le).trans (h1.trans hs1)
        have h1 := (ArmsPin.proof (ψ ω) γ r ρ u k hr0 hu).2 s t h2r hst.le ht1
        have hle' : 6 * roughness γ (ψ ω) r k * r ^ γ ≤ 12 * b * r ^ γ := by
          refine mul_le_mul_of_nonneg_right ?_ hrγ.le
          rw [pow_succ] at hωb
          linarith
        obtain ⟨⟨c, hc0, hc1, hcU⟩, ⟨d, hd0, hd1, hdU⟩⟩ := h1
        refine ⟨⟨c, hc0, hc1, fun v => ⟨(hcU v).1, (hcU v).2.1, ?_⟩⟩,
          ⟨d, hd0, hd1, fun v => ⟨(hdU v).1, (hdU v).2.1, ?_⟩⟩⟩
        · exact lt_of_le_of_lt (neg_le_neg hle') (hcU v).2.2
        · exact lt_of_lt_of_le (hdU v).2.2 (neg_le_neg (neg_le_neg hle'))
      · have hsT : IsTriadic s := ⟨ns, rfl⟩
        have hlay := hL γ ⟨le_rfl, le_rfl⟩ Ω P ψ hψ z s n 1 0 (-h) hsT hn1 le_rfl zero_le_one le_rfl
          (by rw [abs_neg, abs_of_nonneg hh0]; exact hle.trans (min_le_right _ _))
        rw [mul_neg, hsh, htn] at hlay
        have huniv : IsLayered P ψ z (fun _ => (∅ : Set Plane)) A univ :=
          ⟨fun _ _ _ => le_rfl, ⟨0, rfl⟩, MeasurableSet.univ, fun _ _ _ => rfl,
            fun _ hi => absurd hi (by simp)⟩
        have hsep : ∀ j', ∀ v ∈ Metric.closedBall z (2 * r), ∀ y ∈ annulusLayers z s n 1 0 j',
            3 ^ (g + j') * ‖v - z‖ ≤ ‖y - z‖ := by
          intro j' v hv y hy
          have h1 : ‖v - z‖ ≤ 2 * r := by
            rw [← dist_eq_norm]
            exact hv
          have h2 : 3 ^ j' * s ≤ ‖y - z‖ := by simpa using hy.1
          have h3 : 3 ^ g * (2 * r) ≤ s := by
            have h4 : 3 ^ g * (2 * r) ≤ K * r := by
              rw [hK, pow_succ]
              have : 0 ≤ (3 : ℝ) ^ g * r := by positivity
              linarith
            have h5 : K * r ≤ x := by
              rw [hx]
              exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0.le hbγ) hr0.le
            exact h4.trans (h5.trans hs1)
          calc 3 ^ (g + j') * ‖v - z‖ ≤ 3 ^ (g + j') * (2 * r) := by gcongr
            _ = 3 ^ j' * (3 ^ g * (2 * r)) := by rw [pow_add]; ring
            _ ≤ 3 ^ j' * s := by gcongr
            _ ≤ _ := h2
        have hcmp := (hC γ ⟨le_rfl, le_rfl⟩ Ω P ψ hψ A g hA hg3 hgA z (fun _ => ∅)
          (annulusLayers z s n 1 0) (Metric.closedBall z (2 * r))
          (fun _ _ _ hv => absurd hv (notMem_empty _))
          (fun _ _ hv => absurd hv (notMem_empty _)) hsep univ E B huniv hlay hBm
          (dependsOnInc_le_roughness γ b r k)).2
        have e1 : {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = univ := rfl
        have e2 : {ω | ψ ω ∈ univ ∩ E ∩ B} = {ω | ψ ω ∈ E} ∩ {ω | ψ ω ∈ B} := by
          rw [univ_inter]
          rfl
        rw [e1, e2, probReal_univ, mul_one] at hcmp
        have hPE : P.real {ω | ψ ω ∈ E} ≤ C₁ * (Q * b ^ N * r ^ α) := by
          have h1 := (hP Ω P ψ hψ z s n hsT hn1).1 h
            ⟨hh0, hle.trans (min_le_left _ _)⟩
          rw [hsh, htn] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hQr) hC₁.le)
          have e : (3 : ℝ) ^ (-(α * n)) = (s / t) ^ α := by
            have e' : s / t = ((3 : ℝ) ^ n)⁻¹ := by
              rw [← htn]
              field_simp
            rw [e', ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
              ← Real.rpow_mul (by norm_num), neg_mul, mul_comm]
          rw [e]
          refine Real.rpow_le_rpow (by positivity) ?_ hα0
          rw [div_le_div_iff₀ ht0 hρ0]
          have h2 : s * ρ ≤ 3 * x * (3 * t) := mul_le_mul hs2.le ht2.le hρ0.le (by positivity)
          refine h2.trans (le_of_eq ?_)
          rw [hx]
          ring
        have hsqrt : √(P.real {ω | ψ ω ∈ B}) ≤ √C₄ * Real.exp (-(c₄ / 2) * b ^ 2) := by
          refine (Real.sqrt_le_sqrt hPB).trans (le_of_eq ?_)
          rw [Real.sqrt_mul hC₄.le, ← Real.exp_half]
          congr 2
          ring
        refine hcmp.trans ?_
        calc C₃ * P.real {ω | ψ ω ∈ E} * √(P.real {ω | ψ ω ∈ B})
            ≤ C₃ * (C₁ * (Q * b ^ N * r ^ α)) * (√C₄ * Real.exp (-(c₄ / 2) * b ^ 2)) := by
              gcongr
          _ = C₃ * C₁ * √C₄ * Q * b ^ N * Real.exp (-(c₄ / 2) * b ^ 2) * r ^ α := by ring
          _ ≤ _ := by
              gcongr
              exact le_max_left _ _
    · refine ⟨{ω | ψ ω ∈ B}, hψm hBm, fun ω _ _ hbω _ => hbω, ?_⟩
      have h1 : 1 ≤ 9 * K * b ^ (1 / γ) * r / ρ := by
        rw [one_le_div hρ0]
        have h2 : t < 3 * x := lt_of_le_of_lt hst hs2
        have h3 : 9 * K * b ^ (1 / γ) * r = 9 * x := by rw [hx]; ring
        linarith
      have h2 := (Real.one_le_rpow h1 hα0).trans hQr
      calc P.real {ω | ψ ω ∈ B} ≤ C₄ * Real.exp (-(c₄ * b ^ 2)) * 1 := by rwa [mul_one]
        _ ≤ C₄ * Real.exp (-(c₄ / 2) * b ^ 2) * (Q * b ^ N * r ^ α) := by gcongr
        _ = C₄ * Q * b ^ N * Real.exp (-(c₄ / 2) * b ^ 2) * r ^ α := by ring
        _ ≤ _ := by
            gcongr
            exact le_max_right _ _
  choose G hGm hG hGP using key
  set w : ℕ → ℝ := fun j => 6 * ((2 : ℝ) ^ (j + 1)) ^ (m + 1) * r ^ γ with hw
  have hpt : ∀ ω, ∫⁻ h : ℝ, {h : ℝ | HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)}.indicator
        (fun _ => ENNReal.ofReal (roughness γ (ψ ω) r k ^ m)) h ≤
      ∑' j, (G j).indicator (fun _ => ENNReal.ofReal (w j)) ω := by
    intro ω
    rw [lintegral_indicator_const (measurableSet_heights _ _ _ _ _)]
    rcases eq_empty_or_nonempty
      {h : ℝ | HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)} with he | ⟨u, hu⟩
    · rw [he, measure_empty, mul_zero]
      exact zero_le
    have hω1 : 1 ≤ roughness γ (ψ ω) r k := by
      have : 0 ≤ r ^ (-γ) * osc (ψ ω) (Metric.closedBall (meshCentre r k) (2 * r)) :=
        mul_nonneg (Real.rpow_nonneg hr0.le _) Metric.diam_nonneg
      unfold roughness
      linarith
    have hω0 : 0 ≤ roughness γ (ψ ω) r k := by linarith
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hω1 (one_lt_two (α := ℝ))
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [indicator_of_mem (hG j ω u hu hj1 hj2)]
    refine (mul_le_mul' le_rfl (volume_heights_le hr0)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : roughness γ (ψ ω) r k ^ (m + 1) ≤ ((2 : ℝ) ^ (j + 1)) ^ (m + 1) :=
      pow_le_pow_left₀ hω0 hj2.le _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 6 * r ^ γ by positivity)
    rw [hw]
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · rw [pow_succ]; ring
    · ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun j => (measurable_const.indicator (hGm j)).aemeasurable]
  set v : ℕ → ℝ := fun j => 6 * 2 ^ (m + 1) * D * r ^ (γ + α) *
    (((2 : ℝ) ^ j) ^ (m + 1 + N) * Real.exp (-(c₄ / 2) * ((2 : ℝ) ^ j) ^ 2)) with hv
  have hterm : ∀ j, ∫⁻ ω, (G j).indicator (fun _ => ENNReal.ofReal (w j)) ω ∂P ≤
      ENNReal.ofReal (v j) := by
    intro j
    rw [lintegral_indicator_const (hGm j), ← ofReal_measureReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left (hGP j) (by positivity)).trans (le_of_eq ?_)
    simp only [hw, hv]
    rw [Real.rpow_add hr0, pow_succ 2 j, mul_pow ((2 : ℝ) ^ j), pow_add _ (m + 1) N]
    ring
  have hv0 : ∀ j, 0 ≤ v j := fun j => by positivity
  have hvs : Summable v := hS.mul_left _
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hv0 hvs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hv, tsum_mul_left, ← hSd]
  have h1 : 0 ≤ r ^ (γ + α) := Real.rpow_nonneg hr0.le _
  nlinarith

end PlanarASD
