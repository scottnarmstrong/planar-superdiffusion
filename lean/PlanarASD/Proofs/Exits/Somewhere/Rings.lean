module

public import PlanarASD.Statements.Exits.Ring
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Density.StreamTools

/-! # One event among many rings

Proof of `RingSomewhere.Stmt`, (13.20), proof of Lemma 13.5: the product
inequality for the rings of the scales `j ∈ J_n`, and the lemma of Borel and Cantelli. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarASD

namespace Somewhere

/-- The scales `J_n`, proof of Lemma 13.5. -/
noncomputable def ringScales (θ : ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(1 + θ / 2) * n⌉₊ ⌊(1 + θ) * n - 1⌋₊

theorem card_ringScales {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    θ / 2 * n - 2 ≤ (ringScales θ n).card := by
  have h1 := Nat.lt_floor_add_one ((1 + θ) * n - 1)
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + θ / 2) * n)
  rw [ringScales, Nat.card_Icc]
  have h3 : ((⌊(1 + θ) * n - 1⌋₊ + 1 : ℕ) : ℝ) ≤
      ((⌊(1 + θ) * n - 1⌋₊ + 1 - ⌈(1 + θ / 2) * n⌉₊ : ℕ) : ℝ) + ⌈(1 + θ / 2) * n⌉₊ := by
    exact_mod_cast le_tsub_add
  push_cast at h3
  linarith

theorem mem_ringScales {θ : ℝ} (hθ : 0 < θ) {n j : ℕ} (hn : 1 ≤ n) (h : j ∈ ringScales θ n) :
    (1 + θ / 2) * n ≤ j ∧ (j : ℝ) ≤ (1 + θ) * n - 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by nlinarith)).1 h2⟩

theorem measurable_rebase (γ : ℝ) (y : Plane) (r : ℝ) :
    Measurable fun f : C(Plane, ℝ) => rebase γ y r f := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  change Measurable fun f : C(Plane, ℝ) => r ^ (-γ) * (f (y + r • x) - f y)
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _

/-- The event at the scale `i + 1` depends on the increments in `{3^i ≤ |x| ≤ 3^{i+2}}`. -/
theorem dependsOnInc_ring {R : Set C(Plane, ℝ)}
    (hR : DependsOnInc 0 {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} (· ∈ R)) (γ : ℝ) (i : ℤ) :
    DependsOnInc 0 {x | (3 : ℝ) ^ i ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ (3 : ℝ) ^ (i + (2 : ℕ))}
      fun f => rebase γ 0 ((3 : ℝ) ^ (i + 1)) f ∈ R := by
  intro f g hfg
  refine hR _ _ fun x hx => ?_
  have h3 : (0 : ℝ) < 3 ^ i := by positivity
  have e1 : (3 : ℝ) ^ (i + 1) = 3 ^ i * 3 := zpow_add_one₀ (by norm_num) i
  have e2 : (3 : ℝ) ^ (i + (2 : ℕ)) = 3 ^ i * 9 := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]; norm_num
  have hn : ‖(3 : ℝ) ^ (i + 1) • x‖ = 3 ^ i * 3 * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), e1]
  have h := hfg ((3 : ℝ) ^ (i + 1) • x) (by
    simp only [mem_ofPred_eq, sub_zero]
    rw [hn, e2]
    constructor <;> nlinarith [hx.1, hx.2])
  change _ * (f (0 + (3 : ℝ) ^ (i + 1) • x) - f 0) - _ * (f (0 + (3 : ℝ) ^ (i + 1) • 0) - f 0) =
    _ * (g (0 + (3 : ℝ) ^ (i + 1) • x) - g 0) - _ * (g (0 + (3 : ℝ) ^ (i + 1) • 0) - g 0)
  rw [zero_add, smul_zero, zero_add, sub_self, sub_self, h]

end Somewhere

open Somewhere

/-- **One event among many rings**, proof of Lemma 13.5. -/
theorem RingSomewhere.proof : RingSomewhere.Stmt := by
  intro φ μ _ hφ hμ γ hγ R hR hRd Ω _ P _ ψ hψ hpos θ hθ
  have hψm := hψ.measurable
  have hb : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
  obtain ⟨q, hq, hprod⟩ := ProductAnnuli.proof φ μ hφ hμ _ hb 2
  have hq0 : 0 < q := by linarith
  -- the probability of failure in one ring
  set p₀ := P (ψ ⁻¹' Rᶜ) with hp₀
  have hp1 : p₀ < 1 := by
    exact lt_of_le_of_ne prob_le_one fun h => hpos ((prob_compl_eq_one_iff (hψm hR)).1 h)
  have hlaw : ∀ j : ℤ, P {ω | rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) ∈ Rᶜ} = p₀ := by
    intro j
    have h1 := congrArg (fun m : Measure C(Plane, ℝ) => m Rᶜ)
      ((StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 j)
    beta_reduce at h1
    rw [Measure.map_apply hψm hR.compl] at h1
    exact (Measure.map_apply ((measurable_rebase γ 0 _).comp hψm) hR.compl).symm.trans h1
  set a : ℝ := max (p₀ ^ (1 / q)).toReal (1 / 2) with ha
  have hpq : p₀ ^ (1 / q) < 1 := ENNReal.rpow_lt_one hp1 (by positivity)
  have ha0 : 0 < a := lt_max_of_lt_right (by norm_num)
  have ha1 : a < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hpq.ne_top ENNReal.one_ne_top).2 hpq
  have hpa : p₀ ^ (1 / q) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal hpq.ne_top]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  -- all rings fail
  set B : ℕ → Set Ω := fun n =>
    {ω | ∀ j ∈ ringScales θ n, rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) ∈ Rᶜ} with hB
  have hBn : ∀ n, P (B n) ≤ ENNReal.ofReal (a ^ (ringScales θ n).card) := by
    intro n
    set F : ℤ → C(Plane, ℝ) → ℝ≥0∞ := fun i f =>
      Rᶜ.indicator 1 (rebase γ 0 ((3 : ℝ) ^ (i + 1)) f) with hF
    set J : Finset ℤ := (ringScales θ n).image fun j : ℕ => (j : ℤ) - 1 with hJ
    have hinj : Set.InjOn (fun j : ℕ => (j : ℤ) - 1) (ringScales θ n) := fun x _ y _ h => by
      simpa using h
    have h1 := hprod γ ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩ Ω P ψ hψ 0 J F
      (fun i _ => (measurable_one.indicator hR.compl).comp (measurable_rebase γ 0 _))
      (fun i _ f g hfg => by
        have h := Iff.of_eq (dependsOnInc_ring (hRd 0) γ i f g hfg)
        by_cases hf : rebase γ 0 ((3 : ℝ) ^ (i + 1)) f ∈ R
        · simp only [hF]
          rw [indicator_of_notMem (show _ ∉ Rᶜ from fun h' => h' hf),
            indicator_of_notMem (show _ ∉ Rᶜ from fun h' => h' (h.1 hf))]
        · simp only [hF]
          rw [indicator_of_mem (show _ ∈ Rᶜ from hf),
            indicator_of_mem (show _ ∈ Rᶜ from fun h' => hf (h.2 h'))]
          rfl)
    have hL : P (B n) ≤ ∫⁻ ω, ∏ i ∈ J, F i (ψ ω) ∂P := by
      have hBm : MeasurableSet (B n) := by
        have e : B n = ⋂ j ∈ ringScales θ n, {ω | rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) ∈ Rᶜ} := by
          ext ω; simp [hB]
        rw [e]
        exact (ringScales θ n).measurableSet_biInter fun j _ =>
          ((measurable_rebase γ 0 _).comp hψm) hR.compl
      rw [← lintegral_indicator_one hBm]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ B n
      · rw [indicator_of_mem hω, hJ, Finset.prod_image hinj]
        refine le_of_eq (Finset.prod_eq_one fun j hj => ?_).symm
        have h2 := hω j hj
        simp only [hF, sub_add_cancel, zpow_natCast]
        exact indicator_of_mem h2 _
      · rw [indicator_of_notMem hω]
        exact zero_le
    have hone : ∀ i, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q) = p₀ ^ (1 / q) := by
      intro i
      set E : Set Ω := {ω | rebase γ 0 ((3 : ℝ) ^ (i + 1)) (ψ ω) ∈ Rᶜ} with hE
      have h2 : ∀ ω, F i (ψ ω) ^ q = E.indicator 1 ω := by
        intro ω
        by_cases hω : rebase γ 0 ((3 : ℝ) ^ (i + 1)) (ψ ω) ∈ Rᶜ
        · simp only [hF]
          rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ E from hω), Pi.one_apply,
            Pi.one_apply, ENNReal.one_rpow]
        · simp only [hF]
          rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ E from hω),
            ENNReal.zero_rpow_of_pos hq0]
      simp only [h2]
      have hEm : MeasurableSet E := ((measurable_rebase γ 0 _).comp hψm) hR.compl
      rw [lintegral_indicator_one hEm, hE, hlaw]
    refine hL.trans (h1.trans ?_)
    simp only [hone]
    rw [Finset.prod_const, hJ, Finset.card_image_of_injOn hinj, ENNReal.ofReal_pow ha0.le]
    exact pow_le_pow_left₀ zero_le hpa _
  -- the lemma of Borel and Cantelli
  set ρ : ℝ := a ^ (θ / 2) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos ha0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one ha0.le ha1 (by positivity)
  have hBρ : ∀ n, P (B n) ≤ ENNReal.ofReal (a ^ (-2 : ℝ) * ρ ^ n) := by
    intro n
    refine (hBn n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.rpow_natCast, hρ, ← Real.rpow_natCast (a ^ (θ / 2)), ← Real.rpow_mul ha0.le,
      ← Real.rpow_add ha0]
    exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le (by linarith [card_ringScales hθ n])
  have hsum : ∑' n, P (B n) ≠ ⊤ :=
    ne_top_of_le_ne_top ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hBρ)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  simp only [hB, mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hn
  obtain ⟨j, hj, hjR⟩ := hn
  obtain ⟨h1, h2⟩ := mem_ringScales hθ hn1 hj
  exact ⟨j, h1, h2, hjR⟩

end PlanarASD
