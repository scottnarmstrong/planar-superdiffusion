module

public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Proofs.Crossings.AssemblyPower
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PlanarASD.Proofs.Closing.Close3

/-! # The exponent is positive

Proof of `CrossDecay.Stmt`, proof of Proposition 6.1. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Power

theorem stream_measurable {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ) : Measurable ψ := by
  obtain ⟨W, -, h⟩ := h
  exact h.measurable

/-- `p_1 < 1`: with positive probability the stream is positive on `K(1,3)`, proof of Proposition
6.1. -/
theorem crossProb_one_lt {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) :
    crossProb P ψ 1 0 < 1 := by
  let ζ : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hsup := StreamSupport.proof φ μ hφ hμ γ hγ Ω P ψ hψ (fun x => -ζ x) ζ.contDiff.neg
    ζ.hasCompactSupport.neg 3 (1 / 4) (by norm_num)
  set G : Set Ω := {ω | ∀ x ∈ Metric.closedBall (0 : Plane) 3, |ψ ω x - -ζ x + -ζ 0| < 1 / 4}
  have hA := (isOpen_crossingAt 0 1 (3 ^ 1) 0).measurableSet.preimage (stream_measurable hψ)
  have hdisj : Disjoint {ω | ψ ω ∈ crossingAt 0 1 (3 ^ 1) 0} G := by
    refine disjoint_left.2 fun ω hω hG => ?_
    obtain ⟨-, c, h0, -, hc⟩ := hω
    have hz : ζ 0 = 1 := ζ.one_of_mem_closedBall (by simp [ζ])
    have h1 := hG 0 (by simp)
    have h2 := hG (c 0) (by rw [mem_closedBall_zero_iff, h0]; norm_num)
    have hz' : ζ (c 0) = 0 := ζ.zero_of_le_dist (by simp [ζ, h0])
    have h3 := (hc 0).2.2
    simp only [mem_ofPred_eq, zero_add, neg_zero] at h3
    rw [hz] at h1
    rw [hz, hz'] at h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 := measure_union' (μ := P) hdisj hA
  have h2 : P {ω | ψ ω ∈ crossingAt 0 1 (3 ^ 1) 0} < 1 := by
    refine lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hsup.ne') ?_
    rw [← h1]
    exact prob_le_one
  rw [crossProb, ite_eq_right one_ne_zero, measureReal_def]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 h2

end Power

open Power

/-- **"The exponent is positive"**, proof of Proposition 6.1. -/
theorem CrossDecay.proof : CrossDecay.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  set b := min γ (1 - γ) with hb
  have hγ' : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨q, hq, hprod⟩ := ProductAnnuli.proof φ μ hφ hμ b
    (lt_min hγ.1 (sub_pos.2 hγ.2)) 1
  obtain ⟨Ω₀, _, P₀, ψ₀, _, hψ₀⟩ := (StreamExists.proof φ μ hφ hμ γ hγ).1
  set p := crossProb P₀ ψ₀ 1 0 with hp
  have hp0 : 0 ≤ p := crossProb_nonneg _ _ _ _
  have hp1 : p < 1 := crossProb_one_lt hφ hμ hγ hψ₀
  have hq0 : 0 < 1 / q := by positivity
  refine ⟨max (p ^ (1 / q)) (1 / 2), ⟨lt_max_of_lt_right (by norm_num),
    max_lt (Real.rpow_lt_one hp0 hp1 hq0) (by norm_num)⟩, fun Ω _ P _ ψ hψ n hn => ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n)
  let A : ℤ → Set C(Plane, ℝ) := fun j => crossingAt 0 ((3 : ℝ) ^ j) (3 ^ 1 * (3 : ℝ) ^ j) 0
  have hAm : ∀ j, MeasurableSet (A j) := fun j => (isOpen_crossingAt _ _ _ _).measurableSet
  let J : Finset ℤ := (Finset.range n).map Nat.castEmbedding
  have hAψ : ∀ j, MeasurableSet {ω | ψ ω ∈ A j} := fun j =>
    (hAm j).preimage (stream_measurable hψ)
  have hnψ : MeasurableSet {ω | ψ ω ∈ crossingAt 0 1 (3 ^ n) 0} :=
    (isOpen_crossingAt 0 1 (3 ^ n) 0).measurableSet.preimage (stream_measurable hψ)
  have h3 : ∀ j : ℤ, (0 : ℝ) < 3 ^ j := fun j => by positivity
  have hEv := fun j : ℤ => CrossingEvents.proof 0 ((3 : ℝ) ^ j) (3 ^ 1 * (3 : ℝ) ^ j) 0 (h3 j)
    (by linarith [h3 j])
  have hPA : ∀ j, P {ω | ψ ω ∈ A j} = ENNReal.ofReal p := fun j => by
    have h1 := CrossScaling.proof φ μ hφ hμ γ hγ Ω P ψ hψ 0 ((3 : ℝ) ^ j) 1 0 ⟨j, rfl⟩ le_rfl
    rw [mul_zero, crossProb_congr StreamExists.proof hφ hμ hγ hψ hψ₀, ← hp] at h1
    rw [← h1, ofReal_measureReal]
  have key := hprod γ hγ' Ω P ψ hψ 0 J (fun j => (A j).indicator fun _ => 1)
    (fun j _ => measurable_const.indicator (hAm j)) fun j _ => by
      intro f g hfg
      have h1 : f ∈ A j ↔ g ∈ A j := iff_of_eq <| (hEv j).2.2.1 f g fun x hx => hfg x ⟨hx.1, by
        refine hx.2.trans (le_of_eq ?_)
        rw [Nat.cast_one, zpow_add₀ (by norm_num), zpow_one]
        ring⟩
      by_cases hg : g ∈ A j
      · rw [indicator_of_mem hg, indicator_of_mem (h1.2 hg)]
      · rw [indicator_of_notMem hg, indicator_of_notMem fun hf => hg (h1.1 hf)]
  have hR : ∏ j ∈ J, (∫⁻ ω, (A j).indicator (fun _ => (1 : ℝ≥0∞)) (ψ ω) ^ q ∂P) ^ (1 / q) =
      ENNReal.ofReal ((p ^ (1 / q)) ^ n) := by
    have h1 : ∀ j ∈ J, (∫⁻ ω, (A j).indicator (fun _ => (1 : ℝ≥0∞)) (ψ ω) ^ q ∂P) ^ (1 / q) =
        ENNReal.ofReal (p ^ (1 / q)) := fun j _ => by
      have h2 : ∀ ω, (A j).indicator (fun _ => (1 : ℝ≥0∞)) (ψ ω) ^ q =
          {ω | ψ ω ∈ A j}.indicator (fun _ => 1) ω := fun ω => by
        by_cases h : ψ ω ∈ A j
        · rw [indicator_of_mem h, indicator_of_mem (s := {ω | ψ ω ∈ A j}) h, ENNReal.one_rpow]
        · rw [indicator_of_notMem h, indicator_of_notMem (s := {ω | ψ ω ∈ A j}) h,
            ENNReal.zero_rpow_of_pos (by linarith)]
      simp only [h2]
      rw [lintegral_indicator_const (hAψ j), one_mul, hPA,
        ENNReal.ofReal_rpow_of_nonneg hp0 hq0.le]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_map, Finset.card_range,
      ENNReal.ofReal_pow (by positivity)]
  rw [hR] at key
  have hL : P {ω | ψ ω ∈ crossingAt 0 1 (3 ^ n) 0} ≤
      ∫⁻ ω, ∏ j ∈ J, (A j).indicator (fun _ => (1 : ℝ≥0∞)) (ψ ω) ∂P := by
    rw [← lintegral_indicator_one hnψ]
    refine lintegral_mono fun ω => ?_
    by_cases h : ψ ω ∈ crossingAt 0 1 (3 ^ n) 0
    · refine indicator_le_self' (fun _ _ => zero_le) ω |>.trans (le_of_eq ?_)
      refine (Finset.prod_eq_one fun j hj => ?_).symm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      refine indicator_of_mem ?_ _
      refine (CrossingEvents.proof 0 1 (3 ^ n) 0 one_pos (one_le_pow₀ (by norm_num))).2.2.2
        _ _ 0 ?_ (by linarith [h3 (Nat.castEmbedding i : ℤ)]) ?_ le_rfl h
      · simpa using one_le_pow₀ (M₀ := ℝ) (a := 3) (n := i) (by norm_num)
      · have h4 : i + 1 ≤ n := Finset.mem_range.1 hi
        simp only [Nat.castEmbedding_apply, zpow_natCast, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by lia)
    · rw [indicator_of_notMem (s := {ω | ψ ω ∈ crossingAt 0 1 (3 ^ n) 0}) h]
      exact zero_le
  rw [crossProb, ite_eq_right (by lia), measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hL.trans key)

end PlanarASD
