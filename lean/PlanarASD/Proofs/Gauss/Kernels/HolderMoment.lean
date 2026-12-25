module

public import PlanarASD.Defs.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import PlanarASD.Proofs.Gauss.Chaining.GaussianChaining
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The exponential moment of the Hölder seminorm

The bound (4.5), proof of Lemma 4.2, in the form of a measurable
bound `N` of the Hölder seminorm on the square `[-1, 1]²` with `E exp (c N²) ≤ C`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarASD.Kernels

/-- From a Gaussian tail to an exponential moment. -/
theorem lintegral_exp_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → ℝ≥0∞} (hH : Measurable H) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 ≤ t →
      P {ω | ENNReal.ofReal t < H ω} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 8 * (H ω).toReal ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (c / 8) +
        C * Real.exp (c / 4) * (1 - Real.exp (-(c / 2)))⁻¹) := by
  set r := Real.exp (-(c / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let E : ℕ → Set Ω := fun k => {ω | ENNReal.ofReal k < H ω}
  have hE : ∀ k, MeasurableSet (E k) := fun k => measurableSet_lt measurable_const hH
  let a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (c / 8 * (k + 1) ^ 2))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c / 8 * (H ω).toReal ^ 2)) ≤
      ENNReal.ofReal (Real.exp (c / 8)) + ∑' k, (E k).indicator (fun _ => a k) ω := by
    intro ω
    rcases (ENNReal.toReal_nonneg (a := H ω)).eq_or_lt with h0 | h0
    · rw [← h0]
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
      simp; positivity
    · set N := (H ω).toReal with hN
      have hk : 0 < ⌈N⌉₊ := Nat.ceil_pos.2 h0
      have h1 : ((⌈N⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈N⌉₊ := by
        rw [Nat.cast_sub hk]; simp
      have h2 : ((⌈N⌉₊ - 1 : ℕ) : ℝ) < N := by
        have := Nat.ceil_lt_add_one h0.le; linarith
      have hmem : ω ∈ E (⌈N⌉₊ - 1) := by
        change ENNReal.ofReal _ < H ω
        have hfin : H ω ≠ ∞ := fun e => by rw [hN, e] at h0; simp at h0
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff h0).2 h2
      refine le_trans ?_ (le_trans (ENNReal.le_tsum (⌈N⌉₊ - 1)) le_add_self)
      rw [indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [h1]
      have := Nat.le_ceil N
      gcongr
  have hgeo := summable_geometric_of_lt_one hr0.le hr1
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (measurable_const.indicator (hE k)).aemeasurable,
    ENNReal.ofReal_add (Real.exp_pos _).le
      (mul_nonneg (by positivity) (inv_nonneg.2 (by linarith)))]
  refine add_le_add le_rfl ?_
  rw [← tsum_geometric_of_lt_one hr0.le hr1, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hgeo.mul_left _)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [lintegral_indicator_const (hE k)]
  refine (mul_le_mul_right (h k (Nat.cast_nonneg k)) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hr, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  nlinarith [sq_nonneg ((k : ℝ) - 1), mul_le_mul_of_nonneg_left hk hc.le]

/-- (4.5) as an exponential moment, uniformly in the exponents. -/
theorem exists_holder_moment {b : ℝ} (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ β β' : ℝ, b ≤ β → β + b ≤ β' → β' ≤ 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → C(Plane, ℝ)), Measurable G →
        IsGaussianProcess (fun x ω => G ω x) P → (∀ x, ∫ ω, G ω x ∂P = 0) →
        ∀ a : ℝ, 0 < a →
          (∀ x y : Plane, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
            ∫ ω, (G ω x - G ω y) ^ 2 ∂P ≤ a ^ 2 * ‖x - y‖ ^ (2 * β')) →
          ∃ N : Ω → ℝ, Measurable N ∧ (∀ ω, 0 ≤ N ω) ∧
            (∀ᵐ ω ∂P, ∀ x y : Plane, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
              |G ω x - G ω y| ≤ a * N ω * ‖x - y‖ ^ β) ∧
            ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨c, C, hc, main⟩ := GaussianChaining.proof b hb
  have hr1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨c / 8, _, by positivity, add_nonneg (Real.exp_pos (c / 8)).le
    (mul_nonneg (mul_nonneg (le_max_right C 0) (Real.exp_pos (c / 4)).le)
      (inv_nonneg.2 (sub_nonneg.2 hr1.le))), ?_⟩
  intro β β' hβ hββ' hβ' Ω _ P G hGm hG h0 a ha hinc
  have := hG.isProbabilityMeasure
  have hβ0 : 0 < β := hb.trans_le hβ
  have hev : ∀ x : Plane, Measurable fun ω => G ω x := fun x =>
    (continuous_eval_const x).measurable.comp hGm
  set T : Set Plane := {x | ∀ i, |x i| ≤ 1} with hT
  obtain ⟨D, hDT, hDc, hTD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset
  let q : Plane × Plane → Ω → ℝ≥0∞ := fun p ω =>
    ENNReal.ofReal (|G ω p.1 - G ω p.2| / (a * ‖p.1 - p.2‖ ^ β))
  let H : Ω → ℝ≥0∞ := fun ω => ⨆ p ∈ D ×ˢ D, q p ω
  have hH : Measurable H := by
    refine Measurable.biSup _ (hDc.prod hDc) fun p _ => ?_
    have h1 := hev p.1
    have h2 := hev p.2
    fun_prop
  have htail : ∀ t : ℝ, 0 ≤ t → P {ω | ENNReal.ofReal t < H ω} ≤
      ENNReal.ofReal (max C 0 * Real.exp (-c * t ^ 2)) := by
    intro t ht
    refine le_trans (measure_mono fun ω hω => ?_)
      ((main β β' hβ hββ' hβ' Ω P (fun x ω => G ω x) hG h0 (fun ω => (G ω).continuous) a ha hinc t
        ht).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
    obtain ⟨p, hp⟩ := lt_iSup_iff.1 (show ENNReal.ofReal t < ⨆ p ∈ D ×ˢ D, q p ω from hω)
    obtain ⟨hpD, hp⟩ := lt_iSup_iff.1 hp
    have hp' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hp
    have hne : 0 < a * ‖p.1 - p.2‖ ^ β := by
      by_contra h
      have : a * ‖p.1 - p.2‖ ^ β = 0 := le_antisymm (not_lt.1 h) (by positivity)
      rw [this, div_zero] at hp'
      linarith
    refine ⟨p.1, p.2, hDT hpD.1, hDT hpD.2, ?_⟩
    rw [lt_div_iff₀ hne] at hp'
    calc a * t * ‖p.1 - p.2‖ ^ β = t * (a * ‖p.1 - p.2‖ ^ β) := by ring
      _ < _ := hp'
  have hfin : ∀ᵐ ω ∂P, H ω ≠ ∞ := by
    have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (max C 0 * Real.exp (-c * (n : ℝ) ^ 2)))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      have key : Filter.Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) Filter.atTop
          (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) ?_)
        exact (Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
      have := key.const_mul (max C 0)
      rwa [mul_zero] at this
    have : P {ω | ¬H ω ≠ ∞} = 0 := by
      refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
      refine (measure_mono fun ω hω => ?_).trans (htail n (Nat.cast_nonneg n))
      have : H ω = ∞ := by simpa using hω
      change _ < H ω
      rw [this]; exact ENNReal.ofReal_lt_top
    exact this
  refine ⟨fun ω => (H ω).toReal, hH.ennreal_toReal, fun ω => ENNReal.toReal_nonneg, ?_,
    lintegral_exp_sq_le hH hc (le_max_right _ _) htail⟩
  filter_upwards [hfin] with ω hω x y hx hy
  -- the bound holds on a dense set, and both sides are continuous
  have hcl : IsClosed {p : Plane × Plane |
      |G ω p.1 - G ω p.2| ≤ a * (H ω).toReal * ‖p.1 - p.2‖ ^ β} := by
    refine isClosed_le (by fun_prop) (continuous_const.mul ?_)
    exact (continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hβ0.le
  have hsub : D ×ˢ D ⊆ {p : Plane × Plane |
      |G ω p.1 - G ω p.2| ≤ a * (H ω).toReal * ‖p.1 - p.2‖ ^ β} := by
    intro p hp
    have h1 : q p ω ≤ H ω := le_iSup₂ (f := fun p (_ : p ∈ D ×ˢ D) => q p ω) p hp
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hω).1 h1
    rcases eq_or_ne p.1 p.2 with h | h
    · change |G ω p.1 - G ω p.2| ≤ _
      rw [h, sub_self, abs_zero]
      positivity
    · have : 0 < a * ‖p.1 - p.2‖ ^ β :=
        mul_pos ha (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) _)
      rw [div_le_iff₀ this] at h2
      exact h2.trans (le_of_eq (by ring))
  have hmem : (x, y) ∈ closure (D ×ˢ D) := by
    rw [closure_prod_eq]; exact ⟨hTD hx, hTD hy⟩
  exact closure_minimal hsub hcl hmem

/-- Polynomial moments from an exponential moment. -/
theorem pow_le_exp_sq {c : ℝ} (hc : 0 < c) (q : ℕ) (x : ℝ) :
    x ^ q ≤ (1 + q.factorial / c ^ q) * Real.exp (c * x ^ 2) := by
  have h1 : x ^ q ≤ 1 + (x ^ 2) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [sq_nonneg (x ^ q - 1)]
  have h2 := Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) q
  have h3 : (x ^ 2) ^ q = q.factorial / c ^ q * ((c * x ^ 2) ^ q / q.factorial) := by
    rw [mul_pow]; field_simp
  have h4 : 1 ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
  rw [h3] at h1
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q.factorial : ℝ) / c ^ q by positivity)
  linarith

end PlanarASD.Kernels
