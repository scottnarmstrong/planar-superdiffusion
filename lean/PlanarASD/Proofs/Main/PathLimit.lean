module

public import PlanarASD.Proofs.Main.PathReturn
public import PlanarASD.Proofs.Main.MotionMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The limit (1.14) for the particle that starts from the origin, §3.4, for one family of
laws: the path does not run ahead, and it does not come back. Here `β = 1/z`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- The lemma of Borel and Cantelli for bounds that hold from some index on. -/
theorem ae_eventually_notMem_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ℕ → Set Ω} {c : ℕ → ℝ} (hc : Summable c)
    (h : ∀ᶠ k in atTop, μ (s k) ≤ ENNReal.ofReal (c k)) : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ s k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 : ∑' k, μ (s (k + N)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ((summable_nat_add_iff N).2 hc).tsum_ofReal_ne_top ?_
    exact ENNReal.tsum_le_tsum fun k => hN _ (by omega)
  filter_upwards [ae_eventually_notMem h1] with x hx
  obtain ⟨M, hM⟩ := eventually_atTop.1 hx
  refine eventually_atTop.2 ⟨M + N, fun k hk => ?_⟩
  have := hM (k - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem summable_two_pow_rpow {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ => ((2 : ℝ) ^ k) ^ (-a) := by
  have h : (fun k : ℕ => ((2 : ℝ) ^ k) ^ (-a)) = fun k : ℕ => ((2 : ℝ) ^ (-a)) ^ k := by
    funext k
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, mul_comm]
  rw [h]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

theorem tendsto_two_pow : Tendsto (fun k : ℕ => (2 : ℝ≥0) ^ k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

/-- Large times lie between two consecutive powers of two with large exponents. -/
theorem eventually_dyadic {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ k, p k ∧ p (k + 1) ∧ (2 : ℝ≥0) ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((2 : ℝ≥0) ^ K)] with t ht
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans ht) one_lt_two
  have hk : K < k + 1 := (pow_lt_pow_iff_right₀ one_lt_two).1 (ht.trans_lt h2)
  exact ⟨k, hK k (by omega), hK _ (by omega), h1, h2.le⟩

variable {L : Kernel Plane Path}

/-- The path does not run ahead, §3.4. -/
theorem ae_ahead {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (h : ∀ᶠ t : ℝ≥0 in atTop, L 0 {x | ∃ s ≤ t, (t : ℝ) ^ (β + ε) ≤ ‖x s - 0‖} ≤
      ENNReal.ofReal (t : ℝ)⁻¹) :
    ∀ᵐ x ∂L 0, ∀ᶠ t : ℝ≥0 in atTop, ‖x t‖ ≤ (t : ℝ) ^ (β + 2 * ε) := by
  have h1 := tendsto_two_pow.eventually h
  have hc : Summable fun k : ℕ => (((2 : ℝ≥0) ^ k : ℝ≥0) : ℝ)⁻¹ := by
    refine (summable_two_pow_rpow one_pos).congr fun k => ?_
    push_cast
    rw [Real.rpow_neg_one]
  filter_upwards [ae_eventually_notMem_of_le hc h1] with x hx
  filter_upwards [eventually_dyadic hx,
    eventually_mul_rpow_le ((2 : ℝ) ^ (β + ε)) (β + ε) (β + 2 * ε) (by linarith)] with t ht h2
  obtain ⟨k, -, hk, h3, h4⟩ := ht
  have h5 : ‖x t‖ < (((2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ (β + ε) := by
    by_contra hcon
    exact hk ⟨t, h4, by simpa using hcon⟩
  have h6 : (((2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ≤ 2 * t := by
    have : (2 : ℝ≥0) ^ (k + 1) ≤ 2 * t := by rw [pow_succ']; gcongr
    exact_mod_cast this
  calc ‖x t‖ ≤ (2 * (t : ℝ)) ^ (β + ε) := h5.le.trans (by gcongr)
    _ = (2 : ℝ) ^ (β + ε) * (t : ℝ) ^ (β + ε) := Real.mul_rpow two_pos.le t.2
    _ ≤ _ := h2

/-- The small number `ε'` of §3.4. -/
@[expose] noncomputable def returnGap (β ε : ℝ) : ℝ := (2 - 1 / β) * ε / 12

/-- The probability of a visit to the small disk, §3.4. -/
theorem return_prob_le [IsMarkovKernel L]
    (hM : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → L x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, L (ω s) B ∂(L x))
    {β ε : ℝ} (hβ : 1 / 2 < β) (hε : 0 < ε) (hεβ : ε < β)
    (hexit : ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane, ‖y‖ ≤ (t : ℝ) ^ β →
      L y {x | ∃ s ≤ t, (t : ℝ) ^ (β + returnGap β ε) ≤ ‖x s - y‖} ≤ ENNReal.ofReal (t : ℝ)⁻¹)
    (hocc : ∀ᶠ k : ℕ in atTop, ∫⁻ s in Icc ((2 : ℝ) ^ k) (4 * 2 ^ k),
        L 0 {x | ‖x s.toNNReal‖ ≤ ((2 : ℝ) ^ k) ^ (β - ε + 2 * returnGap β ε)} ≤
      ENNReal.ofReal (((2 : ℝ) ^ k) ^
        (2 * (β - ε + 2 * returnGap β ε) + 1 - 2 * β + 2 * returnGap β ε))) :
    ∀ᶠ k : ℕ in atTop,
      L 0 {x | ∃ s ∈ Icc ((2 : ℝ≥0) ^ k) (2 * 2 ^ k), ‖x s‖ < ((2 : ℝ) ^ k) ^ (β - ε)} ≤
        ENNReal.ofReal (2 * ((2 : ℝ) ^ k) ^ (-(6 * returnGap β ε))) := by
  have hβ0 : 0 < β := by linarith
  have hz : 1 / β < 2 := by rw [div_lt_iff₀ hβ0]; linarith
  set η := returnGap β ε with hη
  have hη0 : 0 < η := by
    rw [hη, returnGap]
    have : 0 < 2 - 1 / β := by linarith
    positivity
  have hηε : 12 * η = 2 * ε - ε / β := by rw [hη, returnGap]; ring
  have ha : 0 < 1 - ε / β := by rw [sub_pos, div_lt_one hβ0]; exact hεβ
  have hεβ' : 0 < ε / β := by positivity
  have hht : Tendsto (fun t : ℝ≥0 => t ^ (1 - ε / β)) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using tendsto_nnreal_rpow ha
  have E1 := tendsto_two_pow.eventually (hht.eventually hexit)
  have E2 := tendsto_two_pow.eventually (hht.eventually (eventually_ge_atTop 2))
  have E3 := tendsto_two_pow.eventually
    (eventually_mul_rpow_le 2 (β - ε + η) (β - ε + 2 * η) (by linarith))
  filter_upwards [E1, E2, E3, hocc] with k h1 h2 h3 h4
  set T : ℝ≥0 := 2 ^ k with hTdef
  have hTc : ((2 : ℝ) ^ k) = (T : ℝ) := by rw [hTdef]; push_cast; rfl
  rw [hTc] at h4 ⊢
  have hT1 : (1 : ℝ≥0) ≤ T := one_le_pow₀ one_le_two
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) < T := by linarith
  set h : ℝ≥0 := T ^ (1 - ε / β) with hh
  have hhc : (h : ℝ) = (T : ℝ) ^ (1 - ε / β) := by rw [hh, NNReal.coe_rpow]
  have hh0 : (0 : ℝ) < h := by rw [hhc]; positivity
  have hhT : h ≤ 2 * T := by
    have : (h : ℝ) ≤ T := by
      rw [hhc]
      exact (Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)).trans (Real.rpow_one _).le
    have h' : h ≤ T := by exact_mod_cast this
    exact h'.trans (by rw [two_mul]; exact le_self_add)
  have e1 : (h : ℝ) ^ β = (T : ℝ) ^ (β - ε) := by
    rw [hhc, ← Real.rpow_mul hT0.le]; congr 1; field_simp
  have e2 : (h : ℝ) ^ (β + η) ≤ (T : ℝ) ^ (β - ε + η) := by
    rw [hhc, ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1' ?_
    have : (1 - ε / β) * (β + η) = β - ε + η - ε / β * η := by field_simp; ring
    rw [this]
    have : 0 < ε / β * η := by positivity
    linarith
  have hstay : ∀ y : Plane, ‖y‖ < (T : ℝ) ^ (β - ε) →
      2⁻¹ ≤ L y (staysNear h ((T : ℝ) ^ (β - ε + 2 * η))) := by
    intro y hy
    set A : Set Path := {x | ∃ s ≤ h, (h : ℝ) ^ (β + η) ≤ ‖x s - y‖} with hA
    have hA1 : L y A ≤ 2⁻¹ := by
      refine (h1 y (by rw [e1]; exact hy.le)).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (2 : ℝ) ≤ h := by exact_mod_cast h2
      gcongr
    have hsub : Aᶜ ⊆ staysNear h ((T : ℝ) ^ (β - ε + 2 * η)) := by
      intro x hx s hs
      have h5 : ‖x s - y‖ < (h : ℝ) ^ (β + η) := by
        by_contra hcon
        exact hx ⟨s, hs, not_lt.1 hcon⟩
      have h6 : (T : ℝ) ^ (β - ε) ≤ (T : ℝ) ^ (β - ε + η) :=
        Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
      have h7 : ‖x s‖ ≤ ‖x s - y‖ + ‖y‖ := by simpa using norm_add_le (x s - y) y
      linarith
    refine le_trans ?_ (measure_mono hsub)
    have h8 : (1 : ℝ≥0∞) ≤ L y A + L y Aᶜ := by
      rw [← measure_univ (μ := L y)]; exact measure_univ_le_add_compl A
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - L y A := by gcongr
      _ ≤ _ := tsub_le_iff_left.2 h8
  have hret := return_bound hM (by positivity : 0 < T) hhT hstay
  set p := L 0 {x : Path | ∃ s ∈ Icc T (2 * T), ‖x s‖ < (T : ℝ) ^ (β - ε)} with hp
  have hpt : p ≠ ∞ := measure_ne_top _ _
  have h9 := hret.trans h4
  rw [← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hh0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h9
  rw [← ENNReal.ofReal_toReal hpt]
  refine ENNReal.ofReal_le_ofReal ?_
  have h10 : (T : ℝ) ^ (2 * (β - ε + 2 * η) + 1 - 2 * β + 2 * η) =
      h * (T : ℝ) ^ (-(6 * η)) := by
    rw [hhc, ← Real.rpow_add hT0]; congr 1; linarith
  rw [h10] at h9
  have := le_of_mul_le_mul_left h9 hh0
  linarith

/-- The path does not come back, §3.4. -/
theorem ae_back {β ε : ℝ} (hε : 0 < ε) (hεβ : ε < β) (hη : 0 < returnGap β ε)
    (h : ∀ᶠ k : ℕ in atTop,
      L 0 {x | ∃ s ∈ Icc ((2 : ℝ≥0) ^ k) (2 * 2 ^ k), ‖x s‖ < ((2 : ℝ) ^ k) ^ (β - ε)} ≤
        ENNReal.ofReal (2 * ((2 : ℝ) ^ k) ^ (-(6 * returnGap β ε)))) :
    ∀ᵐ x ∂L 0, ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ) ^ (β - 2 * ε) ≤ ‖x t‖ := by
  have hc := (summable_two_pow_rpow (a := 6 * returnGap β ε) (by positivity)).mul_left 2
  filter_upwards [ae_eventually_notMem_of_le hc h] with x hx
  filter_upwards [eventually_dyadic hx,
    eventually_mul_rpow_le ((2 : ℝ) ^ (β - ε)) (β - 2 * ε) (β - ε) (by linarith)] with t ht h2
  obtain ⟨k, hk, -, h3, h4⟩ := ht
  have h5 : ((2 : ℝ) ^ k) ^ (β - ε) ≤ ‖x t‖ := by
    by_contra hcon
    exact hk ⟨t, ⟨h3, by rwa [← pow_succ']⟩, not_le.1 hcon⟩
  have h6 : (t : ℝ) ≤ 2 * 2 ^ k := by
    rw [← pow_succ']; exact_mod_cast h4
  have h7 : (t : ℝ) ^ (β - ε) ≤ (2 : ℝ) ^ (β - ε) * ((2 : ℝ) ^ k) ^ (β - ε) := by
    rw [← Real.mul_rpow two_pos.le (by positivity)]
    exact Real.rpow_le_rpow t.2 h6 (by linarith)
  exact (le_of_mul_le_mul_left (h2.trans h7) (by positivity)).trans h5

/-- The paths with (1.14) and `x = 0`, written with countably many closed conditions. -/
@[expose] def goodPaths (β : ℝ) : Set Path :=
  {x | ∀ n : ℕ, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) + 1 ≤ t →
    (t : ℝ) ^ (β - 1 / ((n : ℝ) + 1)) ≤ ‖x t‖ ∧ ‖x t‖ ≤ (t : ℝ) ^ (β + 1 / ((n : ℝ) + 1))}

theorem measurableSet_goodPaths (β : ℝ) : MeasurableSet (goodPaths β) := by
  simp only [goodPaths, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
  refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hc : Continuous fun x : Path => ‖x t‖ := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem goodPaths_tendsto {β : ℝ} {x : Path} (hx : x ∈ goodPaths β) :
    Tendsto (fun t : ℝ≥0 => Real.log ‖x t‖ / Real.log t) atTop (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx n
  filter_upwards [eventually_ge_atTop ((N : ℝ≥0) + 1), eventually_gt_atTop 1] with t h1 h2
  obtain ⟨h3, h4⟩ := hN t h1
  have ht : (1 : ℝ) < t := by exact_mod_cast h2
  have ht0 : (0 : ℝ) < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hp : 0 < (t : ℝ) ^ (β - 1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos ht0 _
  have h5 := Real.log_le_log hp h3
  have h6 := Real.log_le_log (hp.trans_le h3) h4
  rw [Real.log_rpow ht0] at h5 h6
  rw [Real.dist_eq, abs_lt]
  have h7 := (le_div_iff₀ hl).2 h5
  have h8 := (div_le_iff₀ hl).2 h6
  constructor <;> linarith

/-- The step sizes in the countable families of `ε`. -/
@[expose] noncomputable def pathStep (β : ℝ) (n : ℕ) : ℝ := min (1 / ((n : ℝ) + 1) / 2) (β / 2)

theorem pathStep_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < pathStep β n :=
  lt_min (by positivity) (by positivity)

theorem mem_goodPaths {β : ℝ} {x : Path}
    (h1 : ∀ n, ∀ᶠ t : ℝ≥0 in atTop, ‖x t‖ ≤ (t : ℝ) ^ (β + 2 * pathStep β n))
    (h2 : ∀ n, ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ) ^ (β - 2 * pathStep β n) ≤ ‖x t‖) :
    x ∈ goodPaths β := by
  intro n
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((h1 n).and (h2 n))
  obtain ⟨N, hN⟩ := exists_nat_ge a
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := ha t ((hN.trans le_self_add).trans ht)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast le_add_self.trans ht
  have hs : 2 * pathStep β n ≤ 1 / ((n : ℝ) + 1) := by
    have : pathStep β n ≤ 1 / ((n : ℝ) + 1) / 2 := min_le_left _ _
    linarith
  exact ⟨(Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans h4,
    h3.trans (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))⟩

end PlanarASD
