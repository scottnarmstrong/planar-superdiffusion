module

public import PlanarASD.Proofs.Process.Whole.KilledLaw
public import PlanarASD.Proofs.Process.Whole.SquareResolvent
import PlanarASD.Proofs.Process.Whole.Agree
import PlanarASD.Proofs.Process.ExitTimes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The resolvent of the survival probability is almost a subsolution

Tool for the proof of Proposition 12.4. With
`v x = ∫₀^∞ e^{-λt} 𝐏^x[t < τ_V] dt`, the Markov property at time `t` gives
`v ≤ t + e^{-λt} K_t v + c t²/λ` in `V` for the kernels `K` of a large square that lose at most the
mass `c t²` there, and the average over exponential times gives the hypothesis of
`subsolution_of_approx`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- `∫₀^∞ e^{-λt} 𝐏^x[t < τ_V] dt`. -/
@[expose] noncomputable def survival (P : Kernel Plane Path) (V : Set Plane) (lam : ℝ)
    (x : Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * P x (stays V t.toNNReal)

theorem lintegral_exp {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) = ENNReal.ofReal (1 / lam) := by
  have h1 := integrable_exp hlam 1
  simp only [mul_one] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun t => (Real.exp_pos _).le)]
  congr 1
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp [neg_div_neg_eq]

/-- The moments of an exponential time. -/
theorem integral_pow_exp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t => t ^ n * Real.exp (-b * t)) (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-b * t) = (1 / b) ^ (n + 1) * n.factorial := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := b) (by positivity) hb
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h1
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-b * t) = (1 / b) ^ (n + 1) * n.factorial := by
    simp only [neg_mul]
    rw [h1]
    norm_cast
  refine ⟨?_, h2⟩
  by_contra h3
  rw [integral_undef h3] at h2
  have : 0 < (1 / b) ^ (n + 1) * (n.factorial : ℝ) := by positivity
  linarith

variable {P : Kernel Plane Path} {V : Set Plane} {lam : ℝ}

namespace IsMarkovFamily

theorem measurable_survival (h : IsMarkovFamily P) (hV : IsOpen V) :
    Measurable (survival P V lam) := by
  have h1 : Measurable fun q : ℝ × Plane =>
      ENNReal.ofReal (Real.exp (-lam * q.1)) * P q.2 (stays V q.1.toNNReal) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_fst.const_mul (-lam)))).mul (h.measurable_stays hV)
  exact h1.lintegral_prod_left'

theorem survival_le (h : IsMarkovFamily P) (hlam : 0 < lam) (x : Plane) :
    survival P V lam x ≤ ENNReal.ofReal (1 / lam) := by
  have := h.isMarkovKernel
  rw [← lintegral_exp hlam]
  exact lintegral_mono fun t => mul_le_of_le_one_right' prob_le_one

theorem survival_off (h : IsMarkovFamily P) {x : Plane} (hx : x ∉ V) :
    survival P V lam x = 0 := by
  have h1 : ∀ t : ℝ, P x (stays V t.toNNReal) = 0 := fun t => by
    rw [← killedLaw_univ, h.off _ hx, Measure.coe_zero, Pi.zero_apply]
  simp only [survival, h1, mul_zero, lintegral_zero]

/-- The Markov property at time `t`. -/
theorem survival_step (h : IsMarkovFamily P) (hV : IsOpen V) (hlam : 0 < lam) (x : Plane)
    {t : ℝ} (ht : 0 < t) : survival P V lam x ≤ ENNReal.ofReal t +
      ENNReal.ofReal (Real.exp (-lam * t)) *
        ∫⁻ y, survival P V lam y ∂(killedLaw P V t.toNNReal x) := by
  have := h.isMarkovKernel
  have hsplit : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.le).symm
  rw [survival, hsplit]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∫⁻ _ in Ioc 0 t, 1 := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          refine mul_le_one' ?_ prob_le_one
          rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
          nlinarith [hr.1]
      _ = _ := by simp
  · set F : ℝ → ℝ≥0∞ := fun r =>
      ENNReal.ofReal (Real.exp (-lam * r)) * P x (stays V r.toNNReal) with hF
    have h1 : ∫⁻ r in Ioi t, F r = ∫⁻ r in Ioi 0, F (r + t) := by
      have h2 := (measurePreserving_add_right volume t).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight t) F (Ioi t)
      rw [← h2]
      simp
    have hSm : Measurable fun q : ℝ × Plane =>
        ENNReal.ofReal (Real.exp (-lam * q.1)) * P q.2 (stays V q.1.toNNReal) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_fst.const_mul (-lam)))).mul (h.measurable_stays hV)
    have hfin : IsFiniteMeasure (killedLaw P V t.toNNReal x) :=
      ⟨(h.univ_le_one _ x).trans_lt ENNReal.one_lt_top⟩
    have h3 : ∀ r ∈ Ioi (0 : ℝ), F (r + t) = ENNReal.ofReal (Real.exp (-lam * t)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-lam * r)) * P y (stays V r.toNNReal)
          ∂(killedLaw P V t.toNNReal x) := by
      intro r hr
      have hr0 : 0 < r := hr
      have e1 : (r + t).toNNReal = t.toNNReal + r.toNNReal := by
        rw [add_comm r t, Real.toNNReal_add ht.le hr0.le]
      have e2 : -lam * (r + t) = -lam * t + -lam * r := by ring
      have h4 := h.killedLaw_add hV t.toNNReal r.toNNReal x MeasurableSet.univ
      simp only [killedLaw_univ] at h4
      rw [lintegral_const_mul _ (P.measurable_coe (measurableSet_stays hV _)), ← h4, hF]
      dsimp only
      rw [e1, e2, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    change ∫⁻ r in Ioi t, F r ≤ _
    rw [h1, setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, lintegral_lintegral_swap hSm.aemeasurable]
    rfl

theorem bm_survival (h : IsMarkovFamily P) (hV : IsOpen V) (hlam : 0 < lam) :
    BM fun x => (survival P V lam x).toReal :=
  ⟨(h.measurable_survival hV).ennreal_toReal, 1 / lam, fun x => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.survival_le hlam x)⟩

/-- The comparison with a kernel that loses little mass. -/
theorem survival_le_act (h : IsMarkovFamily P) (hV : IsOpen V) (hlam : 0 < lam) (x : Plane)
    {t : ℝ} (ht : 0 < t) {μ : Measure Plane} (hμ : μ ≤ (P x).map fun ω => ω t.toNNReal) {d : ℝ}
    (hd : 1 - (μ univ).toReal ≤ d) :
    (survival P V lam x).toReal ≤ t + Real.exp (-lam * t) *
      (∫ y, (survival P V lam y).toReal ∂μ) + d / lam := by
  have := h.isMarkovKernel
  set v : Plane → ℝ := fun y => (survival P V lam y).toReal with hv
  have hbm : BM v := h.bm_survival hV hlam
  have hprob : IsProbabilityMeasure ((P x).map fun ω : Path => ω t.toNNReal) :=
    ⟨by rw [Measure.map_apply (measurable_eval _) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ1 : μ univ ≤ 1 := (hμ univ).trans prob_le_one
  have : IsFiniteMeasure μ := ⟨hμ1.trans_lt ENNReal.one_lt_top⟩
  have htop : ∀ y, survival P V lam y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.survival_le hlam y)
  have hv0 : ∀ y, 0 ≤ v y := fun y => ENNReal.toReal_nonneg
  have hm := h.measurable_survival (lam := lam) hV
  -- the change of the measure
  have h1 : ∫⁻ y, ENNReal.ofReal lam * survival P V lam y ∂(killedLaw P V t.toNNReal x) ≤
      ∫⁻ y, ENNReal.ofReal lam * survival P V lam y ∂μ + (1 - μ univ) := by
    refine (lintegral_mono' (killedLaw_le _ x) le_rfl).trans
      (lintegral_le_add_sub hμ prob_le_one fun y => ?_)
    calc _ ≤ ENNReal.ofReal lam * ENNReal.ofReal (1 / lam) := by gcongr; exact h.survival_le hlam y
      _ = 1 := by
        rw [← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one]
  rw [lintegral_const_mul _ hm, lintegral_const_mul _ hm] at h1
  have hI : ∫⁻ y, survival P V lam y ∂μ = ENNReal.ofReal (∫ y, v y ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hbm.integrable μ) (ae_of_all _ hv0)]
    exact lintegral_congr fun y => (ENNReal.ofReal_toReal (htop y)).symm
  have hd1 : 1 - μ univ ≤ ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hd
  have hd0 : 0 ≤ d := by
    refine le_trans ?_ hd
    have := ENNReal.toReal_mono ENNReal.one_ne_top hμ1
    simpa using this
  have hI0 : 0 ≤ ∫ y, v y ∂μ := integral_nonneg hv0
  have h2 : ∫⁻ y, survival P V lam y ∂(killedLaw P V t.toNNReal x) ≤
      ENNReal.ofReal ((∫ y, v y ∂μ) + d / lam) := by
    have h3 : ENNReal.ofReal lam * ∫⁻ y, survival P V lam y ∂(killedLaw P V t.toNNReal x) ≤
        ENNReal.ofReal lam * ENNReal.ofReal ((∫ y, v y ∂μ) + d / lam) := by
      refine h1.trans ?_
      rw [hI, ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le, mul_add,
        mul_div_cancel₀ _ hlam.ne', ENNReal.ofReal_add (by positivity) hd0]
      gcongr
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hlam).ne' ENNReal.ofReal_ne_top).1 h3
  have h4 := (h.survival_step hV hlam x ht).trans (add_le_add le_rfl (mul_le_mul_right h2 _))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add ht.le (by positivity)] at h4
  have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h4
  refine h5.trans ?_
  have h6 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h7 : Real.exp (-lam * t) * (d / lam) ≤ d / lam :=
    mul_le_of_le_one_left (by positivity) h6
  rw [mul_add]
  linarith

/-- The hypothesis of `subsolution_of_approx`. -/
theorem survival_approx (h : IsMarkovFamily P) (hV : IsOpen V) (hlam : 0 < lam)
    {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane} {K : ℝ → Kernel Plane Plane}
    (hK : IsSquareKernel ν ψ (openSquare z l) K)
    (hKP : ∀ t : ℝ≥0, 0 < t → ∀ y, K t y ≤ (P y).map fun ω => ω t) {c : ℝ}
    {x : Plane} (hx : ∀ t, 0 < t → 1 - (K t x univ).toReal ≤ c * t ^ 2) {b : ℝ} (hb : 0 < b) :
    b * ((survival P V lam x).toReal -
      lap K (lam + b) (fun y => b * (survival P V lam y).toReal) x) ≤ 1 + 2 * c / lam / b := by
  set v : Plane → ℝ := fun y => (survival P V lam y).toReal with hv
  have hbm : BM v := h.bm_survival hV hlam
  obtain ⟨i0, e0⟩ := integral_pow_exp hb 0
  obtain ⟨i1, e1⟩ := integral_pow_exp hb 1
  obtain ⟨i2, e2⟩ := integral_pow_exp hb 2
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    mul_one] at i0 e0
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at i1 e1
  have i3 := hK.integrable_lap (add_pos hlam hb) hbm x
  have e3 : lap K (lam + b) (fun y => b * v y) x =
      b * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam + b) * t) * ∫ y, v y ∂(K t x) := by
    simp only [lap, integral_const_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have key : ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * v x ≤
      ∫ t in Ioi (0 : ℝ), (t * Real.exp (-b * t) +
        Real.exp (-(lam + b) * t) * (∫ y, v y ∂(K t x)) +
        c / lam * (t ^ 2 * Real.exp (-b * t))) := by
    refine setIntegral_mono_on (i0.mul_const _) ((i1.add i3).add (i2.const_mul _))
      measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hKt := hKP t.toNNReal (Real.toNNReal_pos.2 ht0) x
    rw [Real.coe_toNNReal t ht0.le] at hKt
    have h1 := h.survival_le_act hV hlam x ht0 hKt (hx t ht0)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b * t)).le
    refine h2.trans (le_of_eq ?_)
    have e : Real.exp (-(lam + b) * t) = Real.exp (-b * t) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have i4 : Integrable (fun t => t * Real.exp (-b * t) +
      Real.exp (-(lam + b) * t) * ∫ y, v y ∂(K t x)) (volume.restrict (Ioi 0)) := i1.add i3
  rw [integral_mul_const, e0, integral_add i4 (i2.const_mul _), integral_add i1 i3, e1,
    integral_const_mul, e2] at key
  rw [e3]
  set J := ∫ t in Ioi (0 : ℝ), Real.exp (-(lam + b) * t) * ∫ y, v y ∂(K t x)
  have h3 := mul_le_mul_of_nonneg_left key (sq_nonneg b)
  have h4 : b ^ 2 * (1 / b * v x) = b * v x := by field_simp
  have h5 : b ^ 2 * ((1 / b) ^ (1 + 1) + J + c / lam *
      ((1 / b) ^ (2 + 1) * (Nat.factorial 2 : ℕ))) =
      1 + b * (b * J) + 2 * c / lam / b := by
    simp only [Nat.factorial_two, Nat.cast_ofNat, one_div, inv_pow]
    field_simp
    ring
  rw [h4, h5] at h3
  linarith

end IsMarkovFamily

end PlanarASD.Whole
