module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Kernels.FieldMoment
import PlanarASD.Proofs.Gauss.Kernels.Increment
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Gauss.Kernels.Shell
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Continuity in `γ`, locally uniformly in probability

Proof of `StreamGammaLimit.Stmt` (used in the proof of Proposition 6.1). The
difference of the two fields is a field; its Hölder seminorm is bounded uniformly in `n`, and its
values tend to zero in `L²` by dominated convergence. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD

namespace Kernels

/-- The scale is positive at almost every point of the noise. -/
theorem ae_scale_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) :
    ∀ᵐ p ∂noiseMeasure μ, 0 < scale p := by
  have hm : MeasurableSet {p : NoisePoint | scale p ≤ 0} :=
    measurableSet_le measurable_scale measurable_const
  have h := lintegral_noise_le hμ (F := {p : NoisePoint | scale p ≤ 0}.indicator fun _ => 1)
    (measurable_const.indicator hm) (B := fun _ => 0) fun n u hu => by
      have : ∀ y, {p : NoisePoint | scale p ≤ 0}.indicator (fun _ => (1 : ℝ≥0∞)) (n, u, y) = 0 :=
        fun y => indicator_of_notMem (s := {p : NoisePoint | scale p ≤ 0})
          (not_le.2 (scale_mem hu y).1) _
      simp [this]
  rw [lintegral_indicator_const hm] at h
  have h0 : noiseMeasure μ {p | scale p ≤ 0} = 0 := by simpa using h
  rw [ae_iff]
  simpa using h0

/-- The variance of the difference of the fields for two exponents tends to zero. -/
theorem tendsto_gamma_variance {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : Plane → ℝ}
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℕ → ℝ} {γ₀ b : ℝ} (hb : 0 < b)
    (hb2 : b ≤ 1 - b) (hγ : ∀ᶠ n in atTop, γ n ∈ Icc b (1 - b)) (hγ₀ : γ₀ ∈ Icc b (1 - b))
    (hlim : Tendsto γ atTop (𝓝 γ₀)) (x : Plane) :
    Tendsto (fun n => ∫⁻ p, ENNReal.ofReal ((streamKernel (γ n) φ x p - streamKernel γ₀ φ x p) ^ 2)
      ∂noiseMeasure μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hinc⟩ := exists_increment_bound hφ hμ hb
  let D : NoisePoint → ℝ := fun p => φ ((scale p)⁻¹ • x - p.2.2) - φ ((scale p)⁻¹ • 0 - p.2.2)
  have hD : ∀ ρ p, streamKernel ρ φ x p = scale p ^ ρ * D p := fun ρ p => by
    simp only [streamKernel, shellKernel, D]; ring
  have hfin : ∀ ρ ∈ Icc b (1 - b),
      ∫⁻ p, ENNReal.ofReal (streamKernel ρ φ x p ^ 2) ∂noiseMeasure μ < ∞ := fun ρ hρ =>
    (hinc ρ hρ x 0).trans_lt ENNReal.ofReal_lt_top
  let G : NoisePoint → ℝ≥0∞ := fun p => 8 * ENNReal.ofReal (streamKernel b φ x p ^ 2) +
    8 * ENNReal.ofReal (streamKernel (1 - b) φ x p ^ 2)
  have hm : ∀ ρ, Measurable (streamKernel ρ φ x) := fun ρ => measurable_streamKernel hφ x
  have hG : ∫⁻ p, G p ∂noiseMeasure μ ≠ ∞ := by
    have m1 := hm b
    have m2 := hm (1 - b)
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    exact (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (hfin b ⟨le_rfl, hb2⟩),
      ENNReal.mul_lt_top (by simp) (hfin (1 - b) ⟨hb2, le_rfl⟩)⟩).ne
  rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂noiseMeasure μ by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence G
    (.of_forall fun n => (((hm _).sub (hm _)).pow_const 2).ennreal_ofReal) ?_ hG ?_
  · filter_upwards [hγ] with n hn
    filter_upwards [ae_scale_pos hμ] with p hp
    have key : ∀ ρ ∈ Icc b (1 - b), scale p ^ ρ ≤ scale p ^ b + scale p ^ (1 - b) := by
      intro ρ hρ
      rcases le_total 1 (scale p) with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h hρ.2).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hp.le _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hp h hρ.1).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hp.le _))
    simp only [G, hD]
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 := key _ hn
    have k2 := key _ hγ₀
    have p1 := Real.rpow_nonneg hp.le (γ n)
    have p2 := Real.rpow_nonneg hp.le γ₀
    set u := scale p ^ b
    set v := scale p ^ (1 - b)
    have h1 : (scale p ^ γ n - scale p ^ γ₀) ^ 2 ≤ (u + v) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    calc _ = (scale p ^ γ n - scale p ^ γ₀) ^ 2 * D p ^ 2 := by ring
      _ ≤ (u + v) ^ 2 * D p ^ 2 := by gcongr
      _ ≤ (8 * u ^ 2 + 8 * v ^ 2) * D p ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
      _ = _ := by ring
  · filter_upwards [ae_scale_pos hμ] with p hp
    simp only [hD]
    have h1 : Tendsto (fun n => scale p ^ γ n) atTop (𝓝 (scale p ^ γ₀)) :=
      (Real.continuousAt_const_rpow hp.ne').tendsto.comp hlim
    have h2 := (((h1.mul_const (D p)).sub_const (scale p ^ γ₀ * D p)).pow 2)
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    simpa [Function.comp_def] using h3

end Kernels

open Kernels

/-- Continuity in `γ`, for one noise, locally uniformly in probability. -/
theorem StreamGammaLimit.proof : StreamGammaLimit.Stmt := by
  intro φ μ _ hφ hμ Ω _ P _ W hW γ γ₀ _ hγ₀ hlim ψ ψ₀ hψ hψ₀ R δ hδ
  set b := min γ₀ (1 - γ₀) / 2 with hb
  have hmin : 0 < min γ₀ (1 - γ₀) := lt_min hγ₀.1 (sub_pos.2 hγ₀.2)
  have hb0 : 0 < b := half_pos hmin
  have hb1 : b < γ₀ := by linarith [min_le_left γ₀ (1 - γ₀)]
  have hb2 : γ₀ < 1 - b := by linarith [min_le_right γ₀ (1 - γ₀)]
  have hγ : ∀ᶠ n in atTop, γ n ∈ Icc b (1 - b) := hlim (Icc_mem_nhds hb1 hb2)
  obtain ⟨C, hC, hinc⟩ := exists_increment_bound hφ hμ hb0
  obtain ⟨c, K, hc, hK, hold⟩ := exists_field_holder (half_pos hb0)
  set s := 1 + |R| with hs
  have hs1 : 1 ≤ s := by linarith [abs_nonneg R]
  have hs0 : 0 < s := by linarith
  -- the difference is a field, with uniform increments
  let k : ℕ → Plane → NoisePoint → ℝ := fun n x p =>
    streamKernel (γ n) φ x p - streamKernel γ₀ φ x p
  let Y : ℕ → Ω → C(Plane, ℝ) := fun n ω => ψ n ω - ψ₀ ω
  have hY : ∀ n, IsFieldOf (k n) W P (Y n) := fun n =>
    ⟨continuous_sub.measurable.comp ((hψ n).measurable.prodMk hψ₀.measurable), fun x =>
      (NoiseInt.of_field (hψ n) x).sub hW (.of_field hψ₀ x)⟩
  set a := 1 + 36 * C * s ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hone : ∀ ρ ∈ Icc b (1 - b), ∀ r : ℝ, 0 ≤ r → r ≤ 3 →
      C * (s * r) ^ (2 * ρ) ≤ 9 * C * s ^ 2 * r ^ (2 * b) := by
    intro ρ hρ r hr0 hr3
    have h1 : s ^ (2 * ρ) ≤ s ^ 2 := by
      rw [← Real.rpow_natCast s 2]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith [hρ.2])
    have h2 : r ^ (2 * ρ) ≤ 9 * r ^ (2 * b) := by
      have h3 : (r / 3) ^ (2 * ρ) ≤ (r / 3) ^ (2 * b) :=
        Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity) (by linarith) (by linarith [hρ.1])
          fun _ h => by linarith [hρ.1]
      have h4 : (3 : ℝ) ^ (2 * ρ) ≤ 9 := by
        have : (3 : ℝ) ^ (2 * ρ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hρ.2])
        exact this.trans (by norm_num)
      calc r ^ (2 * ρ) = 3 ^ (2 * ρ) * (r / 3) ^ (2 * ρ) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
        _ ≤ 9 * (r / 3) ^ (2 * b) := by gcongr
        _ ≤ 9 * r ^ (2 * b) := by gcongr; linarith
    rw [Real.mul_rpow hs0.le hr0]
    calc C * (s ^ (2 * ρ) * r ^ (2 * ρ)) ≤ C * (s ^ 2 * (9 * r ^ (2 * b))) := by gcongr
      _ = _ := by ring
  have hkinc : ∀ n, γ n ∈ Icc b (1 - b) → ∀ x y : Plane,
      ∫⁻ p, ENNReal.ofReal ((k n (0 + s • x) p - k n (0 + s • y) p) ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (a ^ 2 * ‖x - y‖ ^ (2 * b)) ∨
          ¬ ((∀ i, |x i| ≤ 1) ∧ ∀ i, |y i| ≤ 1) := by
    intro n hn x y
    refine or_not_of_imp fun hxy => ?_
    have hr3 : ‖x - y‖ ≤ 3 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
      have h : ∀ i, |(x - y) i| ≤ 2 := fun i =>
        (abs_sub (x i) (y i)).trans (by linarith [hxy.1 i, hxy.2 i])
      simp only [Real.norm_eq_abs]
      nlinarith [h 0, h 1, abs_nonneg ((x - y) 0), abs_nonneg ((x - y) 1)]
    let d : ℝ → NoisePoint → ℝ := fun ρ p =>
      shellKernel ρ φ (s • x) p - shellKernel ρ φ (s • y) p
    have hd : ∀ ρ, Measurable (d ρ) := fun ρ =>
      (measurable_shellKernel hφ _).sub (measurable_shellKernel hφ _)
    have hb' : ∀ ρ ∈ Icc b (1 - b), ∫⁻ p, ENNReal.ofReal (d ρ p ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (9 * C * s ^ 2 * ‖x - y‖ ^ (2 * b)) := fun ρ hρ => by
      refine (hinc ρ hρ (s • x) (s • y)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs0.le]
      exact hone ρ hρ _ (norm_nonneg _) hr3
    have two : ∀ t : ℝ, ENNReal.ofReal (2 * t) = 2 * ENNReal.ofReal t := fun t => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc _ ≤ ∫⁻ p, (2 * ENNReal.ofReal (d (γ n) p ^ 2) + 2 * ENNReal.ofReal (d γ₀ p ^ 2))
          ∂noiseMeasure μ := by
          refine lintegral_mono fun p => ?_
          rw [← two, ← two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : k n (0 + s • x) p - k n (0 + s • y) p = d (γ n) p - d γ₀ p := by
            simp only [k, d, zero_add, streamKernel]; ring
          rw [e]
          nlinarith [sq_nonneg (d (γ n) p + d γ₀ p)]
      _ = 2 * ∫⁻ p, ENNReal.ofReal (d (γ n) p ^ 2) ∂noiseMeasure μ +
          2 * ∫⁻ p, ENNReal.ofReal (d γ₀ p ^ 2) ∂noiseMeasure μ := by
          have m1 := hd (γ n)
          have m2 := hd γ₀
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
      _ ≤ 2 * ENNReal.ofReal (9 * C * s ^ 2 * ‖x - y‖ ^ (2 * b)) +
          2 * ENNReal.ofReal (9 * C * s ^ 2 * ‖x - y‖ ^ (2 * b)) :=
          add_le_add (mul_le_mul_right (hb' _ hn) _) (mul_le_mul_right (hb' _ ⟨hb1.le, hb2.le⟩) _)
      _ = ENNReal.ofReal (36 * C * s ^ 2 * ‖x - y‖ ^ (2 * b)) := by
          rw [← two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : 0 ≤ 36 * C * s ^ 2 := by positivity
          nlinarith
  -- the probability is small for a fine net
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set M := (1 + (Nat.factorial 1 : ℝ) / c ^ 1) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε / 2 := by
    obtain ⟨e, he0, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    exact ⟨e, by exact_mod_cast he0, by simpa using he.le⟩
  -- a level for the seminorm, and then the mesh
  set L := M * K / ε' + 1 with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ a * L * η ^ (b / 2) ≤ δ / 2 := by
    refine ⟨(δ / 2 / (a * L)) ^ (b / 2)⁻¹, by positivity, ?_⟩
    rw [Real.rpow_inv_rpow (by positivity) (by positivity)]
    exact le_of_eq (by field_simp)
  obtain ⟨T, hT, hTf, hTc⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Plane) 1).totallyBounded η hη0
  have hpt : Tendsto (fun n => ∑ t ∈ hTf.toFinset, (∫⁻ ω, ENNReal.ofReal (Y n ω (s • t) ^ 2) ∂P) /
      ENNReal.ofReal ((δ / 2) ^ 2)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _t ∈ hTf.toFinset, 0 := Finset.sum_const_zero.symm
    rw [h0]
    refine tendsto_finsetSum _ fun t _ => ?_
    have h := tendsto_gamma_variance hφ hμ hb0 (hb1.le.trans hb2.le) hγ ⟨hb1.le, hb2.le⟩ hlim
      (s • t)
    have e : ∀ n, ∫⁻ ω, ENNReal.ofReal (Y n ω (s • t) ^ 2) ∂P = _ := fun n =>
      (NoiseInt.of_field (hY n) (s • t)).lintegral_sq hW
    simp_rw [e]
    have := ENNReal.Tendsto.div_const h (b := ENNReal.ofReal ((δ / 2) ^ 2))
      (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
    rwa [ENNReal.zero_div] at this
  have hYm : ∀ n x, Measurable fun ω => Y n ω x := fun n x =>
    (continuous_eval_const x).measurable.comp (hY n).measurable
  filter_upwards [hγ, (ENNReal.tendsto_nhds_zero.1 hpt) (ε / 2) (ENNReal.half_pos hε.ne')]
    with n hn hsum
  obtain ⟨N, hNm, hN0, hNb, hNe⟩ := hold (b / 2) b le_rfl (by linarith) (by linarith [hn.1, hn.2])
    hW (hY n) 0 s a ha0 (hkinc n hn)
  have hP1 : P {ω | L ≤ N ω} ≤ ε / 2 := by
    refine le_trans ?_ hε'
    have h1 : ∫⁻ ω, ENNReal.ofReal (N ω) ∂P ≤ ENNReal.ofReal (M * K) := by
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal M * ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hM0.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have := pow_le_exp_sq hc 1 (N ω)
            rwa [pow_one (N ω)] at this
        _ ≤ _ := by
            rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul hM0.le]
            exact mul_le_mul_right hNe _
    have h2 := (mul_meas_ge_le_lintegral (μ := P) hNm.ennreal_ofReal (ENNReal.ofReal L)).trans h1
    have h3 : {ω | ENNReal.ofReal L ≤ ENNReal.ofReal (N ω)} = {ω | L ≤ N ω} := by
      ext ω; exact ENNReal.ofReal_le_ofReal_iff (hN0 ω)
    rw [h3] at h2
    have h4 : P {ω | L ≤ N ω} ≤ ENNReal.ofReal (M * K) / ENNReal.ofReal L := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hL0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h2
    refine h4.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hL0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hL0, hL, mul_add, mul_div_cancel₀ _ hε'0.ne']
    linarith
  have hP2 : ∀ t : Plane, P {ω | δ / 2 ≤ |Y n ω (s • t)|} ≤
      (∫⁻ ω, ENNReal.ofReal (Y n ω (s • t) ^ 2) ∂P) / ENNReal.ofReal ((δ / 2) ^ 2) := fun t => by
    have h1 := mul_meas_ge_le_lintegral (μ := P)
      (((hYm n (s • t)).pow_const 2).ennreal_ofReal) (ENNReal.ofReal ((δ / 2) ^ 2))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans (mul_le_mul_right (measure_mono fun ω hω => ?_) _) h1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (Y n ω (s • t))]
    exact pow_le_pow_left₀ (by positivity) hω 2
  calc P {ω | ∃ x ∈ Metric.closedBall (0 : Plane) R, δ < |ψ n ω x - ψ₀ ω x|}
      ≤ P ({ω | L ≤ N ω} ∪ ⋃ t ∈ hTf.toFinset, {ω | δ / 2 ≤ |Y n ω (s • t)|}) := by
        refine measure_mono_ae ?_
        filter_upwards [hNb] with ω hω ⟨x, hx, hxδ⟩
        rw [mem_closedBall_zero_iff] at hx
        by_cases hL' : L ≤ N ω
        · exact Or.inl hL'
        refine Or.inr ?_
        have hx1 : ‖s⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_one₀ hs0]
          linarith [le_abs_self R]
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hTc (mem_closedBall_zero_iff.2 hx1))
        refine mem_iUnion₂.2 ⟨t, hTf.mem_toFinset.2 ht, ?_⟩
        have h1 := hω _ t hx1 (mem_closedBall_zero_iff.1 (hT ht))
        rw [zero_add, zero_add, smul_inv_smul₀ hs0.ne'] at h1
        have h2 : a * N ω * ‖s⁻¹ • x - t‖ ^ (b / 2) ≤ δ / 2 := by
          refine le_trans ?_ hη
          have h3 := (mem_ball_iff_norm.1 hxt).le
          have h4 := (not_le.1 hL').le
          have h5 := hN0 ω
          gcongr
        have h3 := abs_sub_abs_le_abs_sub (Y n ω x) (Y n ω (s • t))
        change δ / 2 ≤ |Y n ω (s • t)|
        have h6 : δ < |Y n ω x| := hxδ
        linarith
    _ ≤ P {ω | L ≤ N ω} + ∑ t ∈ hTf.toFinset, P {ω | δ / 2 ≤ |Y n ω (s • t)|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ε / 2 + ε / 2 := add_le_add hP1 ((Finset.sum_le_sum fun t _ => hP2 t).trans hsum)
    _ = ε := ENNReal.add_halves ε

end PlanarASD
