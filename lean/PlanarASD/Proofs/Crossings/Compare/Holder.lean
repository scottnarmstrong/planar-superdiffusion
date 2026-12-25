module

public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.Field
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PlanarASD.Proofs.Closing.Close3

/-! # The Hölder norm of the stream on a shell

The bound `‖ψ‖_{C^{γ/2}(B̄_4 ∖ B_{1/3})} ≤ M` of Lemma 6.12. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD.Compare

/-- The sets `{‖f - f 0‖_{C^β(K)} ≤ c}` are closed. -/
theorem measurableSet_holderNorm_le (β : ℝ) (K : Set Plane) (c : ℝ≥0∞) :
    MeasurableSet {f : C(Plane, ℝ) | holderNorm β K (fun x => f x - f 0) ≤ c} := by
  have h1 : LowerSemicontinuous fun f : C(Plane, ℝ) => ⨆ x ∈ K, ‖f x - f 0‖ₑ :=
    lowerSemicontinuous_biSup fun x _ => (continuous_enorm.comp
      ((continuous_eval_const (F := C(Plane, ℝ)) x).sub
        (continuous_eval_const 0))).lowerSemicontinuous
  have h2 : LowerSemicontinuous fun f : C(Plane, ℝ) =>
      ⨆ x ∈ K, ⨆ y ∈ K, ‖(f x - f 0) - (f y - f 0)‖ₑ / edist x y ^ β := by
    refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_biSup fun y _ => ?_
    refine Continuous.lowerSemicontinuous ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, enorm_zero, ENNReal.zero_div]
      exact continuous_const
    refine (ENNReal.continuous_div_const (edist x y ^ β) ?_).comp (continuous_enorm.comp
      (((continuous_eval_const (F := C(Plane, ℝ)) x).sub (continuous_eval_const 0)).sub
        ((continuous_eval_const y).sub (continuous_eval_const 0))))
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hxy (edist_eq_zero.1 h)
    · exact edist_ne_top x y h
  exact ((h1.add h2).isClosed_preimage c).measurableSet

/-- A tail bound from a square exponential moment. -/
private theorem exists_level {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ), Measurable N →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal C →
      P {ω | M < N ω} ≤ ENNReal.ofReal ε := by
  refine ⟨max 1 (Real.log (C / ε) / c), le_max_left _ _, fun {Ω} _ P N hN hint => ?_⟩
  set M := max 1 (Real.log (C / ε) / c) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hsub : {ω | M < N ω} ⊆
      {ω | ENNReal.ofReal (C / ε) ≤ ENNReal.ofReal (Real.exp (c * N ω ^ 2))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (div_pos hC hε)]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log (C / ε) ≤ M * c := (div_le_iff₀ hc).1 (le_max_right _ _)
    have h2 : M ≤ N ω ^ 2 := by
      have h3 : M < N ω := hω
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  have hmk := mul_meas_ge_le_lintegral (μ := P)
    (f := fun ω => ENNReal.ofReal (Real.exp (c * N ω ^ 2))) (by fun_prop)
    (ENNReal.ofReal (C / ε))
  have h0 : ENNReal.ofReal (C / ε) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hC hε
  refine (measure_mono hsub).trans ?_
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmk.trans (hint.trans ?_))
  rw [← ENNReal.ofReal_mul (div_pos hC hε).le, div_mul_cancel₀ _ hε.ne']

/-- The norm of `ψ - ψ 0` in `C^{γ/2}(B̄_4 ∖ B_{1/3})` is bounded with high probability, uniformly
in `γ`. -/
theorem exists_holder_level (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) (a b : ℝ) (ha : 0 < a) (hb : b < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      P {ω | ¬ holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => ψ ω x - ψ ω 0) ≤
        ENNReal.ofReal M} ≤ ENNReal.ofReal ε := by
  set b₀ : ℝ := min (a / 2) (1 - b) with hb₀
  have hb₀0 : 0 < b₀ := lt_min (half_pos ha) (sub_pos.mpr hb)
  obtain ⟨c, C, hc, hhol⟩ := StreamHolder.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨M, hM1, hM⟩ := exists_level (C := max C 1) hc (lt_max_of_lt_right one_pos) hε
  have hM0 : 0 < M := one_pos.trans_le hM1
  refine ⟨8 * M, by positivity, fun γ hγ Ω _ P _ ψ hψ => ?_⟩
  have h1 := min_le_left (a / 2) (1 - b)
  have h2 := min_le_right (a / 2) (1 - b)
  have hγ1 : γ ≤ 1 := hγ.2.trans hb.le
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  obtain ⟨N, hN, hae, hint⟩ := hhol (γ / 2) γ (by rw [hb₀]; linarith [hγ.1])
    (by rw [hb₀]; linarith [hγ.1]) (by rw [hb₀]; linarith [hγ.2]) Ω P ψ hψ 0 4 (by norm_num)
  refine le_trans (measure_mono_ae ?_) (hM P N hN (hint.trans
    (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  filter_upwards [hae] with ω hω
  intro hbad
  by_contra hle
  have hNM : N ω ≤ M := not_lt.1 hle
  refine hbad ?_
  have h4γ : (4 : ℝ) ^ γ ≤ 4 := by
    conv_rhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
  have h4' : (4 : ℝ) ^ (γ - γ / 2) ≤ 4 := by
    conv_rhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hball : ∀ x ∈ annulus (0 : Plane) (1 / 3) 4, x ∈ Metric.closedBall (0 : Plane) 4 :=
    fun x hx => by
      rw [mem_closedBall_zero_iff]
      simpa using hx.2
  have hdiff : ∀ x ∈ Metric.closedBall (0 : Plane) 4, ∀ y ∈ Metric.closedBall (0 : Plane) 4,
      |ψ ω x - ψ ω y| ≤ M * (4 : ℝ) ^ (γ - γ / 2) * ‖x - y‖ ^ (γ / 2) := fun x hx y hy =>
    (hω x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNM (by positivity)) (by positivity))
  have hsup : ⨆ x ∈ annulus (0 : Plane) (1 / 3) 4, ‖ψ ω x - ψ ω 0‖ₑ ≤
      ENNReal.ofReal (4 * M) := by
    refine iSup₂_le fun x hx => ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (hdiff x (hball x hx) 0 (Metric.mem_closedBall_self (by norm_num))).trans ?_
    rw [sub_zero]
    have hx4 : ‖x‖ ≤ 4 := by simpa using hx.2
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hx4
      (by linarith)) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add (by norm_num), sub_add_cancel, mul_comm]
    exact mul_le_mul_of_nonneg_right h4γ hM0.le
  have hquot : ⨆ x ∈ annulus (0 : Plane) (1 / 3) 4, ⨆ y ∈ annulus (0 : Plane) (1 / 3) 4,
      ‖(ψ ω x - ψ ω 0) - (ψ ω y - ψ ω 0)‖ₑ / edist x y ^ (γ / 2) ≤
      ENNReal.ofReal (4 * M) := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [sub_sub_sub_cancel_right, Real.enorm_eq_ofReal_abs, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith), dist_eq_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hdiff x (hball x hx) y (hball y hy)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h4' hM0.le
  refine (add_le_add hsup hquot).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end PlanarASD.Compare
