module

public import PlanarASD.Proofs.Contours.Lines.NarrowSmooth
public import PlanarASD.Proofs.PDE.Smooth.Mollify
public import PlanarASD.Proofs.PDE.Spaces.Equations
public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Regularity.Modulus
public import PlanarASD.Proofs.PDE.Means.LinesToSquare

/-! **Proposition 9.2** (`Narrow.Stmt`): the stream is mollified, and the inequality for smooth
streams passes to the limit. The uniform convergence of the solutions comes from the modulus of
continuity `InteriorModulus`, which replaces [GT, Theorem 8.24]. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace PlanarASD.CurveLines

/-- `[v]² ≤ (1 + t) [u]² + (1 + 1/t) [v - u]²`. -/
lemma hsSeminormSq_le_add {s t : ℝ} {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) (ht : 0 < t) :
    hsSeminormSq s U v ≤ ENNReal.ofReal (1 + t) * hsSeminormSq s U u +
      ENNReal.ofReal (1 + t⁻¹) * hsSeminormSq s U (v - u) := by
  classical
  have key : ∀ f g : Plane → ℝ, EqOn f g U → hsSeminormSq s U f = hsSeminormSq s U g := by
    intro f g h
    refine setLIntegral_congr_fun hU.measurableSet fun x hx => ?_
    refine setLIntegral_congr_fun hU.measurableSet fun y hy => ?_
    simp only [h hx, h hy]
  set u' : Plane → ℝ := U.piecewise u 0 with hu'
  set v' : Plane → ℝ := U.piecewise v 0 with hv'
  have mu : Measurable u' := hu.measurable_piecewise continuousOn_const hU.measurableSet
  have mv : Measurable v' := hv.measurable_piecewise continuousOn_const hU.measurableSet
  have eu : EqOn u u' U := (piecewise_eqOn U u 0).symm
  have ev : EqOn v v' U := (piecewise_eqOn U v 0).symm
  have ew : EqOn (v - u) (v' - u') U := fun x hx => by
    simp only [Pi.sub_apply, eu hx, ev hx]
  rw [key _ _ ev, key _ _ eu, key _ _ ew]
  set F : (Plane → ℝ) → Plane → Plane → ℝ≥0∞ := fun f x y =>
    ENNReal.ofReal (|f x - f y| ^ 2 / ‖x - y‖ ^ (2 + 2 * s)) with hF
  have mF : ∀ f : Plane → ℝ, Measurable f → Measurable (Function.uncurry (F f)) := by
    intro f hf
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2).div
      ((measurable_fst.sub measurable_snd).norm.pow_const _)
  have pt : ∀ x y, F v' x y ≤ ENNReal.ofReal (1 + t) * F u' x y +
      ENNReal.ofReal (1 + t⁻¹) * F (v' - u') x y := by
    intro x y
    have t' : 0 < t⁻¹ := inv_pos.2 ht
    have n0 : 0 ≤ ‖x - y‖ ^ (2 + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
    simp only [hF]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) n0))
        (mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) n0))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ n0
    simp only [sq_abs, Pi.sub_apply]
    set a := u' x - u' y with ha
    have e : v' x - u' x - (v' y - u' y) = (v' x - v' y) - a := by rw [ha]; ring
    rw [e]
    set c := v' x - v' y with hc
    have h : 0 ≤ t⁻¹ * (t * a - (c - a)) ^ 2 := mul_nonneg t'.le (sq_nonneg _)
    have e2 : t⁻¹ * (t * a - (c - a)) ^ 2 =
        (1 + t) * a ^ 2 + (1 + t⁻¹) * (c - a) ^ 2 - c ^ 2 := by
      field_simp
      ring
    linarith
  unfold hsSeminormSq
  change ∫⁻ x in U, ∫⁻ y in U, F v' x y ≤
    ENNReal.ofReal (1 + t) * (∫⁻ x in U, ∫⁻ y in U, F u' x y) +
      ENNReal.ofReal (1 + t⁻¹) * ∫⁻ x in U, ∫⁻ y in U, F (v' - u') x y
  have mu1 : ∀ x, Measurable (F u' x) := fun x => (mF u' mu).of_uncurry_left
  have mw1 : ∀ x, Measurable (F (v' - u') x) := fun x => (mF _ (mv.sub mu)).of_uncurry_left
  have mu2 : Measurable fun x => ∫⁻ y in U, F u' x y := (mF u' mu).lintegral_prod_right'
  have mw2 : Measurable fun x => ∫⁻ y in U, F (v' - u') x y :=
    (mF _ (mv.sub mu)).lintegral_prod_right'
  rw [← lintegral_const_mul _ mu2, ← lintegral_const_mul _ mw2,
    ← lintegral_add_left (mu2.const_mul _)]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul _ (mu1 x), ← lintegral_const_mul _ (mw1 x),
    ← lintegral_add_left ((mu1 x).const_mul _)]
  exact lintegral_mono fun y => pt x y

/-- Convergence in `L²` with a common modulus of continuity gives convergence at each point. -/
lemma tendsto_of_modulus {U : Set Plane} {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {x : Plane}
    {a M : ℝ} (a0 : 0 < a) (M0 : 0 ≤ M) (ball : Metric.closedBall x a ⊆ U)
    (hf : ∀ k y, ‖x - y‖ ≤ a / 2 → (f k x - f k y) ^ 2 * Real.log (a / ‖x - y‖) ≤ M)
    (hg : ∀ y, ‖x - y‖ ≤ a / 2 → (g x - g y) ^ 2 * Real.log (a / ‖x - y‖) ≤ M)
    (int : ∀ k, Integrable (fun y => (f k y - g y) ^ 2) (volume.restrict U))
    (lim : Tendsto (fun k => ∫ y in U, (f k y - g y) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
  refine Metric.tendsto_atTop.2 fun ε ε0 => ?_
  set L := 16 * M / ε ^ 2 + 1 with hL
  have L0 : 0 < L := by
    have : 0 ≤ 16 * M / ε ^ 2 := by positivity
    linarith
  set r := min (a / 2) (a * Real.exp (-L)) with hr
  have r0 : 0 < r := lt_min (by linarith) (mul_pos a0 (Real.exp_pos _))
  have small : ∀ h : Plane → ℝ, (∀ y, ‖x - y‖ ≤ a / 2 →
      (h x - h y) ^ 2 * Real.log (a / ‖x - y‖) ≤ M) → ∀ y ∈ Metric.ball x r,
      |h x - h y| ≤ ε / 4 := by
    intro h hh y hy
    rw [Metric.mem_ball', dist_eq_norm] at hy
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
    · rw [eq_comm, norm_eq_zero, sub_eq_zero] at h0
      rw [h0, sub_self, abs_zero]
      positivity
    have h1 := hh y (hy.le.trans (min_le_left _ _))
    have h2 : L ≤ Real.log (a / ‖x - y‖) := by
      rw [Real.le_log_iff_exp_le (div_pos a0 h0), le_div_iff₀ h0]
      have h3 : ‖x - y‖ ≤ a * Real.exp (-L) := hy.le.trans (min_le_right _ _)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos L).le
      rw [show Real.exp L * (a * Real.exp (-L)) = a * (Real.exp L * Real.exp (-L)) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
      exact h4
    have h3 : (h x - h y) ^ 2 * L ≤ M :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans h1
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 : M ≤ (ε / 4) ^ 2 * L := by
      have : (ε / 4) ^ 2 * L = M + (ε / 4) ^ 2 := by
        rw [hL]
        field_simp
        ring
      rw [this]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_mul_le_mul_right (h3.trans h4) L0
  have rb : Metric.ball x r ⊆ U := by
    refine (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ?_)).trans
      ball
    exact (min_le_left _ _).trans (by linarith)
  set V := volume.real (Metric.ball x r) with hV
  have V0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume x r0).ne'
    measure_ball_lt_top.ne
  have ev : ∀ᶠ k in atTop, ∫ y in U, (f k y - g y) ^ 2 < (ε / 4) ^ 2 * V :=
    lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun k hk => ?_⟩
  have found : ∃ y ∈ Metric.ball x r, |f k y - g y| < ε / 4 := by
    by_contra hc
    push Not at hc
    have sub : Metric.ball x r ⊆ {y | (ε / 4) ^ 2 ≤ (f k y - g y) ^ 2} := by
      intro y hy
      rw [mem_ofPred_eq, ← sq_abs (f k y - g y)]
      exact pow_le_pow_left₀ (by positivity) (hc y hy) 2
    have cheb := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun y => sq_nonneg (f k y - g y)) (int k) ((ε / 4) ^ 2)
    have fin : (volume.restrict U) {y | (ε / 4) ^ 2 ≤ (f k y - g y) ^ 2} ≠ ∞ :=
      ((int k).measure_ge_lt_top (by positivity)).ne
    have le : V ≤ (volume.restrict U).real {y | (ε / 4) ^ 2 ≤ (f k y - g y) ^ 2} := by
      rw [hV, ← measureReal_restrict_apply_self, Measure.real, Measure.real]
      refine ENNReal.toReal_mono fin ?_
      rw [Measure.restrict_apply_self]
      calc volume (Metric.ball x r) = (volume.restrict U) (Metric.ball x r) := by
            rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 rb]
        _ ≤ _ := measure_mono sub
    have := (mul_le_mul_of_nonneg_left le (sq_nonneg (ε / 4))).trans cheb
    exact absurd (hN k hk) (not_lt.2 this)
  obtain ⟨y, hy, hfy⟩ := found
  have h1 := abs_le.1 (small (f k) (hf k) y hy)
  have h2 := abs_le.1 (small g hg y hy)
  have h3 := abs_lt.1 hfy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The majorants `(1 + t) X + (1 + 1/t) e` of the proof, with `t = √e + 1/(k+1)`. -/
lemma tendsto_majorant {e : ℕ → ℝ} (e0 : ∀ k, 0 ≤ e k) (he : Tendsto e atTop (𝓝 0)) {t : ℕ → ℝ}
    (ht : ∀ k, t k = √(e k) + 1 / ((k : ℝ) + 1)) (X c : ℝ) :
    Tendsto (fun k => (1 + t k) * X + (1 + (t k)⁻¹) * (c * e k)) atTop (𝓝 X) := by
  have se : Tendsto (fun k => √(e k)) atTop (𝓝 0) := by
    simpa using he.sqrt
  have tl : Tendsto t atTop (𝓝 0) := by
    have h := se.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact h.congr fun k => (ht k).symm
  have tpos : ∀ k, 0 < t k := by
    intro k
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    rw [ht]
    linarith [Real.sqrt_nonneg (e k)]
  have q : Tendsto (fun k => (t k)⁻¹ * e k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => mul_nonneg (inv_nonneg.2 (tpos k).le) (e0 k)) (fun k => ?_) se
    rw [inv_mul_le_iff₀ (tpos k)]
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h2 : √(e k) ≤ t k := by rw [ht]; linarith
    calc e k = √(e k) * √(e k) := (Real.mul_self_sqrt (e0 k)).symm
      _ ≤ t k * √(e k) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have h1 : Tendsto (fun k => (1 + t k) * X) atTop (𝓝 ((1 + 0) * X)) :=
    (tl.const_add 1).mul_const X
  have h2 : Tendsto (fun k => c * (e k + (t k)⁻¹ * e k)) atTop (𝓝 (c * (0 + 0))) :=
    (he.add q).const_mul c
  have h := h1.add h2
  simp only [add_zero, one_mul, mul_zero] at h
  exact h.congr fun k => by ring

/-- The projection onto the closed square does not increase distances. -/
lemma exists_projection (z : Plane) : ∃ P : Plane → Plane, Continuous P ∧
    (∀ x, P x ∈ closedSquare z 1) ∧ (∀ x ∈ closedSquare z 1, P x = x) ∧
    ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖ := by
  set P : Plane → Plane := fun x =>
    WithLp.toLp 2 fun i => max (z i - 1 / 2) (min (x i) (z i + 1 / 2)) with hP
  refine ⟨P, ?_, fun x i => ?_, fun x hx => ?_, fun x y => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact continuous_const.max ((PiLp.continuous_apply 2 _ i).min continuous_const)
  · change |max (z i - 1 / 2) (min (x i) (z i + 1 / 2)) - z i| ≤ 1 / 2
    have h1 := le_max_left (z i - 1 / 2) (min (x i) (z i + 1 / 2))
    have h2 : max (z i - 1 / 2) (min (x i) (z i + 1 / 2)) ≤ z i + 1 / 2 :=
      max_le (by linarith) (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith
  · ext i
    change max (z i - 1 / 2) (min (x i) (z i + 1 / 2)) = x i
    have h := abs_le.1 (hx i)
    rw [min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]
  · have c : ∀ i, ‖(P x - P y) i‖ ≤ ‖(x - y) i‖ := by
      intro i
      change |max (z i - 1 / 2) (min (x i) (z i + 1 / 2)) -
        max (z i - 1 / 2) (min (y i) (z i + 1 / 2))| ≤ |x i - y i|
      rw [max_comm (z i - 1 / 2), max_comm (z i - 1 / 2)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have h : ‖P x - P y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (c i) 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

/-- `∫ ‖p‖ₑ²` of a square integrable field. -/
lemma lintegral_enorm_sq {U : Set Plane} {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict U)) :
    ∫⁻ x in U, ‖p x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in U, ‖p x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hp.integrable_norm_pow two_ne_zero)
    (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines

/-- **Proposition 9.2**. -/
theorem Narrow.proof : Narrow.Stmt := by
  intro γ a s β lam A hdata
  obtain ⟨C, M, C0, M0, smooth⟩ := NarrowSmooth.proof γ a s β lam A hdata
  obtain ⟨Cm, Cm0, modulus⟩ := InteriorModulus.proof
  obtain ⟨CP, CP0, poinc⟩ := Poincare.proof
  obtain ⟨CH, CH0, h1hs⟩ := H1ToHs.proof s (by linarith [hdata.order.1]) hdata.order.2
  refine ⟨C, M, C0, M0, fun z ψ hψ hfew ν hν u p hsol hu d hd K hK hKc hKconn hosc x hx y hy =>
    ?_⟩
  have a0 : 0 < a := hdata.inset.1
  have β0 : 0 < β := hdata.holder.1
  have ν0 : 0 < ν := hν.1
  have d0 : 0 < d := hd.1
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  have Qc : openSquare z 1 ⊆ closedSquare z 1 := fun w hw i => (hw i).le
  have Qb : Bornology.IsBounded (openSquare z 1) := (isCompact_square z 1).isBounded.subset Qc
  have KQ : K ⊆ openSquare z 1 := fun w hw i => (hK hw i).trans_lt (by linarith)
  have dη : 0 < d ^ bandExponent γ s lam := Real.rpow_pos_of_pos d0 _
  by_cases hsTop : hsSeminormSq s (openSquare z 1) u = ∞
  · have : hsSize s z u = ∞ := by
      rw [hsSize, hsTop, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos C0 dη)).ne', top_add]
    exact le_top
  set H := (hsSeminormSq s (openSquare z 1) u).toReal with hH
  have eH : hsSeminormSq s (openSquare z 1) u = ENNReal.ofReal H :=
    (ENNReal.ofReal_toReal hsTop).symm
  have H0 : 0 ≤ H := ENNReal.toReal_nonneg
  -- the constant of Hölder is nonnegative
  have A0 : 0 ≤ A := by
    set w : Plane := z + EuclideanSpace.single 0 (1 / 2) with hw
    have zS : z ∈ closedSquare z 1 := fun i => by simp
    have wS : w ∈ closedSquare z 1 := by
      intro i
      have e : w i - z i = (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) i := by
        rw [hw, PiLp.add_apply, add_sub_cancel_left]
      rw [e]
      fin_cases i <;> simp
    have h := hψ w wS z zS
    have n : ‖w - z‖ = 1 / 2 := by
      rw [hw, add_sub_cancel_left, PiLp.norm_single]
      norm_num
    rw [n] at h
    have p0 : (0 : ℝ) < (1 / 2) ^ β := Real.rpow_pos_of_pos (by norm_num) _
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) p0
    linarith [abs_nonneg (ψ w - ψ z)]
  -- the mollified streams
  obtain ⟨P, Pc, PQ, Pid, Plip⟩ := exists_projection z
  set ψe : Plane → ℝ := fun w => ψ (P w) with hψe
  have eh : ∀ v w, |ψe v - ψe w| ≤ A * ‖v - w‖ ^ β := fun v w =>
    (hψ _ (PQ v) _ (PQ w)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (Plip v w) β0.le) A0)
  have eψ : ∀ w ∈ closedSquare z 1, ψe w = ψ w := fun w hw => by
    simp only [hψe, Pid w hw]
  set φ : ℕ → ContDiffBump (0 : Plane) := fun k =>
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), half_pos Nat.one_div_pos_of_nat,
      half_lt_self Nat.one_div_pos_of_nat⟩ with hφ
  set ψk : ℕ → Plane → ℝ := fun k =>
    convolution ((φ k).normed volume) ψe (ContinuousLinearMap.lsmul ℝ ℝ) volume with hψk
  have moll := fun k => MollifyHolder.proof A β A0 β0 hdata.holder.2.le ψe eh (φ k)
  set ε : ℕ → ℝ := fun k => A * (1 / ((k : ℝ) + 1)) ^ β with hε
  have ε0 : ∀ k, 0 ≤ ε k := fun k =>
    mul_nonneg A0 (Real.rpow_nonneg Nat.one_div_pos_of_nat.le _)
  have εA : ∀ k, ε k ≤ A := by
    intro k
    refine mul_le_of_le_one_right A0 (Real.rpow_le_one Nat.one_div_pos_of_nat.le ?_ β0.le)
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have εl : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := β)
      (Or.inr β0.le)
    rw [Real.zero_rpow β0.ne'] at h
    simpa [hε] using h.const_mul A
  have close : ∀ k, ∀ w ∈ closedSquare z 1, |ψk k w - ψ w| ≤ ε k := fun k w hw => by
    rw [← eψ w hw]
    exact (moll k).2.2 w
  have Lp : ∀ f : Plane → ℝ, Continuous f → MemLp f ∞ (volume.restrict (openSquare z 1)) := by
    intro f hf
    obtain ⟨B, hB⟩ := (isCompact_square z 1).exists_bound_of_continuousOn hf.continuousOn
    refine memLp_top_of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem Q1o.measurableSet] with w hw
    exact hB w (Qc hw)
  have ψec : Continuous ψe := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    rw [Metric.continuousAt_iff']
    intro r r0
    have h0 : Tendsto (fun v : Plane => A * ‖v - w‖ ^ β) (𝓝 w) (𝓝 0) := by
      have h1 : Continuous fun v : Plane => A * ‖v - w‖ ^ β :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
          fun _ => Or.inr β0.le)
      simpa [Real.zero_rpow β0.ne'] using h1.tendsto w
    filter_upwards [h0.eventually (gt_mem_nhds r0)] with v hv
    rw [Real.dist_eq]
    exact (eh v w).trans_lt hv
  have ψLp : MemLp ψ ∞ (volume.restrict (openSquare z 1)) := by
    refine (Lp ψe ψec).ae_eq ?_
    filter_upwards [ae_restrict_mem Q1o.measurableSet] with w hw
    exact eψ w (Qc hw)
  have ψkLp : ∀ k, MemLp (ψk k) ∞ (volume.restrict (openSquare z 1)) := fun k =>
    Lp _ (moll k).1.continuous
  -- the solutions for the mollified streams
  have sols : ∀ k, ∃ (v : Plane → ℝ) (q : Plane → Plane),
      IsWeakSolution (openSquare z 1) ν (ψk k) 0 v q ∧ ContinuousOn v (openSquare z 1) ∧
      IsH10 (openSquare z 1) (v - u) (q - p) := by
    intro k
    obtain ⟨w, q, h10, h1, heq, -⟩ := DirichletProblem.proof _ Q1o Qb ν ν0 (ψk k) (ψkLp k)
      u p hsol.toIsH1 0 0 MemLp.zero MemLp.zero
    have wsol : IsWeakSolution (openSquare z 1) ν (ψk k) 0 w q := by
      refine ⟨h1, fun v r hv => ?_⟩
      rw [heq v r hv]
      simp
    obtain ⟨v, vs, vw⟩ := InteriorSmooth.proof _ Q1o ν ν0 (ψk k) (moll k).1 (ψkLp k) w q wsol
    refine ⟨v, q, ⟨h1.congr_ae vw.symm EventuallyEq.rfl, fun v' r hv' => wsol.eqn v' r hv'⟩,
      vs.continuousOn, h10.congr_ae ?_ EventuallyEq.rfl⟩
    exact vw.symm.sub EventuallyEq.rfl
  choose v q vsol vc v10 using sols
  set X := ∫ w in openSquare z 1, ‖p w‖ ^ 2 with hX
  have X0 : 0 ≤ X := integral_nonneg fun w => sq_nonneg _
  set e : ℕ → ℝ := fun k => ∫ w in openSquare z 1, ‖q k w - p w‖ ^ 2 with he
  have e0 : ∀ k, 0 ≤ e k := fun k => integral_nonneg fun w => sq_nonneg _
  have stab : ∀ k, e k ≤ (ε k / ν) ^ 2 * X := by
    intro k
    have h := SolutionStability.proof _ Q1o Qb ν (ε k) ν0 ψ (ψk k) ψLp (ψkLp k) (by
      filter_upwards [ae_restrict_mem Q1o.measurableSet] with w hw
      exact close k w (Qc hw)) u (v k) p (q k) hsol (vsol k) (v10 k)
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ν0 2), mul_comm]
    exact h
  have el : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero e0 stab ?_
    have h := ((εl.div_const ν).pow 2).mul_const X
    simpa using h
  -- the convergence of the solutions
  have eB : ∀ k, e k ≤ (A / ν) ^ 2 * X := fun k =>
    (stab k).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (ε0 k) ν0.le) (div_le_div_of_nonneg_right (εA k) ν0.le) 2) X0)
  have qsq : ∀ k, ∫ w in openSquare z 1, ‖q k w‖ ^ 2 ≤ 2 * e k + 2 * X := by
    intro k
    have i1 : Integrable (fun w => ‖q k w - p w‖ ^ 2) (volume.restrict (openSquare z 1)) :=
      (v10 k).gradMemLp.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun w => ‖p w‖ ^ 2) (volume.restrict (openSquare z 1)) :=
      hsol.gradMemLp.integrable_norm_pow two_ne_zero
    rw [he, hX]
    simp only
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono ((vsol k).gradMemLp.integrable_norm_pow two_ne_zero)
      ((i1.const_mul 2).add (i2.const_mul 2)) fun w => ?_
    have h1 : ‖q k w‖ ≤ ‖q k w - p w‖ + ‖p w‖ := norm_le_norm_sub_add _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only
    nlinarith [sq_nonneg (‖q k w - p w‖ - ‖p w‖)]
  set Mm := Cm * (2 * ((A / ν) ^ 2 * X) + 2 * X) with hMm
  have Mm0 : 0 ≤ Mm := by positivity
  have pointwise : ∀ w ∈ K, Tendsto (fun k => v k w) atTop (𝓝 (u w)) := by
    intro w hw
    obtain ⟨r, r0, rQ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Q1o.mem_nhds (KQ hw))
    have mo : ∀ (ψ' f : Plane → ℝ) (g : Plane → Plane),
        MemLp ψ' ∞ (volume.restrict (openSquare z 1)) →
        IsWeakSolution (openSquare z 1) ν ψ' 0 f g → ContinuousOn f (openSquare z 1) →
        Cm * (∫ w in openSquare z 1, ‖g w‖ ^ 2) ≤ Mm →
        ∀ y, ‖w - y‖ ≤ r / 2 → (f w - f y) ^ 2 * Real.log (r / ‖w - y‖) ≤ Mm := by
      intro ψ' f g hψ' hf fc hb y hy
      obtain ⟨f', f'c, f'f, f'm⟩ := modulus _ Q1o Qb ν ψ' f g ν0 hψ' hf
      have eq : EqOn f' f (openSquare z 1) := Measure.eqOn_open_of_ae_eq f'f Q1o f'c fc
      have yQ : y ∈ openSquare z 1 := by
        refine rQ ?_
        rw [Metric.mem_closedBall', dist_eq_norm]
        linarith
      have h := f'm r w y r0 rQ hy
      rw [eq (KQ hw), eq yQ] at h
      exact h.trans hb
    refine tendsto_of_modulus (U := openSquare z 1) r0 Mm0 rQ (fun k => ?_) ?_ (fun k => ?_) ?_
    · refine mo (ψk k) (v k) (q k) (ψkLp k) (vsol k) (vc k) ?_
      refine mul_le_mul_of_nonneg_left ((qsq k).trans ?_) Cm0.le
      linarith [eB k]
    · refine mo ψ u p ψLp hsol hu (mul_le_mul_of_nonneg_left ?_ Cm0.le)
      have : 0 ≤ (A / ν) ^ 2 * X := by positivity
      linarith
    · exact (v10 k).memLp.integrable_sq
    · refine squeeze_zero (fun k => integral_nonneg fun w => sq_nonneg _) (fun k => ?_)
        (by simpa using el.const_mul CP)
      have h := (poinc z 1 one_pos (v k - u) (q k - p)).1 (v10 k)
      rw [one_pow, mul_one] at h
      exact h
  -- the passage to the limit
  set t : ℕ → ℝ := fun k => √(e k) + 1 / ((k : ℝ) + 1) with ht
  have tpos : ∀ k, 0 < t k := fun k => by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    linarith [Real.sqrt_nonneg (e k)]
  set F : ℕ → ℝ := fun k => (1 + t k) * H + (1 + (t k)⁻¹) * (CH * e k) with hF
  set G : ℕ → ℝ := fun k => (1 + t k) * X + (1 + (t k)⁻¹) * (1 * e k) with hG
  have Fl : Tendsto F atTop (𝓝 H) := tendsto_majorant e0 el (fun k => rfl) H CH
  have Gl : Tendsto G atTop (𝓝 X) := tendsto_majorant e0 el (fun k => rfl) X 1
  set c1 := C * d ^ bandExponent γ s lam with hc1
  set c2 := C * d ^ (-M) with hc2
  have c10 : 0 ≤ c1 := (mul_pos C0 dη).le
  have c20 : 0 ≤ c2 := (mul_pos C0 (Real.rpow_pos_of_pos d0 _)).le
  have lhs : Tendsto (fun k => ENNReal.ofReal |v k x - v k y|) atTop
      (𝓝 (ENNReal.ofReal |u x - u y|)) :=
    ENNReal.tendsto_ofReal ((pointwise x hx).sub (pointwise y hy)).abs
  have rhs : Tendsto (fun k => ENNReal.ofReal (c1 * √(F k) + c2 * √(ν * G k))) atTop
      (𝓝 (ENNReal.ofReal (c1 * √H + c2 * √(ν * X)))) :=
    ENNReal.tendsto_ofReal ((Fl.sqrt.const_mul c1).add ((Gl.const_mul ν).sqrt.const_mul c2))
  have ineq : ∀ᶠ k in atTop, ENNReal.ofReal |v k x - v k y| ≤
      ENNReal.ofReal (c1 * √(F k) + c2 * √(ν * G k)) := by
    filter_upwards [εl.eventually (gt_mem_nhds (show 0 < d / 8 by linarith))] with k hk
    have h := smooth z ψ (ψk k) hfew (fun w _ w' _ => (moll k).2.1 w w') (moll k).1 ν hν (v k)
      (q k) (vsol k) (vc k) d hd (fun w hw => (close k w hw).trans hk.le) K hK hKc hKconn hosc
      x hx y hy
    have t0 := tpos k
    have F0 : 0 ≤ F k := by
      have := e0 k
      positivity
    have G0 : 0 ≤ G k := by
      have := e0 k
      positivity
    have hsb : hsSeminormSq s (openSquare z 1) (v k) ≤ ENNReal.ofReal (F k) := by
      refine (hsSeminormSq_le_add Q1o hu (vc k) t0).trans ?_
      have h1 : hsSeminormSq s (openSquare z 1) (v k - u) ≤ ENNReal.ofReal (CH * e k) :=
        h1hs z (v k - u) (q k - p) (v10 k).toIsH1
      have t1 : 0 ≤ 1 + t k := by linarith
      have t2 : 0 ≤ 1 + (t k)⁻¹ := by
        have := inv_nonneg.2 t0.le
        linarith
      refine (add_le_add le_rfl (mul_le_mul_right h1 _)).trans (le_of_eq ?_)
      rw [eH, ← ENNReal.ofReal_mul t1, ← ENNReal.ofReal_mul t2,
        ← ENNReal.ofReal_add (mul_nonneg t1 H0) (mul_nonneg t2 (mul_nonneg CH0.le (e0 k)))]
    have qb : ∫ w in openSquare z 1, ‖q k w‖ ^ 2 ≤ G k := by
      have i1 : Integrable (fun w => ‖q k w - p w‖ ^ 2) (volume.restrict (openSquare z 1)) :=
        (v10 k).gradMemLp.integrable_norm_pow two_ne_zero
      have i2 : Integrable (fun w => ‖p w‖ ^ 2) (volume.restrict (openSquare z 1)) :=
        hsol.gradMemLp.integrable_norm_pow two_ne_zero
      rw [hG, he, hX]
      simp only [one_mul]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i2.const_mul _) (i1.const_mul _)]
      refine integral_mono ((vsol k).gradMemLp.integrable_norm_pow two_ne_zero)
        ((i2.const_mul _).add (i1.const_mul _)) fun w => ?_
      have h1 : ‖q k w‖ ≤ ‖p w‖ + ‖q k w - p w‖ := norm_le_norm_add_norm_sub' _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      set b := ‖q k w - p w‖ with hb
      set c := ‖p w‖ with hc
      have h3 : 0 ≤ (t k)⁻¹ * (t k * c - b) ^ 2 := mul_nonneg (inv_nonneg.2 t0.le) (sq_nonneg _)
      have h4 : (t k)⁻¹ * (t k * c - b) ^ 2 =
          (1 + t k) * c ^ 2 + (1 + (t k)⁻¹) * b ^ 2 - (c + b) ^ 2 := by
        have := t0.ne'
        field_simp
        ring
      simp only
      linarith
    refine h.trans ?_
    have s1 : hsSize s z (v k) ≤ ENNReal.ofReal (√(F k)) := by
      rw [hsSize, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg F0 (by norm_num)]
      exact ENNReal.rpow_le_rpow hsb (by norm_num)
    have s2 : dissipationRoot ν z (q k) ≤ ENNReal.ofReal (√(ν * G k)) := by
      rw [dissipationRoot, lintegral_enorm_sq (vsol k).gradMemLp, ← ENNReal.ofReal_mul ν0.le,
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ν0.le G0) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left qb ν0.le)) (by norm_num)
    rw [ENNReal.ofReal_add (mul_nonneg c10 (Real.sqrt_nonneg _))
      (mul_nonneg c20 (Real.sqrt_nonneg _)), ENNReal.ofReal_mul c10, ENNReal.ofReal_mul c20]
    exact add_le_add (mul_le_mul_right s1 _) (mul_le_mul_right s2 _)
  refine (le_of_tendsto_of_tendsto lhs rhs ineq).trans (le_of_eq ?_)
  have e1 : hsSize s z u = ENNReal.ofReal (√H) := by
    rw [hsSize, eH, ENNReal.ofReal_rpow_of_nonneg H0 (by norm_num), ← Real.sqrt_eq_rpow]
  have e2 : dissipationRoot ν z p = ENNReal.ofReal (√(ν * X)) := by
    rw [dissipationRoot, lintegral_enorm_sq hsol.gradMemLp, ← hX, ← ENNReal.ofReal_mul ν0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ν0.le X0) (by norm_num), ← Real.sqrt_eq_rpow]
  rw [e1, e2, ← ENNReal.ofReal_mul c10, ← ENNReal.ofReal_mul c20,
    ← ENNReal.ofReal_add (mul_nonneg c10 (Real.sqrt_nonneg _))
      (mul_nonneg c20 (Real.sqrt_nonneg _))]

end PlanarASD

end
