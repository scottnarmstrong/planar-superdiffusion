module

public import PlanarASD.Proofs.Process.Square.Nash
public import PlanarASD.Proofs.Process.Square.Regular
public import PlanarASD.Proofs.Process.Square.Stability
public import PlanarASD.Statements.Background.Process.InteriorHolder
public import Mathlib.MeasureTheory.Integral.Average
import PlanarASD.Proofs.PDE.Interior.Holder

/-! # The continuous version of the evolution

Proof of `EvolutionContinuousVersion.Stmt` (§12.1). For `t ≥ τ > 0` the functions `u(t)` and
`𝓛_ν u(t)` are bounded (`EvolutionSmoothing`, `EvolutionNash`, `𝓛_ν 𝖳_t = 𝖳_{t/2} 𝓛_ν 𝖳_{t/2}`);
hence `u` is Lipschitz in `t`, and `InteriorHolder` gives a modulus in `x`. The version is the limit
of the averages over small disks. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace PlanarASD

namespace SquareSemi

/-- Averages of `v` over small disks tend to `v x` if `v` is Hölder continuous near `x`, and
they agree with the averages of every function that is a.e. equal to `v`. -/
theorem tendsto_average_ball {u v : Plane → ℝ} {x : Plane} {B : Set Plane} (hB : IsOpen B)
    (hx : x ∈ B) {C a : ℝ} (ha : 0 < a) (huv : u =ᵐ[volume.restrict B] v)
    (hv : ∀ y ∈ B, ∀ y' ∈ B, |v y - v y'| ≤ C * dist y y' ^ a) :
    Tendsto (fun n : ℕ => ⨍ y in Metric.ball x (1 / (n + 1)), u y) atTop (𝓝 (v x)) := by
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB x hx
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => max C 0 * ((1 : ℝ) / (n + 1)) ^ a) atTop (𝓝 0) := by
    have := (hr.rpow_const (Or.inr ha.le)).const_mul (max C 0)
    rwa [Real.zero_rpow ha.ne', mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hr.eventually_lt_const hρ] with n hn
  set r : ℝ := 1 / (n + 1) with hrdef
  have hr0 : 0 < r := by positivity
  have hsub : Metric.ball x r ⊆ B := (Metric.ball_subset_ball hn.le).trans hρB
  have hfin : volume (Metric.ball x r) < ⊤ := measure_ball_lt_top
  have hpos : 0 < volume.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr0).ne' hfin.ne
  have hae : u =ᵐ[volume.restrict (Metric.ball x r)] v :=
    ae_mono (Measure.restrict_mono hsub le_rfl) huv
  have hcont : ContinuousOn v B := by
    refine fun y hy => ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun y' => max C 0 * dist y' y ^ a) (𝓝 y) (𝓝 0) := by
      have := ((tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 y))).rpow_const
        (Or.inr ha.le)).const_mul (max C 0)
      rwa [Real.zero_rpow ha.ne', mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [hB.mem_nhds hy] with y' hy'
    exact (hv y' hy' y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg dist_nonneg _))
  have hvi : IntegrableOn v (Metric.ball x r) := by
    refine (integrableOn_const hfin.ne (C := |v x| + max C 0 * r ^ a)).mono'
      ((hcont.mono hsub).aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h1 := hv y (hsub hy) x hx
    have h2 : C * dist y x ^ a ≤ max C 0 * r ^ a :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.1 hy).le ha.le)
        (Real.rpow_nonneg dist_nonneg _) (le_max_right _ _)
    have h3 := abs_sub_abs_le_abs_sub (v y) (v x)
    rw [Real.norm_eq_abs]
    linarith
  have hbound : ‖∫ y in Metric.ball x r, (v y - v x)‖ ≤
      max C 0 * r ^ a * volume.real (Metric.ball x r) := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun y hy => ?_
    refine (hv y (hsub hy) x hx).trans ?_
    exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.1 hy).le ha.le)
      (Real.rpow_nonneg dist_nonneg _) (le_max_right _ _)
  have e : (⨍ y in Metric.ball x r, u y) - v x =
      (volume.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, (v y - v x) := by
    rw [setAverage_eq, integral_congr_ae hae, integral_sub hvi (integrableOn_const hfin.ne),
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  rw [e, norm_mul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_comm]
  exact hbound

variable {ν M l : ℝ} {ψ : Plane → ℝ} {z : Plane}

/-- The bound of Nash, pointwise a.e. -/
theorem exists_ae_abs_orbit_le : ∃ C : ℝ, 0 < C ∧ ∀ (ν M l : ℝ) (ψ : Plane → ℝ) (z : Plane)
    (h : Setting (openSquare z l) ν ψ M), Continuous ψ → ∀ (G : HU (openSquare z l)) (s : ℝ),
    0 < s → ∀ᵐ x ∂(volume.restrict (openSquare z l)),
      |orbit h G s x| ≤ C * (ν * s) ^ (-(1 / 2) : ℝ) * ‖G‖ := by
  obtain ⟨C, hC, hN⟩ := EvolutionNash.proof
  refine ⟨C, hC, fun ν M l ψ z h hψ G s hs => ?_⟩
  obtain ⟨u, p, hu, hut, -⟩ := exists_evolution h (Lp.memLp G)
  have hb := hN ν l s ψ _ u z h.pos hs hψ (Lp.memLp G) ⟨p, hu⟩
  rw [hut s, Lp.toLp_coeFn, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← Lp.enorm_def,
    ← ofReal_norm G] at hb
  have hc : 0 ≤ C * (ν * s) ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hC.le (Real.rpow_nonneg (mul_pos h.pos hs).le _)
  rw [← ENNReal.ofReal_mul hc] at hb
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑(orbit h G s))
    (μ := volume.restrict (openSquare z l))] with x hx
  have h1 := hx.trans hb
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))] at h1
  exact h1

/-- `u(t) - g'(t) = 𝓛_ν u(t)` is bounded and `u(t)` is bounded, uniformly in `t ≥ τ`. -/
theorem exists_bounds (h : Setting (openSquare z l) ν ψ M) (hψ : Continuous ψ)
    (F : HU (openSquare z l)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, τ ≤ t →
      (∀ᵐ x ∂(volume.restrict (openSquare z l)), |orbit h F t x| ≤ K) ∧
      (∀ᵐ x ∂(volume.restrict (openSquare z l)), |(orbit h F t - src h F t) x| ≤ K) := by
  obtain ⟨C, hC, hN⟩ := exists_ae_abs_orbit_le
  have hν := h.pos
  have hM := h.stream.nonneg
  set c : ℝ := (1 + M / ν) / (τ / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set K₁ : ℝ := C * (ν * τ) ^ (-(1 / 2) : ℝ) * ‖F‖ with hK1
  set K₂ : ℝ := C * (ν * (τ / 2)) ^ (-(1 / 2) : ℝ) * (c * ‖F‖) with hK2
  have hK10 : 0 ≤ K₁ := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
    (norm_nonneg _)
  refine ⟨max K₁ K₂, hK10.trans (le_max_left _ _), fun t ht => ?_⟩
  have ht0 : 0 < t := hτ.trans_le ht
  have ht2 : 0 < t / 2 := half_pos ht0
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      (ν * b) ^ (-(1 / 2) : ℝ) ≤ (ν * a) ^ (-(1 / 2) : ℝ) := fun a b ha hab =>
    Real.rpow_le_rpow_of_nonpos (mul_pos hν ha) (mul_le_mul_of_nonneg_left hab hν.le)
      (by norm_num)
  constructor
  · filter_upwards [hN ν M l ψ z h hψ F t ht0] with x hx
    refine hx.trans (le_trans ?_ (le_max_left _ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono τ t hτ ht) hC.le)
      (norm_nonneg _)
  · set d : HU (openSquare z l) := src h F (t / 2) - orbit h F (t / 2) with hd
    have hdn : ‖d‖ ≤ c * ‖F‖ := by
      obtain ⟨g, hg, hb⟩ := smoothing h F ht2
      have e : g = src h F (t / 2) := R_injective h (by rw [hg, R_src h F ht2])
      rw [e, norm_sub_rev] at hb
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hc]
      exact div_le_div_of_nonneg_left (by positivity) (half_pos hτ) (by linarith)
    have e : orbit h F t - src h F t = -orbit h d (t / 2) := by
      rw [hd, orbit_sub, orbit_orbit h F ht2.le ht2.le, add_halves, neg_sub,
        src_eq_orbit h F ht2 (half_le_self ht0.le), sub_half]
    rw [e]
    filter_upwards [hN ν M l ψ z h hψ d (t / 2) ht2, Lp.coeFn_neg (orbit h d (t / 2))]
      with x hx h2
    rw [h2, Pi.neg_apply, abs_neg]
    refine hx.trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hmono (τ / 2) (t / 2) (half_pos hτ)
      (by linarith)) hC.le) hdn (norm_nonneg _)
      (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))

/-- Lipschitz continuity in time, in `L^∞`. -/
theorem ae_abs_orbit_sub_le (h : Setting (openSquare z l) ν ψ M) (F : HU (openSquare z l))
    {τ K : ℝ} (hτ : 0 < τ)
    (hK : ∀ t, τ ≤ t → ∀ᵐ x ∂(volume.restrict (openSquare z l)),
      |(orbit h F t - src h F t) x| ≤ K) {s t : ℝ} (hs : τ ≤ s) (ht : τ ≤ t) :
    ∀ᵐ x ∂(volume.restrict (openSquare z l)),
      |orbit h F t x - orbit h F s x| ≤ K * |t - s| := by
  have := Spaces.isFiniteMeasure_openSquare z l
  have key : ∀ G : HU (openSquare z l), |⟪orbit h F t - orbit h F s, G⟫| ≤
      K * |t - s| * ∫ x in openSquare z l, |G x| := by
    intro G
    have hd : ∀ r ∈ Ici τ, HasDerivWithinAt (fun r => ⟪orbit h F r, G⟫)
        ⟪orbit h F r - src h F r, G⟫ (Ici τ) r := by
      intro r hr
      have d := (hasDerivAt_orbit h F (hτ.trans_le hr)).inner ℝ (hasDerivAt_const r G)
      rw [inner_zero_right, zero_add] at d
      exact d.hasDerivWithinAt
    have hb : ∀ r ∈ Ici τ, ‖⟪orbit h F r - src h F r, G⟫‖ ≤
        K * ∫ x in openSquare z l, |G x| := by
      intro r hr
      rw [inner_HU (ae_eq_refl _) (ae_eq_refl _), ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        (((Lp.memLp G).integrable one_le_two).abs.const_mul K) ?_
      filter_upwards [hK r hr] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have := (convex_Ici τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht
    rw [← inner_sub_left, Real.norm_eq_abs, Real.norm_eq_abs] at this
    linarith [show K * (∫ x in openSquare z l, |G x|) * |t - s| =
      K * |t - s| * ∫ x in openSquare z l, |G x| by ring]
  have e : ∀ (w G : HU (openSquare z l)), ∫ x in openSquare z l, w x * G x = ⟪w, G⟫ :=
    fun w G => (inner_HU (ae_eq_refl _) (ae_eq_refl _)).symm
  set w := orbit h F t - orbit h F s with hw
  have up : ∀ᵐ x ∂(volume.restrict (openSquare z l)), w x ≤ K * |t - s| := by
    refine ae_le_of_integral_mul_le _ fun G => ?_
    rw [e]
    exact (le_abs_self _).trans (key G)
  have down : ∀ᵐ x ∂(volume.restrict (openSquare z l)), (-w) x ≤ K * |t - s| := by
    refine ae_le_of_integral_mul_le _ fun G => ?_
    rw [e, inner_neg_left]
    exact (neg_le_abs _).trans (key G)
  filter_upwards [up, down, Lp.coeFn_neg w,
    Lp.coeFn_sub (orbit h F t) (orbit h F s)] with x h1 h2 h3 h4
  rw [h3, Pi.neg_apply] at h2
  rw [← hw, Pi.sub_apply] at h4
  rw [← h4, abs_le]
  exact ⟨neg_le.1 h2, h1⟩

/-- The modulus of continuity in `x`, uniform in `t ≥ τ`. -/
theorem exists_holder (h : Setting (openSquare z l) ν ψ M) (hψ : Continuous ψ)
    (F : HU (openSquare z l)) {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hrU : Metric.closedBall x₀ r ⊆ openSquare z l) {τ : ℝ} (hτ : 0 < τ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ t, τ ≤ t → ∃ v : Plane → ℝ,
      orbit h F t =ᵐ[volume.restrict (Metric.ball x₀ (r / 2))] v ∧
      ∀ y ∈ Metric.ball x₀ (r / 2), ∀ y' ∈ Metric.ball x₀ (r / 2),
        |v y - v y'| ≤ C * dist y y' ^ a := by
  obtain ⟨m, hm⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (hψ.sub continuous_const (g := fun _ => ψ x₀)).continuousOn
  obtain ⟨a, ha, -, hH⟩ := InteriorHolder.proof ν m h.pos
  obtain ⟨C, -, hC⟩ := hH r hr
  obtain ⟨K, hK0, hK⟩ := exists_bounds h hψ F hτ
  refine ⟨a, C * K, ha, fun t ht => ?_⟩
  have ht0 : 0 < t := hτ.trans_le ht
  have hBU : Metric.ball x₀ r ⊆ openSquare z l := Metric.ball_subset_closedBall.trans hrU
  have hμ : volume.restrict (Metric.ball x₀ r) ≤ volume.restrict (openSquare z l) :=
    Measure.restrict_mono hBU le_rfl
  set g₀ : HU (openSquare z l) := src h F t - orbit h F t with hg0
  set g : Plane → ℝ := fun y => max (-K) (min K (g₀ y)) with hg
  have hgm : Measurable g :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable g₀).measurable)
  have hgK : ∀ y, |g y| ≤ K := fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgae : g =ᵐ[volume.restrict (openSquare z l)] g₀ := by
    have e : g₀ = -(orbit h F t - src h F t) := by rw [hg0, neg_sub]
    filter_upwards [(hK t ht).2, Lp.coeFn_neg (orbit h F t - src h F t)] with y hy h2
    rw [← e, Pi.neg_apply] at h2
    have h3 : |g₀ y| ≤ K := by rw [h2, abs_neg]; exact hy
    rw [abs_le] at h3
    rw [hg]
    dsimp only
    rw [min_eq_right h3.2, max_eq_right h3.1]
  have hV := mem_V.1 (orbit_mem_V h F ht0)
  have hH1 : IsH1 (Metric.ball x₀ r) (orbit h F t) (gradOrbit h F t) :=
    hV.toIsH1.mono Metric.isOpen_ball hBU
  refine hC ψ g _ _ x₀ K hψ.continuousOn (fun y hy => ?_) hgm (fun y _ => hgK y) hH1
    (fun φ hφ => ?_) (ae_mono hμ (hK t ht).1)
  · have := hm y (Metric.ball_subset_closedBall hy)
    rwa [Real.norm_eq_abs] at this
  -- the equation on the disk
  have hφU : IsTest (openSquare z l) φ := ⟨hφ.contDiff, hφ.compact, hφ.support.trans hBU⟩
  have restrict : ∀ f : Plane → ℝ, (∀ y ∉ Metric.ball x₀ r, f y = 0) →
      ∫ y in Metric.ball x₀ r, f y = ∫ y in openSquare z l, f y := fun f hf => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hf y fun h' => hy (hBU h')]
  rw [restrict _ fun y hy => by rw [hφ.gradient_eq_zero_of_notMem hy, inner_zero_right],
    restrict _ fun y hy => by rw [hφ.eq_zero_of_notMem hy, mul_zero]]
  have e1 := inner_orbit_sub_src h F ht0 (test_mem_V hφU)
  rw [← integral_flux h.stream (ae_eq_refl _) (coeFn_testGrad hφU)] at e1
  have e2 : ⟪g₀, testFun hφU⟫ = ∫ y in openSquare z l, g y * φ y :=
    inner_HU hgae.symm (coeFn_testFun hφU)
  have e3 : ⟪g₀, testFun hφU⟫ = -⟪orbit h F t - src h F t, testFun hφU⟫ := by
    rw [hg0, ← inner_neg_left, neg_sub]
  dsimp only at e1
  linarith

end SquareSemi

open SquareSemi

/-- The continuous version of `𝖳_t^Λ f(x)` for bounded `f`, §12.1. -/
theorem EvolutionContinuousVersion.proof : EvolutionContinuousVersion.Stmt := by
  intro ν l ψ f z hν hψ _ hfm hfb
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  have := Spaces.isFiniteMeasure_openSquare z l
  have hf : MemLp f 2 (volume.restrict (openSquare z l)) :=
    MemLp.of_bound hfm.aestronglyMeasurable Cf
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCf x)
  set F := hf.toLp f with hF
  have hU := h.isOpen
  -- the version
  set w : ℝ → Plane → ℝ := fun t x => if 0 < t then
    limUnder atTop (fun n : ℕ => ⨍ y in Metric.ball x (1 / (n + 1)), orbit h F t y)
    else orbit h F t x with hw
  have hrad : ∀ x₀ ∈ openSquare z l, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ openSquare z l :=
    fun x₀ hx₀ => Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hval : ∀ (t : ℝ), 0 < t → ∀ (v : Plane → ℝ) (x₀ x : Plane) (ρ C a : ℝ), 0 < a →
      x ∈ Metric.ball x₀ ρ → orbit h F t =ᵐ[volume.restrict (Metric.ball x₀ ρ)] v →
      (∀ y ∈ Metric.ball x₀ ρ, ∀ y' ∈ Metric.ball x₀ ρ, |v y - v y'| ≤ C * dist y y' ^ a) →
      w t x = v x := by
    intro t ht v x₀ x ρ C a ha hx hae hv
    rw [hw]
    dsimp only
    rw [ite_eq_left ht]
    exact (tendsto_average_ball Metric.isOpen_ball hx ha hae hv).limUnder_eq
  have hwae : ∀ t, 0 ≤ t → w t =ᵐ[volume.restrict (openSquare z l)] orbit h F t := by
    intro t ht
    rcases ht.eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun x => ?_
      rw [hw, ← h0]
      dsimp only
      rw [ite_eq_right (lt_irrefl 0)]
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
    have hx₀U : x₀ ∈ openSquare z l := (Classical.not_imp.1 hx₀).1
    obtain ⟨r, hr, hrU⟩ := hrad x₀ hx₀U
    obtain ⟨a, C, ha, hH⟩ := exists_holder h hψ F hr hrU h0
    obtain ⟨v, hae, hv⟩ := hH t le_rfl
    refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x₀ (half_pos hr)), ?_⟩
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hae
    refine measure_mono_null (fun x hx => ?_) hae
    refine Classical.not_imp.2 ⟨hx.2, fun heq => (Classical.not_imp.1 hx.1).2 ?_⟩
    rw [hval t h0 v x₀ x _ C a ha hx.2
      (by rwa [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff]) hv, ← heq]
  obtain ⟨u, p, hu, hut, -⟩ := exists_evolution h hf
  have huw : ∀ t, 0 ≤ t → u t =ᵐ[volume.restrict (openSquare z l)] w t := fun t ht => by
    rw [hut t]
    exact (hwae t ht).symm
  refine ⟨w, ⟨p, ?_⟩, ?_⟩
  · refine ⟨fun t ht => (hu.memLp t ht).ae_eq (huw t ht), hu.gradMeasurable, ?_, hu.gradSq,
      fun φ hφ t ht => ?_⟩
    · filter_upwards [hu.isH10, ae_restrict_mem measurableSet_Ioi] with t h1 ht
      exact h1.congr_ae (huw t (le_of_lt ht)) (ae_eq_refl _)
    · rw [← hu.eqn φ hφ t ht]
      refine integral_congr_ae ?_
      filter_upwards [huw t ht] with x hx
      rw [hx]
  · rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
    refine ContinuousAt.continuousWithinAt ?_
    have ht₀' : 0 < t₀ := ht₀
    set τ := t₀ / 2 with hτdef
    have hτ : 0 < τ := half_pos ht₀'
    obtain ⟨r, hr, hrU⟩ := hrad x₀ hx₀
    obtain ⟨a, C, ha, hH⟩ := exists_holder h hψ F hr hrU hτ
    obtain ⟨K, hK0, hK⟩ := exists_bounds h hψ F hτ
    set B := Metric.ball x₀ (r / 2) with hB
    have hx₀B : x₀ ∈ B := Metric.mem_ball_self (half_pos hr)
    have hBU : B ⊆ openSquare z l := (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hrU
    have hτt₀ : τ ≤ t₀ := half_le_self ht₀'.le
    have hlip : ∀ t, τ ≤ t → |w t x₀ - w t₀ x₀| ≤ K * |t - t₀| := by
      intro t ht
      obtain ⟨v, hae, hv⟩ := hH t ht
      obtain ⟨v₀, hae₀, hv₀⟩ := hH t₀ hτt₀
      have hdiff := ae_mono (Measure.restrict_mono hBU le_rfl)
        (ae_abs_orbit_sub_le h F hτ (fun s hs => (hK s hs).2) hτt₀ ht)
      have T := tendsto_average_ball Metric.isOpen_ball hx₀B ha hae hv
      have T₀ := tendsto_average_ball Metric.isOpen_ball hx₀B ha hae₀ hv₀
      rw [hval t (hτ.trans_le ht) v x₀ x₀ _ C a ha hx₀B hae hv,
        hval t₀ ht₀' v₀ x₀ x₀ _ C a ha hx₀B hae₀ hv₀]
      -- the difference of the two versions is Hölder continuous and bounded a.e.
      set m : Plane → ℝ := fun y => min |v y - v₀ y| (K * |t - t₀|) with hm
      have hcont : ∀ (q : Plane → ℝ), (∀ y ∈ B, ∀ y' ∈ B, |q y - q y'| ≤ C * dist y y' ^ a) →
          ContinuousOn q B := by
        intro q hq y hy
        refine ContinuousAt.continuousWithinAt ?_
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have h1 : Tendsto (fun y' => C * dist y' y ^ a) (𝓝 y) (𝓝 0) := by
          have := ((tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 y))).rpow_const
            (Or.inr ha.le)).const_mul C
          rwa [Real.zero_rpow ha.ne', mul_zero] at this
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
        exact hq y' hy' y hy
      have hc1 : ContinuousOn (fun y => |v y - v₀ y|) B := ((hcont v hv).sub (hcont v₀ hv₀)).abs
      have heq : m =ᵐ[volume.restrict B] fun y => |v y - v₀ y| := by
        filter_upwards [hdiff, hae, hae₀] with y h1 h2 h3
        rw [h2, h3] at h1
        exact min_eq_left h1
      have := Measure.eqOn_open_of_ae_eq heq Metric.isOpen_ball (hc1.inf continuousOn_const) hc1
      have h1 : min |v x₀ - v₀ x₀| (K * |t - t₀|) = |v x₀ - v₀ x₀| := this hx₀B
      exact min_eq_left_iff.1 h1
    have hbound : ∀ᶠ q : ℝ × Plane in 𝓝 (t₀, x₀),
        ‖w q.1 q.2 - w t₀ x₀‖ ≤ C * dist q.2 x₀ ^ a + K * |q.1 - t₀| := by
      have h1 : ∀ᶠ q : ℝ × Plane in 𝓝 (t₀, x₀), τ < q.1 :=
        continuous_fst.continuousAt.eventually_const_lt (half_lt_self ht₀')
      have h2 : ∀ᶠ q : ℝ × Plane in 𝓝 (t₀, x₀), q.2 ∈ B :=
        continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx₀B)
      filter_upwards [h1, h2] with q hq1 hq2
      obtain ⟨v, hae, hv⟩ := hH q.1 hq1.le
      have hq0 : 0 < q.1 := hτ.trans hq1
      have e1 := hval q.1 hq0 v x₀ q.2 _ C a ha hq2 hae hv
      have e2 := hval q.1 hq0 v x₀ x₀ _ C a ha hx₀B hae hv
      have h3 : |w q.1 q.2 - w q.1 x₀| ≤ C * dist q.2 x₀ ^ a := by
        rw [e1, e2]
        exact hv _ hq2 _ hx₀B
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (w q.1 x₀) _).trans (add_le_add h3 (hlip q.1 hq1.le))
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    have c1 : Continuous fun q : ℝ × Plane => C * dist q.2 x₀ ^ a + K * |q.1 - t₀| :=
      (continuous_const.mul ((continuous_snd.dist continuous_const).rpow_const
        fun _ => Or.inr ha.le)).add
        (continuous_const.mul (continuous_fst.sub continuous_const).abs)
    have := c1.tendsto (t₀, x₀)
    simpa [Real.zero_rpow ha.ne'] using this

end PlanarASD
