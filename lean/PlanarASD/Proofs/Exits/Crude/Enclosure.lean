module

public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Statements.Exits.Units
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.Crude.Point
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Process.Unique
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! `EnclosureCrude.Stmt`, Lemma 13.5 for `F ≤ 0`: the mean of the exit transform by Lemma
13.1, Fubini's theorem, Markov's inequality and the Borel-Cantelli lemma over `R = 3^n`, and then
the pointwise bound of `PlanarASD.CrudeRing.point_bound`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

namespace CrudeRing

/-- `e^{-R^a} ≤ R^{-K}/2` for large `R`. -/
private theorem eventually_exp {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-R ^ a) ≤ R ^ (-K) / 2 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / a) 1 one_pos).comp
    (tendsto_rpow_atTop ha)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_gt_atTop 0] with R hR hR0
  have e : (R ^ a) ^ (K / a) = R ^ K := by
    rw [← Real.rpow_mul hR0.le, mul_div_cancel₀ K ha.ne']
  simp only [Function.comp_def, e, neg_one_mul] at hR
  rw [Real.rpow_neg hR0.le, inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The choice of `ζ` in Lemma 13.1, proof of Lemma 13.5: with `ρ = R^{1+θ}/4` and
`T = R^{z(1+θ/4)}` the ratio `T^{1/z+ζ}/ρ` is at most `4 R^{-θ/2}`. -/
private theorem ratio_le {R z θ : ℝ} (hR : 1 ≤ R) (hz : 0 < z) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (R ^ (z * (1 + θ / 4))) ^ (1 / z + θ / (8 * z)) / (R ^ (1 + θ) / 4) ≤
      4 * R ^ (-(θ / 2)) := by
  have hR0 : 0 < R := by linarith
  have e : z * (1 + θ / 4) * (1 / z + θ / (8 * z)) = (1 + θ / 4) * (1 + θ / 8) := by
    field_simp
  have h1 : (R ^ (z * (1 + θ / 4))) ^ (1 / z + θ / (8 * z)) ≤ R ^ (1 + θ / 2) := by
    rw [← Real.rpow_mul hR0.le, e]
    exact Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
  have h2 : R ^ (1 + θ / 2) = R ^ (-(θ / 2)) * R ^ (1 + θ) := by
    rw [← Real.rpow_add hR0]
    ring_nf
  have h3 : 0 < R ^ (1 + θ) := Real.rpow_pos_of_pos hR0 _
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans_eq (h2.trans ?_)
  ring

/-- The two error terms of the mean of `w` are at most `R^{-K}` for large `R`, proof of
Lemma 13.5. -/
private theorem eventually_mean (C : ℝ) (hC : 0 < C) {z θ K : ℝ} (hz : 0 < z) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hK : 0 < K) :
    ∀ᶠ R : ℝ in atTop,
      C * ((R ^ (z * (1 + θ / 4))) ^ (1 / z + θ / (8 * z)) / (R ^ (1 + θ) / 4)) ^
          (2 * (K + 1) / θ) + Real.exp (-R ^ (z * θ / 4)) ≤ R ^ (-K) := by
  set M := 2 * (K + 1) / θ with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [eventually_exp (a := z * θ / 4) (by positivity) K, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * C * (4 : ℝ) ^ M)] with R hexp hR hRC
  have hR0 : 0 < R := by linarith
  have h1 : C * ((R ^ (z * (1 + θ / 4))) ^ (1 / z + θ / (8 * z)) / (R ^ (1 + θ) / 4)) ^ M ≤
      R ^ (-K) / 2 := by
    have hbase : 0 ≤ (R ^ (z * (1 + θ / 4))) ^ (1 / z + θ / (8 * z)) / (R ^ (1 + θ) / 4) := by
      positivity
    have h2 := Real.rpow_le_rpow hbase (ratio_le hR hz hθ hθ1) hM0.le
    have e : -(θ / 2) * M = -K + -1 := by rw [hM]; field_simp; ring
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le (-(θ / 2)),
      e,       Real.rpow_add hR0 (-K) (-1), Real.rpow_neg_one] at h2
    refine (mul_le_mul_of_nonneg_left h2 hC.le).trans ?_
    have h3 : C * (4 : ℝ) ^ M * R⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le (-K))
    calc C * ((4 : ℝ) ^ M * (R ^ (-K) * R⁻¹)) = R ^ (-K) * (C * (4 : ℝ) ^ M * R⁻¹) := by ring
      _ ≤ R ^ (-K) * (1 / 2) := h4
      _ = R ^ (-K) / 2 := by ring
  linarith

/-- A stream of the class `𝒮` oscillates by less than `R` on the disk of radius `2R`, for large `R`
(the proof of Lemma 13.5 takes this from Lemma 4.2). -/
private theorem eventually_small {f : Plane → ℝ} (hf : IsSublinear f) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ Metric.ball (0 : Plane) (2 * R), |f x| ≤ R / 2 := by
  obtain ⟨M, β, hβ0, hβ1, -, hM⟩ := hf
  have h := (tendsto_rpow_atTop (show 0 < 1 - β by linarith)).eventually_ge_atTop
    (2 * max M 0 * (3 : ℝ) ^ β)
  filter_upwards [h, eventually_ge_atTop 1] with R hR hR1 x hx
  have hR0 : 0 < R := by linarith
  have hx' : ‖x‖ < 2 * R := by simpa using hx
  have h1 : (1 + ‖x‖) ^ β ≤ (3 : ℝ) ^ β * R ^ β := by
    rw [← Real.mul_rpow (by norm_num) hR0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0
  have h2 : |f x| ≤ max M 0 * ((3 : ℝ) ^ β * R ^ β) :=
    (hM x).trans ((mul_le_mul_of_nonneg_right (le_max_left M 0)
      (Real.rpow_nonneg (by positivity) _)).trans
        (mul_le_mul_of_nonneg_left h1 (le_max_right M 0)))
  have h3 := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hR0.le β)
  have e : R ^ (1 - β) * R ^ β = R := by
    rw [← Real.rpow_add hR0, sub_add_cancel, Real.rpow_one]
  rw [e] at h3
  nlinarith

/-- Borel-Cantelli with a geometric bound that holds from some index on. -/
private theorem ae_eventually_notMem_of_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ → Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop, P (s n) ≤ ENNReal.ofReal (c * (1 / 3) ^ n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ s n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  have hsum : Summable fun i : ℕ => c * (1 / 3 : ℝ) ^ (i + n₀) :=
    ((summable_nat_add_iff n₀).2
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left c
  have htsum : ∑' i, P (s (i + n₀)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' i : ℕ, ENNReal.ofReal (c * (1 / 3) ^ (i + n₀))) ?_
      (ENNReal.tsum_le_tsum fun i => hn₀ _ (Nat.le_add_left _ _))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hc (by positivity)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨n₁ + n₀, fun n hn => ?_⟩
  have h1 := hn₁ (n - n₀) (by lia)
  rwa [Nat.sub_add_cancel (by lia)] at h1

end CrudeRing

open CrudeRing in
/-- **Lemma 13.5** for `F ≤ 0`, from Lemma 13.1. -/
theorem EnclosureCrude.proof_of (hE : ExitCrude.Stmt) : EnclosureCrude.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ν hν θ N hθ hθ1 hN Ω _ Pr _ ψ hψ
  set z := walkExponent γ α with hzdef
  have hmax : max (excess γ α) 0 = 0 := max_eq_right hF
  have hz : 0 < z := by
    rw [hzdef, walkExponent, hmax]
    linarith [hγ.2]
  set K := 2 * N + 5 with hKdef
  have hK : 0 < K := by linarith
  set M := 2 * (K + 1) / θ with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨C, hC, hcrude⟩ := hE φ μ hφ hμ γ hγ α hα ν (θ / (8 * z)) M hν (by positivity) hM
  have hcr := hcrude Ω Pr ψ hψ
  have hsub := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  obtain ⟨Q, hQ⟩ := StreamKernelExists.proof ν hν
  have := hQ.isMarkovKernel
  have hmk : ∀ f : C(Plane, ℝ), IsMarkovKernel (streamLaw Q f) := fun f =>
    Kernel.IsMarkovKernel.comap Q (by fun_prop)
  have hψm : Measurable ψ := hψ.measurable
  obtain ⟨CM, hCM, hpoint⟩ := point_bound
  -- `Λ`, `λ` and `w` in terms of `R`
  set w : ℝ → Ω → Plane → ℝ := fun R ω y =>
    exitLaplace (streamLaw Q (ψ ω)) (openSquare 0 (R ^ (1 + θ))) (R ^ z)⁻¹ y with hwdef
  have hwm : ∀ R : ℝ, Measurable fun p : Ω × Plane => ENNReal.ofReal (w R p.1 p.2) := by
    intro R
    have h := measurable_exitLaplace_stream Q
      (InverseAsm.isOpen_openSquare 0 (R ^ (1 + θ))) (R ^ z)⁻¹
    exact (h.comp ((hψm.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  set g : ℝ → Ω → ℝ≥0∞ := fun R ω =>
    ∫⁻ y in Metric.ball (0 : Plane) (2 * R), ENNReal.ofReal (w R ω y) with hgdef
  -- the mean of `w`, proof of Lemma 13.5
  have hmean : ∀ᶠ R : ℝ in atTop, ∀ y : Plane, ‖y‖ < 2 * R →
      ∫⁻ ω, ENNReal.ofReal (w R ω y) ∂Pr ≤ ENNReal.ofReal (R ^ (-K)) := by
    filter_upwards [eventually_mean C hC hz hθ hθ1 hK, eventually_ge_atTop 1,
      (tendsto_rpow_atTop hθ).eventually_ge_atTop 8] with R herr hR hRθ y hy
    have hR0 : 0 < R := by linarith
    set T : ℝ≥0 := (R ^ (z * (1 + θ / 4))).toNNReal with hTdef
    have hTc : (T : ℝ) = R ^ (z * (1 + θ / 4)) := Real.coe_toNNReal _ (Real.rpow_nonneg hR0.le _)
    have hT1 : 1 ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, hTc]
      exact Real.one_le_rpow hR (mul_nonneg hz.le (by linarith))
    set ρ := R ^ (1 + θ) / 4 with hρdef
    have hρ : 0 < ρ := by positivity
    have hl : R ^ (1 + θ) = R * R ^ θ := by rw [Real.rpow_add hR0, Real.rpow_one]
    have hfar : ρ + ‖y‖ ≤ R ^ (1 + θ) / 2 := by
      have := mul_le_mul_of_nonneg_left hRθ hR0.le
      rw [hρdef, hl]
      linarith
    have hlam : (0 : ℝ) ≤ (R ^ z)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hR0.le _)
    have hlamT : -(R ^ z)⁻¹ * (T : ℝ) = -R ^ (z * θ / 4) := by
      have e : z * (1 + θ / 4) = z + z * θ / 4 := by ring
      rw [hTc, e, Real.rpow_add hR0, neg_mul, inv_mul_cancel_left₀]
      exact (Real.rpow_pos_of_pos hR0 _).ne'
    have hQm : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (streamLaw Q (ψ ω)) := by
      filter_upwards [hsub] with ω hω
      exact hQ.isDiffusion (ψ ω) hω
    obtain ⟨hm, hle⟩ := hcr T ρ y hT1 hρ _ hQm
    have hpt : ∀ ω, ENNReal.ofReal (w R ω y) ≤
        streamLaw Q (ψ ω) y (reaches y ρ T) + ENNReal.ofReal (Real.exp (-R ^ (z * θ / 4))) := by
      intro ω
      have := hmk (ψ ω)
      rw [← hlamT]
      exact exitLaplace_le _ (InverseAsm.isOpen_openSquare _ _) hlam T y
        (exit_subset_reaches hfar T)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add hle le_rfl).trans ?_
    rw [hmax, add_zero, ← hzdef, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le, hTc]
    exact ENNReal.ofReal_le_ofReal herr
  -- Fubini, Markov and Borel-Cantelli over `R = 3^n`
  have h3 : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbad : ∀ᶠ n : ℕ in atTop,
      Pr {ω | ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-(2 * N + 2))) ≤ g ((3 : ℝ) ^ n) ω} ≤
        ENNReal.ofReal (16 * (1 / 3) ^ n) := by
    filter_upwards [h3.eventually hmean] with n hn
    set R := (3 : ℝ) ^ n with hRdef
    have hR0 : 0 < R := by positivity
    have hgm : Measurable (g R) := (hwm R).lintegral_prod_right'
    have hball : volume (Metric.ball (0 : Plane) (2 * R)) ≤ ENNReal.ofReal ((4 * R) ^ 2) := by
      rw [← InverseAsm.volume_openSquare 0 (show 0 < 4 * R by positivity)]
      refine measure_mono fun x hx i => ?_
      have h1 := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h1
      have h2 : ‖x‖ < 2 * R := by simpa using hx
      rw [PiLp.zero_apply, sub_zero]
      linarith
    have hint : ∫⁻ ω, g R ω ∂Pr ≤ ENNReal.ofReal (R ^ (-K) * (4 * R) ^ 2) := by
      calc ∫⁻ ω, g R ω ∂Pr
          = ∫⁻ y in Metric.ball (0 : Plane) (2 * R), ∫⁻ ω, ENNReal.ofReal (w R ω y) ∂Pr :=
            lintegral_lintegral_swap (hwm R).aemeasurable
        _ ≤ ∫⁻ _ in Metric.ball (0 : Plane) (2 * R), ENNReal.ofReal (R ^ (-K)) :=
            setLIntegral_mono measurable_const fun y hy => hn y (by simpa using hy)
        _ = ENNReal.ofReal (R ^ (-K)) * volume (Metric.ball (0 : Plane) (2 * R)) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (R ^ (-K)) * ENNReal.ofReal ((4 * R) ^ 2) := by gcongr
        _ = ENNReal.ofReal (R ^ (-K) * (4 * R) ^ 2) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _)).symm
    have ht : 0 < R ^ (-(2 * N + 2)) := Real.rpow_pos_of_pos hR0 _
    have e : R ^ (-K) * (4 * R) ^ 2 = R ^ (-(2 * N + 2)) * (16 * (1 / 3) ^ n) := by
      have e1 : (1 / 3 : ℝ) ^ n = R⁻¹ := by rw [one_div, inv_pow]
      have e2 : -K = -(2 * N + 2) + (-1) + (-((2 : ℕ) : ℝ)) := by rw [hKdef]; push_cast; ring
      rw [e1, e2, Real.rpow_add hR0, Real.rpow_add hR0, Real.rpow_neg_one,
        Real.rpow_neg hR0.le ((2 : ℕ) : ℝ), Real.rpow_natCast]
      field_simp
      ring
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [← ENNReal.ofReal_mul ht.le, ← e]
    exact (mul_meas_ge_le_lintegral hgm _).trans hint
  -- one stream
  filter_upwards [hsub, ae_eventually_notMem_of_geometric (by norm_num) hbad]
    with ω hω hgood L hL
  have hLQ : L = streamLaw Q (ψ ω) :=
    DiffusionUnique.proof ν (ψ ω) _ _ hν (ψ ω).continuous hL (hQ.isDiffusion (ψ ω) hω)
  have := hmk (ψ ω)
  filter_upwards [hgood, h3.eventually (eventually_small hω), h3.eventually_ge_atTop 1,
    h3.eventually ((tendsto_rpow_atTop hθ).eventually_ge_atTop 8),
    h3.eventually_ge_atTop (Real.exp 1 * (CM * (1 + 1 / ν)))] with n hn hsmall hR hRθ hRe y hy
  have e1 : (3 : ℝ) ^ ((n : ℝ) * (1 + θ)) = ((3 : ℝ) ^ n) ^ (1 + θ) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have e2 : (3 : ℝ) ^ ((n : ℝ) * z) = ((3 : ℝ) ^ n) ^ z := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have e3 : (3 : ℝ) ^ (-((n : ℝ) * N)) = ((3 : ℝ) ^ n) ^ (-N) := by
    rw [← mul_neg, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [e1, e2, e3, hLQ]
  set R := (3 : ℝ) ^ n with hRdef
  have hR0 : 0 < R := by positivity
  have h4R : 4 * R ≤ R ^ (1 + θ) := by
    rw [Real.rpow_add hR0, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hRθ hR0.le
    linarith
  have hsmallw := hpoint ν (ψ ω) (streamLaw Q (ψ ω)) hν (hQ.isDiffusion (ψ ω) hω) R
    (R ^ (1 + θ)) (R ^ z)⁻¹ (R ^ (-(2 * N + 2))) hR h4R
    (inv_pos.2 (Real.rpow_pos_of_pos hR0 _)) (Real.rpow_nonneg hR0.le _) hsmall
    (not_le.1 hn).le y hy
  have hsqrt : √(R ^ (-(2 * N + 2))) = R ^ (-N) * R⁻¹ := by
    have e : -(2 * N + 2) = (-N + -1) * ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_mul hR0.le, Real.rpow_natCast, Real.sqrt_sq (Real.rpow_nonneg hR0.le _),
      Real.rpow_add hR0, Real.rpow_neg_one]
  have hT : 0 < (R ^ z).toNNReal := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hR0 _)
  refine (reaches_le_exitLaplace _ hT y).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hR0.le _)]
  rw [hsqrt] at hsmallw
  refine (mul_le_mul_of_nonneg_left hsmallw (Real.exp_pos 1).le).trans ?_
  have h5 : Real.exp 1 * (CM * (1 + 1 / ν)) * R⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hR0]
    exact hRe
  calc Real.exp 1 * (CM * (1 + 1 / ν) * (R ^ (-N) * R⁻¹))
      = R ^ (-N) * (Real.exp 1 * (CM * (1 + 1 / ν)) * R⁻¹) := by ring
    _ ≤ R ^ (-N) * 1 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hR0.le _)
    _ = R ^ (-N) := mul_one _

end PlanarASD
