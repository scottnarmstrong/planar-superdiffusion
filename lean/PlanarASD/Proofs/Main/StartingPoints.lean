module

public import PlanarASD.Proofs.Main.PathLimit
public import PlanarASD.Proofs.Density.AssemblyDiffusion
import Mathlib.MeasureTheory.Measure.Prod

/-! From the origin to all starting points, §3.4: invariance of the law of the stream, the theorem
of Fubini, and the Markov property at time one. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- If `a → ∞` and `b - a` is bounded, then `log b - log a → 0`. -/
theorem tendsto_log_sub_log {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {M : ℝ}
    (ha : Tendsto a l atTop) (h : ∀ i, |b i - a i| ≤ M) :
    Tendsto (fun i => Real.log (b i) - Real.log (a i)) l (𝓝 0) := by
  have h0 : Tendsto (fun i => M / a i) l (𝓝 0) := ha.const_div_atTop M
  have h1 : Tendsto (fun i => b i / a i - 1) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ha.eventually_gt_atTop 0] with i hi
    have : b i / a i - 1 = (b i - a i) / a i := by field_simp
    rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hi]
    gcongr
    exact h i
  have h2 : Tendsto (fun i => b i / a i) l (𝓝 1) := by simpa using h1.add_const 1
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at h3
  refine h3.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, h2.eventually (lt_mem_nhds one_pos)] with i hi hb
  have hb' : b i ≠ 0 := fun h => by simp [h] at hb
  exact Real.log_div hb' hi.ne'

/-- The last step of §3.4: the limit does not see the time shift by one and the change of the
starting point. -/
theorem tendsto_of_shift_one {β : ℝ} (hβ : 0 < β) {ω : Path} (x : Plane)
    (h : Tendsto (fun s : ℝ≥0 => Real.log ‖ω (1 + s) - ω 1‖ / Real.log s) atTop (𝓝 β)) :
    Tendsto (fun t : ℝ≥0 => Real.log ‖ω t - x‖ / Real.log t) atTop (𝓝 β) := by
  have hc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hl : Tendsto (fun s : ℝ≥0 => Real.log s) atTop atTop := Real.tendsto_log_atTop.comp hc
  have hlu : Tendsto (fun s : ℝ≥0 => Real.log ‖ω (1 + s) - ω 1‖) atTop atTop := by
    refine (h.pos_mul_atTop hβ hl).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with s hs
    exact div_mul_cancel₀ _ hs.ne'
  have hu : Tendsto (fun s : ℝ≥0 => ‖ω (1 + s) - ω 1‖) atTop atTop :=
    tendsto_atTop_mono (fun s => Real.log_le_self (norm_nonneg _)) hlu
  have d1 := (tendsto_log_sub_log (b := fun s : ℝ≥0 => ‖ω (1 + s) - x‖) (M := ‖ω 1 - x‖) hu
    fun s => by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
      congr 1; abel).div_atTop hl
  have d2 := (tendsto_log_sub_log (b := fun s : ℝ≥0 => 1 + (s : ℝ)) (M := 1) hc
    fun s => by simp).div_atTop hl
  have h1 : Tendsto (fun s : ℝ≥0 => Real.log ‖ω (1 + s) - x‖ / Real.log ((1 + s : ℝ≥0) : ℝ))
      atTop (𝓝 β) := by
    have := (h.add d1).div (d2.const_add 1) (by norm_num)
    simp only [add_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0, eventually_gt_atTop 0] with s hs hs0
    have h2 : 0 < Real.log (1 + s) := by
      have : (0 : ℝ) < s := hs0
      exact Real.log_pos (by linarith)
    push_cast
    simp only [Pi.div_apply]
    rw [← add_div, sub_div, div_self hs.ne', add_sub_cancel, add_sub_cancel,
      div_div_div_cancel_right₀ hs.ne']
  have ht : Tendsto (fun t : ℝ≥0 => t - 1) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop (b + 1)] with t ht using le_tsub_of_add_le_right ht
  refine (h1.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht1
  simp only [Function.comp_apply, add_tsub_cancel_of_le ht1]

theorem IsSublinear.recentre {ψ : C(Plane, ℝ)} (h : IsSublinear ψ) (x : Plane) :
    IsSublinear (recentre x ψ) := by
  obtain ⟨M, β, h0, h1, hc, hb⟩ := h
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (hb 0)
  refine ⟨M * (1 + ‖x‖) ^ β + M * (1 + ‖x‖) ^ β, β, h0, h1, (PlanarASD.recentre x ψ).continuous,
    fun y => ?_⟩
  have e1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ β := Real.one_le_rpow (by linarith [norm_nonneg y]) h0
  have e2 : (1 + ‖x + y‖) ^ β ≤ (1 + ‖x‖) ^ β * (1 + ‖y‖) ^ β := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ h0
    nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y,
      mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  have e3 : 0 ≤ M * (1 + ‖x‖) ^ β := by positivity
  calc |ψ (x + y) - ψ x| ≤ |ψ (x + y)| + |ψ x| := abs_sub _ _
    _ ≤ M * ((1 + ‖x‖) ^ β * (1 + ‖y‖) ^ β) + M * (1 + ‖x‖) ^ β * (1 + ‖y‖) ^ β :=
        add_le_add ((hb _).trans (by gcongr)) ((hb x).trans (le_mul_of_one_le_right e3 e1))
    _ = _ := by ring

/-- **All starting points**, §3.4. -/
theorem ae_all_starts (hU : DiffusionUnique.Stmt) (hQ : StreamKernelExists.Stmt)
    (hD : DiffusionDensity.Stmt) (hT : DiffusionScaling.Stmt) {Ω : Type} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ψ : Ω → C(Plane, ℝ)} (hψ : Measurable ψ)
    (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω))
    (hinv : ∀ x, Pr.map (fun ω => recentre x (ψ ω)) = Pr.map ψ) {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (h : ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L → ∀ᵐ X ∂L 0, X ∈ goodPaths β) :
    ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L → ∀ x, ∀ᵐ X ∂L x,
      Tendsto (fun t : ℝ≥0 => Real.log ‖X t - x‖ / Real.log t) atTop (𝓝 β) := by
  obtain ⟨Q, hQ⟩ := hQ ν hν
  obtain ⟨C, -, hD⟩ := hD
  have hg := (measurableSet_goodPaths β).compl
  let S : Set C(Plane, ℝ) := {f | Q (f, 0) (goodPaths β)ᶜ = 0}
  have hS : MeasurableSet S := by
    have : Measurable fun f : C(Plane, ℝ) => Q (f, 0) (goodPaths β)ᶜ :=
      (Q.measurable_coe hg).comp (by fun_prop)
    exact this (measurableSet_singleton 0)
  have h0 : ∀ᵐ ω ∂Pr, ψ ω ∈ S := by
    filter_upwards [h, hs] with ω h1 h2
    exact h1 _ (hQ.isDiffusion _ h2)
  have hrec : Measurable fun p : Plane × Ω => recentre p.1 (ψ p.2) :=
    by
    have h2 : Measurable fun p : Plane × Ω => (p.1, ψ p.2) :=
      measurable_fst.prodMk (hψ.comp measurable_snd)
    exact continuous_recentre.measurable.comp h2
  have h1 : ∀ x : Plane, ∀ᵐ ω ∂Pr, recentre x (ψ ω) ∈ S := by
    intro x
    have h2 : ∀ᵐ f ∂(Pr.map ψ), f ∈ S := (ae_map_iff hψ.aemeasurable hS).2 h0
    rw [← hinv x] at h2
    exact ae_of_ae_map (hrec.comp measurable_prodMk_left).aemeasurable h2
  have h2 : ∀ᵐ ω ∂Pr, ∀ᵐ x : Plane, recentre x (ψ ω) ∈ S :=
    (Measure.ae_ae_comm (p := fun (x : Plane) ω => recentre x (ψ ω) ∈ S) (hrec hS)).1
      (ae_of_all _ h1)
  filter_upwards [h2, hs] with ω h3 hsub L hL x
  have hLm := hL.isMarkovKernel
  let B : Set Path := {X | X - ContinuousMap.const _ (X 0) ∈ (goodPaths β)ᶜ}
  have hB : MeasurableSet B := by
    have : Continuous fun X : Path => X - ContinuousMap.const ℝ≥0 (X 0) := by fun_prop
    exact this.measurable hg
  -- almost every starting point
  have h4 : ∀ᵐ y : Plane, L y B = 0 := by
    filter_upwards [h3] with y hy
    have e1 : translateLaw L y = streamLaw Q (recentre y (ψ ω)) :=
      hU ν (recentre y (ψ ω)) _ _ hν (recentre y (ψ ω)).continuous
        ((hT ν 0 (ψ ω) L hν hsub.continuous hL).2 y) (hQ.isDiffusion _ (hsub.recentre y))
    have e2 : translateLaw L y 0 (goodPaths β)ᶜ = 0 := by
      rw [e1]
      exact hy
    rw [translateLaw, Kernel.map_apply _ (measurable_translatePath y), Kernel.comap_apply, add_zero,
      Measure.map_apply (measurable_translatePath y) hg] at e2
    refine measure_mono_null_ae ?_ e2
    filter_upwards [hL.start y] with X hX hXB
    have hXB : X - ContinuousMap.const _ (X 0) ∈ (goodPaths β)ᶜ := hXB
    rw [hX] at hXB
    exact hXB
  -- the law at time one has a density
  obtain ⟨p, hp, -⟩ := hD ν (ψ ω) L hν hsub hL
  have h5 : ∀ᵐ X ∂L x, L (X 1) B = 0 := by
    refine ae_of_ae_map (f := fun X : Path => X 1) (p := fun y => L y B = 0)
      (measurable_path_eval 1).aemeasurable ?_
    rw [hp.law 1 one_pos x]
    exact (withDensity_absolutelyContinuous _ _).ae_le h4
  have h6 : L x (shift 1 ⁻¹' B) = 0 := by
    have h7 := hL.markov x 1 univ B MeasurableSet.univ hB
    rw [univ_inter, Measure.restrict_univ, lintegral_congr_ae h5, lintegral_zero] at h7
    exact h7
  have h7 : ∀ᵐ X ∂L x, X ∉ shift 1 ⁻¹' B := measure_eq_zero_iff_ae_notMem.1 h6
  filter_upwards [h7] with X hX
  have hX : shift 1 X - ContinuousMap.const _ (shift 1 X 0) ∈ goodPaths β := not_not.1 hX
  refine tendsto_of_shift_one hβ x ((goodPaths_tendsto hX).congr fun s => ?_)
  simp [shift]

end PlanarASD
