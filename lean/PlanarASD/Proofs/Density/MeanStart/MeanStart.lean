module

public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Closing.Close5
public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Proofs.Main.StartingPoints
public import PlanarASD.Proofs.Process.Covariance
public import PlanarASD.Proofs.Process.ExitTimes
public import PlanarASD.Proofs.Process.ExitTransform
public import PlanarASD.Proofs.Process.Unique
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! `ExitMeanStart.Stmt`: (12.21), proof of Proposition 12.6, the exit from a
large disk, averaged over the starting points in `(-m/4, m/4)²`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.MeanStart

/-- The integrand of (12.6), with `e^{-λ ∞} = 0`. -/
private noncomputable def weight (U : Set Plane) (lam : ℝ) (X : Path) : ℝ :=
  open scoped Classical in
  if exitTime U X = ⊤ then 0 else Real.exp (-lam * (exitTime U X).toReal)

private theorem measurable_weight {U : Set Plane} (hU : IsOpen U) (lam : ℝ) :
    Measurable (weight U lam) := by
  classical
  have h := measurable_exitTime (U := U) hU
  unfold weight
  exact Measurable.ite (h (measurableSet_singleton ⊤)) measurable_const
    (h.ennreal_toReal.const_mul _).exp

private theorem weight_mem {U : Set Plane} {lam : ℝ} (hlam : 0 ≤ lam) (X : Path) :
    weight U lam X ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold weight
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg hlam ENNReal.toReal_nonneg)

/-- `w(x) = 𝐄^x[e^{-λτ}]` as an integral with values in `[0, ∞]`. -/
private theorem lintegral_weight {P : Kernel Plane Path} [IsMarkovKernel P] {U : Set Plane}
    (hU : IsOpen U) {lam : ℝ} (hlam : 0 ≤ lam) (x : Plane) :
    ∫⁻ X, ENNReal.ofReal (weight U lam X) ∂(P x) = ENNReal.ofReal (exitLaplace P U lam x) := by
  have hi : Integrable (weight U lam) (P x) :=
    Integrable.of_bound (measurable_weight hU lam).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_mem hlam X).1]
        exact (weight_mem hlam X).2)
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun X => (weight_mem hlam X).1)).symm

/-- A particle which starts in `(-m/4, m/4)²` has left `(-m, m)²` when its distance from the start
is `R ≥ 2 m`. -/
private theorem reaches_subset_exit {m : ℕ} {R : ℝ} (hR : 2 * (m : ℝ) ≤ R) {x : Plane}
    (hx : x ∈ openSquare 0 ((m : ℝ) / 2)) (T : ℝ≥0) :
    reaches x R T ⊆ {X | exitTime (openSquare 0 (2 * (m : ℝ))) X ≤ T} := by
  rintro X ⟨s, hs, h⟩
  refine (exitTime_le_of_notMem (t := s) fun hX => ?_).trans (ENNReal.coe_le_coe.2 hs)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hi : ∀ i, |(X s - x) i| < 5 / 4 * m := by
    intro i
    have h1 := hX i
    have h2 := hx i
    rw [PiLp.zero_apply, sub_zero] at h1 h2
    rw [PiLp.sub_apply]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hm0 : (0 : ℝ) < m := by
    have := (abs_nonneg _).trans_lt (hi 0)
    linarith
  have hlt : ‖X s - x‖ < 2 * m := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.sqrt_lt' (by positivity)]
    have h0 := pow_lt_pow_left₀ (hi 0) (abs_nonneg _) two_ne_zero
    have h1 := pow_lt_pow_left₀ (hi 1) (abs_nonneg _) two_ne_zero
    nlinarith
  linarith

/-- The mean of a function with values in `[0, 1]` is at most the root of the mean of its
square. -/
private theorem integral_le_sqrt {α : Type*} [MeasurableSpace α] {κ : Measure α}
    [IsProbabilityMeasure κ] {f : α → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ∫ x, f x ∂κ ≤ √(∫ x, f x ^ 2 ∂κ) := by
  have hn : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
    exact (h x).2
  have hi : Integrable f κ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hn)
  have hi2 : Integrable (fun x => f x ^ 2) κ := by
    refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hn x)
  set c := ∫ x, f x ∂κ with hc
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂κ := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (f x - c) ^ 2 ∂κ = ∫ x, f x ^ 2 ∂κ - c ^ 2 := by
    have e1 : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
      funext x
      ring
    have i1 : Integrable (fun x => f x ^ 2 - 2 * c * f x) κ := hi2.sub (hi.const_mul _)
    rw [e1, integral_add i1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hc]
    ring
  exact Real.le_sqrt_of_sq_le (by linarith)

end PlanarASD.MeanStart

namespace PlanarASD

open PlanarASD.MeanStart

/-- (12.21), proof of Proposition 12.6: the probability of a far exit, averaged over the stream, is
bounded by the exit transform averaged over the starting points. -/
theorem ExitMeanStart.proof : ExitMeanStart.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ Pr _ ψ hstream ν R T m hν hT hm hR Q hQ
  have hψ : Measurable ψ := hstream.measurable
  have hs := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hstream
  obtain ⟨K, hK, hKQ⟩ :=
    exists_streamKernel StreamKernelExists.proof DiffusionUnique.proof hν hs hQ
  have := hK.isMarkovKernel
  set E := reaches 0 R T with hE
  have hEm : MeasurableSet E := measurableSet_reaches 0 R T
  set G : C(Plane, ℝ) → ℝ≥0∞ := fun f => K (f, 0) E with hG
  have hGm : Measurable G :=
    (Kernel.measurable_coe K hEm).comp (measurable_id.prodMk measurable_const)
  have hGQ : (fun ω => Q ω 0 E) =ᵐ[Pr] fun ω => G (ψ ω) := by
    filter_upwards [hKQ] with ω h
    rw [h 0]
  refine ⟨(hGm.comp hψ).aemeasurable.congr hGQ.symm, ?_⟩
  rw [lintegral_congr_ae hGQ]
  -- the law of the stream seen from `x`
  have hrec : ∀ x : Plane, Measurable fun f : C(Plane, ℝ) => recentre x f := fun x =>
    (continuous_recentre.comp (continuous_const.prodMk continuous_id)).measurable
  have hinv : ∀ x : Plane, ∫⁻ ω, G (ψ ω) ∂Pr = ∫⁻ ω, G (recentre x (ψ ω)) ∂Pr := by
    intro x
    have h := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω Pr ψ hstream).1 x 0
    have e : (fun ω => rebase γ x ((3 : ℝ) ^ (0 : ℤ)) (ψ ω)) = fun ω => recentre x (ψ ω) := by
      funext ω
      ext y
      change ((3 : ℝ) ^ (0 : ℤ)) ^ (-γ) * (ψ ω (x + (3 : ℝ) ^ (0 : ℤ) • y) - ψ ω x) =
        ψ ω (x + y) - ψ ω x
      rw [zpow_zero, Real.one_rpow, one_mul, one_smul]
    rw [e] at h
    have h2 : Measurable fun ω => recentre x (ψ ω) := (hrec x).comp hψ
    rw [← lintegral_map hGm hψ, ← h, lintegral_map hGm h2]
  set U := openSquare 0 (2 * (m : ℝ)) with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare _ _
  set lam := (T : ℝ)⁻¹ with hlam
  have hlam0 : 0 ≤ lam := inv_nonneg.2 T.coe_nonneg
  set W : Ω × Plane → ℝ≥0∞ := fun a => ∫⁻ X, ENNReal.ofReal (weight U lam X) ∂(K (ψ a.1, a.2))
    with hW
  have hWm : Measurable W := by
    have hc : Measurable fun a : Ω × Plane => (ψ a.1, a.2) :=
      (hψ.comp measurable_fst).prodMk measurable_snd
    exact (Measurable.lintegral_kernel (κ := K)
      (measurable_weight hUo lam).ennreal_ofReal).comp hc
  set Λ := openSquare 0 ((m : ℝ) / 2) with hΛ
  have hΛm : MeasurableSet Λ := (Spaces.isOpen_openSquare _ _).measurableSet
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hΛ0 : volume Λ ≠ 0 := Spaces.volume_openSquare_ne_zero 0 (half_pos hm0)
  have hΛt : volume Λ ≠ ⊤ := Spaces.volume_openSquare_ne_top _ _
  -- the pointwise bound, proof of Proposition 12.6
  have hpt : ∀ᵐ ω ∂Pr, ∀ x ∈ Λ, G (recentre x (ψ ω)) ≤
      ENNReal.ofReal (Real.exp 1) * W (ω, x) := by
    filter_upwards [hs] with ω hf x hx
    set f := ψ ω with hfdef
    have hd := hK.isDiffusion f hf
    have h1 := DiffusionTranslate.proof ν (f x) x f _ hν f.continuous hd
    have h2 := hK.isDiffusion (recentre x f) (hf.recentre x)
    have e := DiffusionUnique.proof ν (recentre x f) _ _ hν (recentre x f).continuous h2 h1
    have e0 : G (recentre x f) = K (f, x) (reaches x R T) := by
      change streamLaw K (recentre x f) 0 E = _
      rw [e, translateLaw, Kernel.map_apply _ (measurable_translatePath x), Kernel.comap_apply,
        add_zero, Measure.map_apply (measurable_translatePath x) hEm]
      have : translatePath x ⁻¹' E = reaches x R T := by
        ext X
        simp only [hE, reaches, mem_preimage, mem_ofPred_eq, sub_zero]
        rfl
      rw [this]
      rfl
    have := hd.isMarkovKernel
    have h3 := ExitChebyshev.proof (streamLaw K f) this U hUo T hT x
    have h4 := lintegral_weight (P := streamLaw K f) hUo hlam0 x
    rw [e0]
    refine (measure_mono (reaches_subset_exit hR hx T)).trans (h3.trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos 1).le, ← h4]
    rfl
  -- the average over the starting points
  set κ : Measure Plane := (volume Λ)⁻¹ • volume.restrict Λ with hκ
  have hκp : IsProbabilityMeasure κ := ⟨by
    rw [hκ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hΛ0 hΛt]⟩
  have hκae : ∀ᵐ x ∂κ, x ∈ Λ := by
    rw [hκ]
    exact Measure.ae_smul_measure (ae_restrict_mem hΛm) _
  have hbound : ∀ᵐ x ∂κ, ∫⁻ ω, G (ψ ω) ∂Pr ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ ω, W (ω, x) ∂Pr := by
    filter_upwards [hκae] with x hx
    have hm' : Measurable fun ω => W (ω, x) := hWm.comp (measurable_id.prodMk measurable_const)
    rw [hinv x, ← lintegral_const_mul _ hm']
    refine lintegral_mono_ae ?_
    filter_upwards [hpt] with ω h using h x hx
  have hswap : ∫⁻ x, ∫⁻ ω, W (ω, x) ∂Pr ∂κ = ∫⁻ ω, ∫⁻ x, W (ω, x) ∂κ ∂Pr :=
    (lintegral_lintegral_swap (f := fun ω x => W (ω, x)) hWm.aemeasurable).symm
  have hmain : ∫⁻ ω, G (ψ ω) ∂Pr ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ ω, ∫⁻ x, W (ω, x) ∂κ ∂Pr := by
    have h := lintegral_mono_ae hbound
    rw [lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hWm.lintegral_prod_left', hswap] at h
    exact h
  refine hmain.trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
  filter_upwards [hKQ] with ω h
  have hQm : IsMarkovKernel (streamLaw K (ψ ω)) := by
    unfold streamLaw
    infer_instance
  have hQK : ∀ x, exitLaplace (Q ω) U lam x = exitLaplace (streamLaw K (ψ ω)) U lam x := by
    intro x
    unfold exitLaplace
    rw [h x]
    rfl
  set w : Plane → ℝ := fun x => exitLaplace (Q ω) U lam x with hw
  have hWw : ∀ x, W (ω, x) = ENNReal.ofReal (w x) := by
    intro x
    change _ = ENNReal.ofReal (exitLaplace (Q ω) U lam x)
    rw [hQK x, ← lintegral_weight hUo hlam0 x]
    rfl
  have hw01 : ∀ x, w x ∈ Icc (0 : ℝ) 1 := by
    intro x
    have h0 : 0 ≤ w x := by
      rw [hw]
      change 0 ≤ exitLaplace (Q ω) U lam x
      rw [hQK x]
      exact integral_nonneg fun X => (weight_mem hlam0 X).1
    refine ⟨h0, ?_⟩
    have h1 : W (ω, x) ≤ 1 := by
      refine (lintegral_mono fun X => ENNReal.ofReal_le_one.2 (weight_mem hlam0 X).2).trans ?_
      rw [lintegral_one, measure_univ]
    rw [hWw] at h1
    exact ENNReal.ofReal_le_one.1 h1
  have hwm : Measurable w := by
    have e : w = fun x => (W (ω, x)).toReal := by
      funext x
      rw [hWw, ENNReal.toReal_ofReal (hw01 x).1]
    rw [e]
    exact (hWm.comp (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hwi : Integrable w κ :=
    Integrable.of_bound hwm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw01 x).1]
      exact (hw01 x).2)
  have e1 : ∫⁻ x, W (ω, x) ∂κ = ENNReal.ofReal (∫ x, w x ∂κ) := by
    simp only [hWw]
    exact (ofReal_integral_eq_lintegral_ofReal hwi
      (Filter.Eventually.of_forall fun x => (hw01 x).1)).symm
  have e2 : ⨍ x in Λ, w x ^ 2 = ∫ x, w x ^ 2 ∂κ := by
    rw [average_eq', Measure.restrict_apply_univ]
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ √(⨍ x in Λ, w x ^ 2)
  rw [e2]
  exact integral_le_sqrt hwm hw01

end PlanarASD
