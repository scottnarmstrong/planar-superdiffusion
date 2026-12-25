module

public import PlanarASD.Defs.Shells
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Random variables that are integrals against the noise

`NoiseInt W P f Y` says that `Y` is almost surely
`∫ f dW`. These variables form a linear space, and the second moment of `Y` is `∫ f²`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD.Kernels

variable {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

/-- `Y = ∫ f dW` almost surely, for the square integrable function `f`. -/
@[expose] def NoiseInt (W : NoiseSpace μ → Ω → ℝ) (P : Measure Ω) (f : NoisePoint → ℝ)
    (Y : Ω → ℝ) : Prop :=
  ∃ g : NoiseSpace μ, g =ᵐ[noiseMeasure μ] f ∧ Y =ᵐ[P] W g

theorem NoiseInt.of_field {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)}
    (h : IsFieldOf k W P ψ) (x : Plane) : NoiseInt W P (k x) fun ω => ψ ω x := h.eval x

theorem NoiseInt.congr {f f' : NoisePoint → ℝ} {Y Y' : Ω → ℝ} (h : NoiseInt W P f Y)
    (hf : f =ᵐ[noiseMeasure μ] f') (hY : Y =ᵐ[P] Y') : NoiseInt W P f' Y' :=
  let ⟨g, h1, h2⟩ := h
  ⟨g, h1.trans hf, hY.symm.trans h2⟩

theorem NoiseInt.sum (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {f : ι → NoisePoint → ℝ} {Y : ι → Ω → ℝ} (h : ∀ i, NoiseInt W P (f i) (Y i)) :
    NoiseInt W P (fun p => ∑ i, c i * f i p) fun ω => ∑ i, c i * Y i ω := by
  choose g h1 h2 using h
  refine ⟨∑ i, c i • g i, ?_, ?_⟩
  · refine (Lp.coeFn_finsetSum _ _).trans ?_
    have : ∀ᵐ p ∂noiseMeasure μ, ∀ i, (c i • g i : NoiseSpace μ) p = c i * f i p :=
      ae_all_iff.2 fun i => by
        filter_upwards [Lp.coeFn_smul (c i) (g i), h1 i] with p e1 e2
        rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    filter_upwards [this] with p hp
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hp i
  · have h3 := Comparison.linear_ae hW c g
    filter_upwards [h3, ae_all_iff.2 h2] with ω e1 e2
    rw [e1]
    exact Finset.sum_congr rfl fun i _ => by rw [e2 i]

theorem NoiseInt.sub (hW : IsIsonormal W P) {f f' : NoisePoint → ℝ} {Y Y' : Ω → ℝ}
    (h : NoiseInt W P f Y) (h' : NoiseInt W P f' Y') :
    NoiseInt W P (fun p => f p - f' p) fun ω => Y ω - Y' ω := by
  have := NoiseInt.sum hW ![1, -1] (f := ![f, f']) (Y := ![Y, Y'])
    (by intro i; fin_cases i; exacts [h, h'])
  refine this.congr (.of_forall fun p => ?_) (.of_forall fun ω => ?_) <;>
    simp [Fin.sum_univ_two, sub_eq_add_neg]

theorem NoiseInt.memLp (hW : IsIsonormal W P) {f : NoisePoint → ℝ} {Y : Ω → ℝ}
    (h : NoiseInt W P f Y) : MemLp Y 2 P :=
  let ⟨g, _, h2⟩ := h
  (memLp_congr_ae h2).2 (hW.memLp g)

theorem NoiseInt.memLp_kernel {f : NoisePoint → ℝ} {Y : Ω → ℝ}
    (h : NoiseInt W P f Y) : MemLp f 2 (noiseMeasure μ) :=
  let ⟨g, h1, _⟩ := h
  (memLp_congr_ae h1).1 (Lp.memLp g)

theorem NoiseInt.integral_eq_zero (hW : IsIsonormal W P) {f : NoisePoint → ℝ} {Y : Ω → ℝ}
    (h : NoiseInt W P f Y) : ∫ ω, Y ω ∂P = 0 := by
  obtain ⟨g, _, h2⟩ := h
  rw [integral_congr_ae h2, hW.integral_eq_zero]

theorem NoiseInt.integral_mul (hW : IsIsonormal W P) {f f' : NoisePoint → ℝ} {Y Y' : Ω → ℝ}
    (h : NoiseInt W P f Y) (h' : NoiseInt W P f' Y') :
    ∫ ω, Y ω * Y' ω ∂P = ∫ p, f p * f' p ∂noiseMeasure μ := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  refine (integral_congr_ae (h2.mul h2')).trans ?_
  refine (hW.integral_mul g g').trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h1'] with p e e'
  rw [e, e']
  simp [mul_comm]

theorem NoiseInt.integral_sq (hW : IsIsonormal W P) {f : NoisePoint → ℝ} {Y : Ω → ℝ}
    (h : NoiseInt W P f Y) : ∫ ω, Y ω ^ 2 ∂P = ∫ p, f p ^ 2 ∂noiseMeasure μ := by
  simp only [pow_two]
  exact h.integral_mul hW h

theorem NoiseInt.lintegral_sq (hW : IsIsonormal W P) {f : NoisePoint → ℝ} {Y : Ω → ℝ}
    (h : NoiseInt W P f Y) : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P =
      ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂noiseMeasure μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (h.memLp hW).integrable_sq
      (.of_forall fun _ => sq_nonneg _), h.integral_sq hW,
    ofReal_integral_eq_lintegral_ofReal h.memLp_kernel.integrable_sq
      (.of_forall fun _ => sq_nonneg _)]

/-- A family of integrals against the noise is a Gaussian process. -/
theorem NoiseInt.isGaussianProcess (hW : IsIsonormal W P) {T : Type*} {f : T → NoisePoint → ℝ}
    {Y : T → Ω → ℝ} (h : ∀ t, NoiseInt W P (f t) (Y t)) : IsGaussianProcess Y P := by
  choose g _ h2 using h
  exact (hW.isGaussianProcess.comp_right g).congr fun t => (h2 t).symm

/-- If the second moments of the kernels tend to zero, a pointwise limit of the integrals is
almost surely zero. -/
theorem ae_eq_zero_of_tendsto (hW : IsIsonormal W P) {f : ℕ → NoisePoint → ℝ} {Y : ℕ → Ω → ℝ}
    {Z : Ω → ℝ} (h : ∀ n, NoiseInt W P (f n) (Y n)) {B : ℕ → ℝ}
    (hB : ∀ n, ∫⁻ p, ENNReal.ofReal (f n p ^ 2) ∂noiseMeasure μ ≤ ENNReal.ofReal (B n))
    (hB0 : Filter.Tendsto B Filter.atTop (nhds 0))
    (hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => Y n ω) Filter.atTop (nhds (Z ω))) :
    Z =ᵐ[P] 0 := by
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (Y n ω ^ 2)) P := fun n =>
    (((h n).memLp hW).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  have hZm : AEMeasurable Z P := aemeasurable_of_tendsto_metrizable_ae _
    (fun n => ((h n).memLp hW).aestronglyMeasurable.aemeasurable) hlim
  have h0 : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc _ = ∫⁻ ω, Filter.liminf (fun n => ENNReal.ofReal (Y n ω ^ 2)) Filter.atTop ∂P := by
          refine lintegral_congr_ae (hlim.mono fun ω hω => ?_)
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂P) Filter.atTop :=
          lintegral_liminf_le' hm
      _ ≤ Filter.liminf (fun n => ENNReal.ofReal (B n)) Filter.atTop :=
          Filter.liminf_le_liminf (.of_forall fun n => ((h n).lintegral_sq hW).trans_le (hB n))
      _ = 0 := by
          have := (ENNReal.continuous_ofReal.tendsto 0).comp hB0
          rw [ENNReal.ofReal_zero] at this
          exact this.liminf_eq
  have := (lintegral_eq_zero_iff' (hZm.pow_const 2).ennreal_ofReal).1 h0
  filter_upwards [this] with ω hω
  have h2 : Z ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

end PlanarASD.Kernels
