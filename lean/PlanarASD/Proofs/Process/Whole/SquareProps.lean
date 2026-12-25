module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
import PlanarASD.Proofs.Process.Whole.Evolution
import PlanarASD.Proofs.PDE.Resolvent.Equation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Properties of the kernels in a square

The semigroup property, monotonicity in the square (§12.1), the bound of Nash and the duality for
the kernels of `IsSquareKernel`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- A bound in `L²` for bounded functions extends to all nonnegative functions. -/
theorem lintegral_le_of_bounded {μ : Measure Plane} [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    {z : Plane} {l : ℝ}
    (h : ∀ f, BM f → |∫ y, f y ∂μ| ≤ c * √(∫ x in openSquare z l, f x ^ 2))
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂μ ≤ ENNReal.ofReal c * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
  have key : ∀ n : ℕ, ∫⁻ y, min (f y) n ∂μ ≤ ENNReal.ofReal c * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
    intro n
    set g : Plane → ℝ := fun y => (min (f y) n).toReal with hg
    have hne : ∀ y, min (f y) (n : ℝ≥0∞) ≠ ⊤ := fun y =>
      ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
    have hgb : BM g := ⟨(hf.min measurable_const).ennreal_toReal, n, fun y => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans (by simp)⟩
    have e1 : ∫⁻ y, min (f y) n ∂μ = ENNReal.ofReal (∫ y, g y ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hgb.integrable μ)
        (ae_of_all _ fun y => ENNReal.toReal_nonneg)]
      exact lintegral_congr fun y => (ENNReal.ofReal_toReal (hne y)).symm
    have e2 : ENNReal.ofReal (√(∫ x in openSquare z l, g x ^ 2)) ≤
        (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [ofReal_integral_eq_lintegral_ofReal (hgb.memLp z l).integrable_sq
        (ae_of_all _ fun y => sq_nonneg _)]
      refine (lintegral_mono fun y => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hne y)]
      gcongr
      exact min_le_left _ _
    rw [e1]
    refine (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h g hgb))).trans ?_
    rw [ENNReal.ofReal_mul hc]
    gcongr
  have hsup : ∀ y, f y = ⨆ n : ℕ, min (f y) n := fun y => by
    refine le_antisymm ?_ (iSup_le fun n => min_le_left _ _)
    rcases eq_or_ne (f y) ⊤ with h | h
    · rw [h]
      simp [ENNReal.iSup_natCast]
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
      exact le_iSup_of_le n (by rw [min_eq_left hn.le])
  calc ∫⁻ y, f y ∂μ = ∫⁻ y, ⨆ n : ℕ, min (f y) n ∂μ := lintegral_congr hsup
    _ = ⨆ n : ℕ, ∫⁻ y, min (f y) n ∂μ := by
        refine lintegral_iSup (fun n => hf.min measurable_const) fun a b hab y => ?_
        exact min_le_min le_rfl (Nat.cast_le.2 hab)
    _ ≤ _ := iSup_le key

namespace IsSquareKernel

variable {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane} {K : ℝ → Kernel Plane Plane}

/-- The value on a set as an integral. -/
theorem integral_indicator_one (μ : Measure Plane) {A : Set Plane} (hA : MeasurableSet A) :
    ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂μ = (μ A).toReal := by
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]

theorem bm_act (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} (hf : BM f) (t : ℝ) :
    BM fun x => ∫ y, f y ∂(K t x) := by
  obtain ⟨C, hC⟩ := hf.2
  have := h.isFiniteKernel t
  refine ⟨(hf.1.stronglyMeasurable.integral_kernel (κ := K t)).measurable, |C|, fun x => ?_⟩
  have := h.isFiniteMeasure t x
  have h1 := norm_integral_le_of_norm_le_const (μ := K t x) (f := f) (C := |C|)
    (ae_of_all _ fun y => (hC y).trans (le_abs_self C))
  refine h1.trans ?_
  have h2 : (K t x).real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using h.le_one t x)
  nlinarith [abs_nonneg C]

/-- The solution in `L²` with the initial value `f`, at every point. -/
theorem eq_of_evolution (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} (hf : BM f)
    {u : ℝ → Plane → ℝ} (hu : IsDirichletEvolution ν ψ (openSquare z l) f u)
    (cu : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l)) {t : ℝ} (ht : 0 < t)
    {x : Plane} (hx : x ∈ openSquare z l) : ∫ y, f y ∂(K t x) = u t x :=
  version_unique H hν hψ (hf.memLp z l) (h.evolution f hf) hu (h.continuousOn f hf) cu ht hx

/-- The semigroup property. -/
theorem add (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (h : IsSquareKernel ν ψ (openSquare z l) K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    K (s + t) = K t ∘ₖ K s := by
  have hUv := Resolvent.volume_openSquare_ne_top z l
  have := h.isFiniteKernel t
  ext x A hA
  have := h.isFiniteMeasure s x
  have := h.isFiniteMeasure (t + s) x
  rw [Kernel.comp_apply' _ _ _ hA]
  by_cases hx : x ∈ openSquare z l
  swap
  · rw [h.off _ hs x hx, h.off _ (add_pos hs ht) x hx]
    simp
  set f : Plane → ℝ := A.indicator fun _ => 1 with hf
  have hfb : BM f := BM.indicator_one hA
  have hg := h.bm_act hfb t
  have h1 := evolution_shift hUv (Resolvent.memLp_top_of_continuous hψ z l) (h.evolution f hfb)
    ht.le
  have h2 := h.eq_of_evolution H hν hψ hg h1 ?_ hs hx
  · have hm : ∀ r y, ∫ w, f w ∂(K r y) = (K r y A).toReal := fun r y => integral_indicator_one _ hA
    simp only [hm] at h2
    have hi : Integrable (fun y => (K t y A).toReal) (K s x) := by
      simpa only [hm] using hg.integrable (K s x)
    have h3 := congrArg ENNReal.ofReal h2
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
    rw [add_comm s t, ← h3]
    refine lintegral_congr fun y => ?_
    have := h.isFiniteMeasure t y
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  · refine (h.continuousOn f hfb).comp (f := fun q : ℝ × Plane => (t + q.1, q.2)) (by fun_prop) ?_
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨add_pos ht hr, hy⟩

/-- The kernels increase with the square, §12.1. -/
theorem mono (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (h : IsSquareKernel ν ψ (openSquare z l) K) {z' : Plane} {l' : ℝ}
    {K' : ℝ → Kernel Plane Plane} (h' : IsSquareKernel ν ψ (openSquare z' l') K')
    (hsub : openSquare z l ⊆ openSquare z' l') {t : ℝ} (ht : 0 < t) (x : Plane) :
    K t x ≤ K' t x := by
  by_cases hx : x ∈ openSquare z l
  swap
  · rw [h.off t ht x hx]
    exact Measure.zero_le _
  refine Measure.le_iff.2 fun A hA => ?_
  have hfb : BM (A.indicator fun _ => (1 : ℝ)) := BM.indicator_one hA
  have h1 := H.comparison ν l l' ψ _ _ _ z z' hν hψ hsub (hfb.memLp z' l')
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x) (h.evolution _ hfb)
    (h'.evolution _ hfb) t ht.le
  have h2 := le_of_ae_le (Resolvent.isOpen_openSquare z l)
    (continuousOn_slice (u := fun t x => ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(K t x))
      (h.continuousOn _ hfb) ht)
    ((continuousOn_slice (u := fun t x => ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(K' t x))
      (h'.continuousOn _ hfb) ht).mono hsub) h1 x hx
  rw [integral_indicator_one _ hA, integral_indicator_one _ hA] at h2
  have := h.isFiniteMeasure t x
  have := h'.isFiniteMeasure t x
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h2

/-- The bound of Nash, from `L²` to `L^∞`. -/
theorem nash (H : EvolutionNash.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (ν l : ℝ) (ψ : Plane → ℝ)
    (z : Plane) (K : ℝ → Kernel Plane Plane), 0 < ν → Continuous ψ →
    IsSquareKernel ν ψ (openSquare z l) K → ∀ t, 0 < t → ∀ x, ∀ f : Plane → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂(K t x) ≤
        ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hN⟩ := nash_pointwise H
  refine ⟨C, hC, fun ν l ψ z K hν hψ h t ht x f hf => ?_⟩
  by_cases hx : x ∈ openSquare z l
  · have := h.isFiniteMeasure t x
    exact lintegral_le_of_bounded (by positivity) (fun f hf => hN ν l ψ f z _ hν hψ
      (hf.memLp z l) (h.evolution f hf) (h.continuousOn f hf) t ht x hx) hf
  · rw [h.off t ht x hx]
    simp

end IsSquareKernel

end PlanarASD.Whole
