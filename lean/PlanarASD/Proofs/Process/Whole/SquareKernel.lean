module

public import PlanarASD.Statements.Background.Process.SquareSemigroup
public import PlanarASD.Statements.Background.Process.Estimates
public import PlanarASD.Proofs.Process.Whole.Functional
public import Mathlib.Probability.Kernel.Composition.Comp
import PlanarASD.Proofs.Process.Whole.Evolution
import PlanarASD.Proofs.PDE.Resolvent.Equation
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The transition kernels in a square

Tool for §12.1: the continuous version of `𝖳_t^Λ f(x)`
for bounded `f` is the integral of `f` against a kernel `K t x` of mass at most one. The facts on
the evolution in a square that are used are collected in `SquareFacts`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- The statements on the evolution in a square on which the construction in the plane rests. -/
structure SquareFacts : Prop where
  ex : EvolutionExists.Stmt
  unique : EvolutionUnique.Stmt
  maximum : EvolutionMaximum.Stmt
  comparison : EvolutionComparison.Stmt
  duality : EvolutionDuality.Stmt
  resolvent : EvolutionResolvent.Stmt
  version : EvolutionContinuousVersion.Stmt
  nash : EvolutionNash.Stmt

/-- `K t x` is the kernel of `𝖳_t^U`: the integrals of bounded functions are the continuous versions
of the evolution. At `t = 0` it is the identity. -/
structure IsSquareKernel (ν : ℝ) (ψ : Plane → ℝ) (U : Set Plane) (K : ℝ → Kernel Plane Plane) :
    Prop where
  zero : K 0 = Kernel.id
  le_one : ∀ t x, K t x univ ≤ 1
  off : ∀ t, 0 < t → ∀ x ∉ U, K t x = 0
  compl : ∀ t, 0 < t → ∀ x, K t x Uᶜ = 0
  evolution : ∀ f, BM f → IsDirichletEvolution ν ψ U f (fun t x => ∫ y, f y ∂(K t x))
  continuousOn : ∀ f, BM f →
    ContinuousOn (fun q : ℝ × Plane => ∫ y, f y ∂(K q.1 q.2)) (Ioi 0 ×ˢ U)

theorem IsSquareKernel.isFiniteMeasure {ν : ℝ} {ψ : Plane → ℝ} {U : Set Plane}
    {K : ℝ → Kernel Plane Plane} (h : IsSquareKernel ν ψ U K) (t : ℝ) (x : Plane) :
    IsFiniteMeasure (K t x) := ⟨(h.le_one t x).trans_lt ENNReal.one_lt_top⟩

theorem IsSquareKernel.isFiniteKernel {ν : ℝ} {ψ : Plane → ℝ} {U : Set Plane}
    {K : ℝ → Kernel Plane Plane} (h : IsSquareKernel ν ψ U K) (t : ℝ) : IsFiniteKernel (K t) :=
  ⟨1, ENNReal.one_lt_top, h.le_one t⟩

/-- An inequality almost everywhere between continuous functions holds everywhere. -/
theorem le_of_ae_le {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ᵐ x ∂(volume.restrict U), f x ≤ g x) :
    ∀ x ∈ U, f x ≤ g x := by
  intro x hx
  have h1 : (fun x => max (f x) (g x)) =ᵐ[volume.restrict U] g :=
    h.mono fun x hx => max_eq_right hx
  have h2 := Measure.eqOn_open_of_ae_eq h1 hU (hf.sup hg) hg hx
  exact max_eq_right_iff.1 h2

theorem continuousOn_slice {U : Set Plane} {u : ℝ → Plane → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (u t) U :=
  hu.comp (f := fun x => (t, x)) (by fun_prop) fun _ hx => ⟨ht, hx⟩

theorem BM.memLp {f : Plane → ℝ} (hf : BM f) (z : Plane) (l : ℝ) :
    MemLp f 2 (volume.restrict (openSquare z l)) := by
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) :=
    ⟨by simpa using (Resolvent.volume_openSquare_ne_top z l).lt_top⟩
  obtain ⟨C, hC⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)

variable {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane}

/-- The continuous version of the evolution is unique. -/
theorem version_unique (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    {u v : ℝ → Plane → ℝ} (hu : IsDirichletEvolution ν ψ (openSquare z l) f u)
    (hv : IsDirichletEvolution ν ψ (openSquare z l) f v)
    (cu : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l))
    (cv : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ openSquare z l))
    {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ∈ openSquare z l) : u t x = v t x :=
  Measure.eqOn_open_of_ae_eq (H.unique ν l ψ f u v z hν hψ hf hu hv t ht.le)
    (Resolvent.isOpen_openSquare z l) (continuousOn_slice cu ht) (continuousOn_slice cv ht) hx

/-- The bound of Nash at every point, §12.1. -/
theorem nash_pointwise (H : EvolutionNash.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (ν l : ℝ) (ψ f : Plane → ℝ)
    (z : Plane) (u : ℝ → Plane → ℝ), 0 < ν → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l) →
    ∀ t, 0 < t → ∀ x ∈ openSquare z l,
      |u t x| ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) * √(∫ x in openSquare z l, f x ^ 2) := by
  obtain ⟨C, hC, H⟩ := H
  refine ⟨C, hC, fun ν l ψ f z u hν hψ hf hu cu t ht x hx => ?_⟩
  have h := H ν l t ψ f u z hν ht hψ hf hu
  have e : (eLpNorm f 2 (volume.restrict (openSquare z l))).toReal =
      √(∫ x in openSquare z l, f x ^ 2) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_eq_rpow]
    simp
  have hc : 0 ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) := by positivity
  refine le_of_ae_le (Resolvent.isOpen_openSquare z l) (continuousOn_slice cu ht).abs
    continuousOn_const ?_ x hx
  have hm : AEStronglyMeasurable (u t) (volume.restrict (openSquare z l)) := by
    obtain ⟨p, hp⟩ := hu
    exact (hp.memLp t ht.le).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm] at h
  filter_upwards [ae_le_eLpNormEssSup (f := u t) (μ := volume.restrict (openSquare z l))]
    with y hy
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (hy.trans h)
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, e, Real.norm_eq_abs] at h1

/-- The functional `f ↦ 𝖳_t^Λ f(x)` is a measure. -/
private theorem exists_measure (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (u : (Plane → ℝ) → ℝ → Plane → ℝ)
    (hu : ∀ f, BM f → IsDirichletEvolution ν ψ (openSquare z l) f (u f) ∧
      ContinuousOn (Function.uncurry (u f)) (Ioi 0 ×ˢ openSquare z l))
    {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ∈ openSquare z l) :
    ∃ μ : Measure Plane, IsFiniteMeasure μ ∧ μ univ ≤ 1 ∧ μ (openSquare z l)ᶜ = 0 ∧
      (∀ A, MeasurableSet A → μ A = ENNReal.ofReal (u (A.indicator fun _ => 1) t x)) ∧
      ∀ f, BM f → ∫ y, f y ∂μ = u f t x := by
  have hUo := Resolvent.isOpen_openSquare z l
  have hUv := Resolvent.volume_openSquare_ne_top z l
  have hψ' := Resolvent.memLp_top_of_continuous hψ z l
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := ⟨by simpa using hUv.lt_top⟩
  obtain ⟨C, hC, hN⟩ := nash_pointwise H.nash
  have hlin : ∀ f g, BM f → BM g → ∀ c : ℝ,
      u (fun x => f x + c * g x) t x = u f t x + c * u g t x := by
    intro f g hf hg c
    have h1 := hu _ (hf.add_mul hg c)
    refine version_unique (v := fun t x => u f t x + c * u g t x) H hν hψ
      ((hf.add_mul hg c).memLp z l) h1.1 (evolution_add_smul hUv hψ' (hf.memLp z l) (hg.memLp z l)
        (hu f hf).1 (hu g hg).1 c) h1.2 ((hu f hf).2.add ((hu g hg).2.const_smul c)) ht hx
  have hmax : ∀ f, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ u f t x ∧ u f t x ≤ 1 := by
    intro f hf h01
    have hb : BM f := ⟨hf, 1, fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2⟩
    have h1 := H.maximum ν l ψ f (u f) z hν hψ hf h01 (hu f hb).1 t ht.le
    have hc := continuousOn_slice (hu f hb).2 ht
    exact ⟨le_of_ae_le hUo continuousOn_const hc (h1.mono fun _ h => h.1) x hx,
      le_of_ae_le hUo hc continuousOn_const (h1.mono fun _ h => h.2) x hx⟩
  have hz : u (fun _ => 0) t x = 0 := by
    have := hlin _ _ (BM.const 0) (BM.const 0) 1
    simp only [mul_zero, add_zero, one_mul] at this
    linarith
  have hnn : ∀ f, BM f → (∀ x, 0 ≤ f x) → 0 ≤ u f t x := by
    intro f hf h0
    obtain ⟨D, hD⟩ := hf.2
    have hD0 : 0 < |D| + 1 := by positivity
    have hg := hmax (fun x => (|D| + 1)⁻¹ * f x) (hf.1.const_mul _) fun x =>
      ⟨by have := h0 x; positivity, by
        rw [inv_mul_le_iff₀ hD0, mul_one]
        linarith [(le_abs_self (f x)).trans (hD x), le_abs_self D]⟩
    have hgb : BM fun x => (|D| + 1)⁻¹ * f x := by
      simpa using (BM.const (α := Plane) 0).add_mul hf (|D| + 1)⁻¹
    have := hlin _ _ (BM.const 0) hgb (|D| + 1)
    rw [hz, zero_add] at this
    have e : (fun x => 0 + (|D| + 1) * ((|D| + 1)⁻¹ * f x)) = f := by
      funext x
      field_simp
      ring
    rw [e] at this
    rw [this]
    exact mul_nonneg hD0.le hg.1
  obtain ⟨μ, hμ, h1, h2⟩ := exists_measure_of_functional (volume.restrict (openSquare z l))
    (fun f => u f t x) hlin hnn (C * (ν * t) ^ (-(1 / 2) : ℝ))
    fun f hf => hN ν l ψ f z (u f) hν hψ (hf.memLp z l) (hu f hf).1 (hu f hf).2 t ht x hx
  refine ⟨μ, hμ, ?_, ?_, h1, h2⟩
  · rw [h1 _ MeasurableSet.univ, ENNReal.ofReal_le_one]
    refine (hmax _ (measurable_const.indicator MeasurableSet.univ) fun x => ?_).2
    simp
  · have hb := BM.indicator_one hUo.measurableSet.compl
    have hae : (openSquare z l)ᶜ.indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (openSquare z l)]
        0 := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
      simp [hy]
    rw [h1 _ hUo.measurableSet.compl, version_unique H hν hψ (hb.memLp z l) (hu _ hb).1
      (evolution_of_ae_zero hae) (hu _ hb).2 continuousOn_const ht hx, ENNReal.ofReal_zero]

/-- Existence of the kernels in a square. -/
theorem exists_squareKernel (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ) (hl : 0 < l)
    (z : Plane) : ∃ K, IsSquareKernel ν ψ (openSquare z l) K := by
  classical
  have hUo := Resolvent.isOpen_openSquare z l
  have hv : ∀ f, BM f → ∃ u, IsDirichletEvolution ν ψ (openSquare z l) f u ∧
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l) := fun f hf =>
    H.version ν l ψ f z hν hψ hl hf.1 hf.2
  let u : (Plane → ℝ) → ℝ → Plane → ℝ := fun f => if h : BM f then (hv f h).choose else 0
  have hu : ∀ f, BM f → IsDirichletEvolution ν ψ (openSquare z l) f (u f) ∧
      ContinuousOn (Function.uncurry (u f)) (Ioi 0 ×ˢ openSquare z l) := fun f hf => by
    simp only [u, dite_eq_left hf]
    exact (hv f hf).choose_spec
  have hM := fun (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ openSquare z l) =>
    exists_measure H hν hψ u hu ht hx
  let κ : ℝ → Plane → Measure Plane := fun t x =>
    if h : 0 < t ∧ x ∈ openSquare z l then (hM t h.1 x h.2).choose else 0
  have hκ : ∀ t (ht : 0 < t) x (hx : x ∈ openSquare z l), κ t x = (hM t ht x hx).choose :=
    fun t ht x hx => dite_eq_left (⟨ht, hx⟩ : 0 < t ∧ x ∈ openSquare z l)
  have hκ0 : ∀ t x, x ∉ openSquare z l → κ t x = 0 := fun t x hx => dite_eq_right fun h => hx h.2
  have hκm : ∀ t, 0 < t → Measurable (κ t) := by
    intro t ht
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : (fun x => κ t x A) = (openSquare z l).indicator fun x =>
        ENNReal.ofReal (u (A.indicator fun _ => 1) t x) := by
      funext x
      by_cases hx : x ∈ openSquare z l
      · rw [indicator_of_mem hx, hκ t ht x hx, (hM t ht x hx).choose_spec.2.2.2.1 A hA]
      · rw [indicator_of_notMem hx, hκ0 t x hx]
        rfl
    rw [e]
    have hc := continuousOn_slice (hu _ (BM.indicator_one hA)).2 ht
    rw [← piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).measurable_piecewise
      continuousOn_const hUo.measurableSet
  let K : ℝ → Kernel Plane Plane := fun t =>
    if h : 0 < t then ⟨κ t, hκm t h⟩ else Kernel.id
  have hK : ∀ t (_ : 0 < t) x, K t x = κ t x := fun t ht x => by
    simp only [K, dite_eq_left ht]
    rfl
  have hKi : ∀ f, BM f → ∀ t, 0 < t → ∀ x ∈ openSquare z l, ∫ y, f y ∂(K t x) = u f t x := by
    intro f hf t ht x hx
    rw [hK t ht, hκ t ht x hx]
    exact (hM t ht x hx).choose_spec.2.2.2.2 f hf
  have h0 : K 0 = Kernel.id := dite_eq_right (lt_irrefl 0)
  refine ⟨K, h0, fun t x => ?_, fun t ht x hx => by rw [hK t ht, hκ0 t x hx], fun t ht x => ?_,
    fun f hf => ?_, fun f hf => ?_⟩
  · by_cases ht : 0 < t
    · rw [hK t ht]
      by_cases hx : x ∈ openSquare z l
      · rw [hκ t ht x hx]
        exact (hM t ht x hx).choose_spec.2.1
      · simp [hκ0 t x hx]
    · simp only [K, dite_eq_right ht]
      simp [Kernel.id_apply]
  · rw [hK t ht]
    by_cases hx : x ∈ openSquare z l
    · rw [hκ t ht x hx]
      exact (hM t ht x hx).choose_spec.2.2.1
    · simp [hκ0 t x hx]
  · refine evolution_congr (hu f hf).1 (EventuallyEq.refl _ _) fun t ht => ?_
    rcases ht.eq_or_lt with rfl | ht
    · refine (evolution_zero hUo (hf.memLp z l) (hu f hf).1).trans (ae_of_all _ fun x => ?_)
      simp only [h0, Kernel.id_apply]
      exact (integral_dirac f x).symm
    · filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact (hKi f hf t ht x hx).symm
  · exact (hu f hf).2.congr fun q hq => hKi f hf q.1 hq.1 q.2 hq.2

end PlanarASD.Whole
