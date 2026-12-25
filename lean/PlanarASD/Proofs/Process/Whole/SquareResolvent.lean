module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
public import PlanarASD.Statements.Background.Process.Resolvent
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Existence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! # The continuous version of the resolvent in a square

Tool for §12.1: the Laplace transform of the
kernels of a square is continuous in the square and solves the Dirichlet problem. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- `∫₀^∞ e^{-λt} ∫ f dK_t(x) dt`. -/
@[expose] noncomputable def lap (K : ℝ → Kernel Plane Plane) (lam : ℝ) (f : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ y, f y ∂(K t x)

/-- Changes on a null set in the Dirichlet problem. -/
theorem solution_congr {ν lam : ℝ} {ψ f f' u u' : Plane → ℝ} {U : Set Plane}
    (h : IsDirichletSolution ν ψ U lam f u) (hf : f =ᵐ[volume.restrict U] f')
    (hu : u =ᵐ[volume.restrict U] u') : IsDirichletSolution ν ψ U lam f' u' := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, Resolvent.isH10_congr hp hu (EventuallyEq.refl _ _), fun φ hφ => ?_⟩
  have e1 : ∫ x in U, u' x * φ x = ∫ x in U, u x * φ x :=
    integral_congr_ae (hu.mono fun x hx => by simp only [hx])
  have e2 : ∫ x in U, f' x * φ x = ∫ x in U, f x * φ x :=
    integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  rw [e1, e2]
  exact h φ hφ

theorem integrable_exp {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    Integrable (fun t => Real.exp (-lam * t) * C) (volume.restrict (Ioi 0)) :=
  (exp_neg_integrableOn_Ioi 0 hlam).mul_const C

namespace IsSquareKernel

variable {ν l lam : ℝ} {ψ : Plane → ℝ} {z : Plane} {K : ℝ → Kernel Plane Plane}

theorem abs_act_le (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (t : ℝ) (x : Plane) : |∫ y, f y ∂(K t x)| ≤ C := by
  have := h.isFiniteMeasure t x
  have h1 := norm_integral_le_of_norm_le_const (μ := K t x) (f := f) (C := C)
    (ae_of_all _ fun y => hC y)
  refine h1.trans ?_
  have h2 : (K t x).real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using h.le_one t x)
  nlinarith [(abs_nonneg (f x)).trans (hC x)]

/-- Joint measurability for positive times. -/
theorem measurable_act (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} (hf : BM f) :
    Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator
      fun q => ∫ y, f y ∂(K q.1 q.2)) := by
  classical
  have hUo := Resolvent.isOpen_openSquare z l
  have e : (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => ∫ y, f y ∂(K q.1 q.2)) =
      (Ioi (0 : ℝ) ×ˢ openSquare z l).piecewise (fun q => ∫ y, f y ∂(K q.1 q.2)) fun _ => 0 := by
    funext q
    by_cases h1 : 0 < q.1
    · by_cases h2 : q.2 ∈ openSquare z l
      · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from ⟨h1, mem_univ _⟩),
          piecewise_eq_of_mem _ _ _ (show q ∈ Ioi (0 : ℝ) ×ˢ openSquare z l from ⟨h1, h2⟩)]
      · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from ⟨h1, mem_univ _⟩),
          piecewise_eq_of_notMem _ _ _ fun h => h2 h.2, h.off _ h1 _ h2]
        simp
    · rw [indicator_of_notMem fun h => h1 h.1, piecewise_eq_of_notMem _ _ _ fun h => h1 h.1]
  rw [e]
  exact (h.continuousOn f hf).measurable_piecewise continuousOn_const
    (measurableSet_Ioi.prod hUo.measurableSet)

theorem aesm_act (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} (hf : BM f)
    (μ : Measure Plane) [SFinite μ] : AEStronglyMeasurable (fun q : ℝ × Plane =>
      ∫ y, f y ∂(K q.1 q.2)) ((volume.restrict (Ioi 0)).prod μ) := by
  refine (h.measurable_act hf).aestronglyMeasurable.congr ?_
  have h1 : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), q.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h1] with q hq
  exact indicator_of_mem (by exact ⟨hq, mem_univ _⟩) _

theorem aesm_act_time (h : IsSquareKernel ν ψ (openSquare z l) K) {f : Plane → ℝ} (hf : BM f)
    (x : Plane) : AEStronglyMeasurable (fun t : ℝ => ∫ y, f y ∂(K t x))
      (volume.restrict (Ioi 0)) := by
  refine ((h.measurable_act hf).comp (measurable_prodMk_right (y := x))).aestronglyMeasurable.congr
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact indicator_of_mem (by exact ⟨ht, mem_univ _⟩) _

theorem integrable_lap (h : IsSquareKernel ν ψ (openSquare z l) K) (hlam : 0 < lam)
    {f : Plane → ℝ} (hf : BM f) (x : Plane) :
    Integrable (fun t => Real.exp (-lam * t) * ∫ y, f y ∂(K t x)) (volume.restrict (Ioi 0)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine (integrable_exp hlam C).mono' ((by fun_prop : Continuous fun t =>
    Real.exp (-lam * t)).aestronglyMeasurable.mul (h.aesm_act_time hf x))
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h.abs_act_le hC t x) (Real.exp_pos _).le

/-- The Laplace transform is continuous in the square. -/
theorem continuousOn_lap (h : IsSquareKernel ν ψ (openSquare z l) K) (hlam : 0 < lam)
    {f : Plane → ℝ} (hf : BM f) : ContinuousOn (lap K lam f) (openSquare z l) := by
  obtain ⟨C, hC⟩ := hf.2
  have he : Continuous fun t : ℝ => Real.exp (-lam * t) := by fun_prop
  refine continuousOn_of_dominated (bound := fun t => Real.exp (-lam * t) * C)
    (fun x _ => he.aestronglyMeasurable.mul (h.aesm_act_time hf x))
    (fun x _ => ae_of_all _ fun t => ?_) (integrable_exp hlam C) ?_
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (h.abs_act_le hC t x) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact continuousOn_const.mul (continuousOn_slice (u := fun t x => ∫ y, f y ∂(K t x))
      (h.continuousOn f hf) ht)

theorem abs_lap_le (h : IsSquareKernel ν ψ (openSquare z l) K) (hlam : 0 < lam)
    {f : Plane → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : Plane) :
    |lap K lam f x| ≤ C / lam := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C = C / lam := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0]
    simp [div_eq_mul_inv, mul_comm]
  rw [← h1, lap, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_exp hlam C) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h.abs_act_le hC t x) (Real.exp_pos _).le

/-- The Laplace transform solves the Dirichlet problem, §12.1. -/
theorem solution_lap (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ) (hl : 0 < l)
    (h : IsSquareKernel ν ψ (openSquare z l) K) (hlam : 0 < lam) {f : Plane → ℝ} (hf : BM f) :
    IsDirichletSolution ν ψ (openSquare z l) lam f (lap K lam f) := by
  have hUo := Resolvent.isOpen_openSquare z l
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) :=
    ⟨by simpa using (Resolvent.volume_openSquare_ne_top z l).lt_top⟩
  obtain ⟨w, hw⟩ := ResolventExists.proof ν lam l ψ f z hν hψ hlam.le hl (hf.memLp z l)
  refine solution_congr hw (EventuallyEq.refl _ _) ?_
  obtain ⟨C, hC⟩ := hf.2
  have m1 : MemLp w 2 (volume.restrict (openSquare z l)) := by
    obtain ⟨p, hp, -⟩ := hw
    exact hp.memLp
  have m2 : MemLp (lap K lam f) 2 (volume.restrict (openSquare z l)) :=
    MemLp.of_bound ((h.continuousOn_lap hlam hf).aestronglyMeasurable hUo.measurableSet) (C / lam)
      (ae_of_all _ (h.abs_lap_le hlam hC))
  set g : Plane → ℝ := fun x => w x - lap K lam f x with hg
  have mg : MemLp g 2 (volume.restrict (openSquare z l)) := m1.sub m2
  have e1 := (H.resolvent ν lam l ψ f g w _ z hν hlam hψ (hf.memLp z l) mg (h.evolution f hf)
    hw).2
  have hgi : Integrable g (volume.restrict (openSquare z l)) := mg.integrable (by simp)
  have hI : Integrable (Function.uncurry fun (t : ℝ) x =>
      Real.exp (-lam * t) * (g x * ∫ y, f y ∂(K t x)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (openSquare z l))) := by
    refine ((integrable_exp hlam C).mul_prod hgi.norm).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (by fun_prop : Continuous fun q : ℝ × Plane =>
        Real.exp (-lam * q.1)).aestronglyMeasurable.mul
        ((hgi.aestronglyMeasurable.comp_snd).mul (h.aesm_act hf _))
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc,
        mul_comm ‖g q.2‖]
      gcongr
      exact h.abs_act_le hC _ _
  have e2 : ∫ x in openSquare z l, g x * lap K lam f x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        ∫ x in openSquare z l, g x * ∫ y, f y ∂(K t x) := by
    have e3 : ∀ t : ℝ, Real.exp (-lam * t) * ∫ x in openSquare z l, g x * ∫ y, f y ∂(K t x) =
        ∫ x in openSquare z l, Real.exp (-lam * t) * (g x * ∫ y, f y ∂(K t x)) := fun t =>
      (integral_const_mul _ _).symm
    simp only [e3]
    rw [integral_integral_swap hI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [lap]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have e3 : ∫ x in openSquare z l, g x * g x = 0 := by
    have i1 := Resolvent.integrable_mul_of_memLp mg m1
    have i2 := Resolvent.integrable_mul_of_memLp mg m2
    calc ∫ x in openSquare z l, g x * g x =
        ∫ x in openSquare z l, (g x * w x - g x * lap K lam f x) :=
          integral_congr_ae (ae_of_all _ fun x => by simp only [hg]; ring)
      _ = 0 := by rw [integral_sub i1 i2, e1, e2, sub_self]
  rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    (Resolvent.integrable_mul_of_memLp mg mg)] at e3
  filter_upwards [e3] with x hx
  exact sub_eq_zero.1 (mul_self_eq_zero.1 hx)

end IsSquareKernel

end PlanarASD.Whole
