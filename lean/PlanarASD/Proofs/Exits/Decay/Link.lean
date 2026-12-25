module

public import PlanarASD.Proofs.Exits.Decay.Curve
public import PlanarASD.Defs.Units
public import PlanarASD.Defs.Exit
import PlanarASD.Proofs.Process.Square.Setting
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Density.StreamTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The density of the killed particle as a curve in `L²(Λ)`

Tool for Proposition 13.7. The function `u(t/2 + τ)` is the orbit of the semigroup of
the stream `-ψ`, and its averages in time at fixed `y` are the averages of the orbit. -/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD.Decay

open SquareSemi

variable {ν M r t : ℝ} {f : Plane → ℝ} {P : Kernel Plane Path} {x : Plane} {u : ℝ → Plane → ℝ}

theorem memLp_density (hu : IsKilledDensity ν f P (bigSquare r) x u) (ht : 0 < t) :
    MemLp (u t) 2 (volume.restrict (bigSquare r)) := by
  obtain ⟨p, hp⟩ := hu.evolution (t / 2) (half_pos ht)
  have := hp.memLp (t / 2) (half_pos ht).le
  rwa [add_halves] at this

/-- `u(t + τ)` is the orbit that starts from `u(t)`. -/
theorem density_ae_eq_orbit (h : Setting (bigSquare r) ν (fun y => -f y) M)
    (hu : IsKilledDensity ν f P (bigSquare r) x u) (ht : 0 < t) {τ : ℝ} (hτ : 0 ≤ τ) :
    u (t + τ) =ᵐ[volume.restrict (bigSquare r)] orbit h ((memLp_density hu ht).toLp (u t)) τ := by
  obtain ⟨p, hp⟩ := hu.evolution t ht
  exact evolution_eq_orbit h (memLp_density hu ht) hp hτ

/-- The mass of the density is at most one, proof of Proposition 13.7. -/
theorem lintegral_density_le [IsMarkovKernel P] (hu : IsKilledDensity ν f P (bigSquare r) x u)
    (ht : 0 < t) : ∫⁻ y, ENNReal.ofReal (u t y) ≤ 1 := by
  have h := congrArg (fun m : Measure Plane => m univ) (hu.law t.toNNReal (Real.toNNReal_pos.2 ht))
  simp only [Real.coe_toNNReal t ht.le] at h
  rw [Measure.map_apply (measurable_eval_path _) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact (Measure.restrict_apply_le _ _).trans prob_le_one

theorem continuousOn_density_time (hu : IsKilledDensity ν f P (bigSquare r) x u) {y : Plane}
    (hy : y ∈ bigSquare r) : ContinuousOn (fun s => u s y) (Ioi 0) :=
  hu.continuousOn.comp (f := fun s : ℝ => (s, y)) (by fun_prop) fun _ hs => ⟨hs, hy⟩

theorem integrableOn_density_time (hu : IsKilledDensity ν f P (bigSquare r) x u) {y : Plane}
    (hy : y ∈ bigSquare r) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun s => u s y) (Ioc a b) :=
  (((continuousOn_density_time hu hy).mono fun _ hs => ha.trans_le hs.1).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

/-- `u(t + ·)` is integrable on `(a, b] × Λ`. -/
theorem integrable_prod_density [IsMarkovKernel P] (hu : IsKilledDensity ν f P (bigSquare r) x u)
    (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (Function.uncurry fun τ y => u (t + τ) y)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (bigSquare r))) := by
  have hU : MeasurableSet (bigSquare r) := InverseAsm.measurableSet_openSquare _ _
  have hm : AEStronglyMeasurable (Function.uncurry fun τ y => u (t + τ) y)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (bigSquare r))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod hU)
    refine hu.continuousOn.comp (f := fun q : ℝ × Plane => (t + q.1, q.2)) (by fun_prop) ?_
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    have h0 : 0 < t + τ := by linarith [(show a < τ ∧ τ ≤ b from hτ).1]
    exact ⟨h0, hy⟩
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm]
  have h1 : ∀ τ ∈ Ioc a b, ∫⁻ y in bigSquare r, ‖u (t + τ) y‖ₑ ≤ 1 := fun τ hτ => by
    have hs : 0 < t + τ := by linarith [hτ.1]
    have e : ∀ y, ‖u (t + τ) y‖ₑ = ENNReal.ofReal (u (t + τ) y) := fun y =>
      Real.enorm_of_nonneg (hu.nonneg _ hs y)
    simp only [e]
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_density_le hu hs)
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans_lt ?_
  simp

/-- The averages of `u` at fixed `y` are the averages of the orbit in `L²(Λ)`. -/
theorem mean_ae_eq_avg [IsMarkovKernel P] (h : Setting (bigSquare r) ν (fun y => -f y) M)
    (hu : IsKilledDensity ν f P (bigSquare r) x u) (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    (fun y => (b - a)⁻¹ * ∫ τ in Ioc (t + a) (t + b), u τ y) =ᵐ[volume.restrict (bigSquare r)]
      (avg h ((memLp_density hu ht).toLp (u t)) a b).1 := by
  set F := (memLp_density hu ht).toLp (u t) with hF
  have hU : IsFiniteMeasure (volume.restrict (bigSquare r)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (InverseAsm.isBounded_openSquare _ _).measure_lt_top⟩
  have hshift : ∀ y, ∫ τ in Ioc (t + a) (t + b), u τ y = ∫ τ in Ioc a b, u (t + τ) y := fun y => by
    rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_left (fun s => u s y)]
  simp only [hshift]
  have hint := integrable_prod_density hu ht ha b
  have i1 : Integrable (fun y => (b - a)⁻¹ * ∫ τ in Ioc a b, u (t + τ) y)
      (volume.restrict (bigSquare r)) := hint.integral_prod_right.const_mul _
  refine i1.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two)
    fun A hA _ => ?_
  have hAt : volume.restrict (bigSquare r) A ≠ ⊤ := measure_ne_top _ _
  have e1 : ∀ v : HU (bigSquare r), ∫ y in A, v y ∂(volume.restrict (bigSquare r)) =
      ⟪indicatorConstLp 2 hA hAt (1 : ℝ), v⟫ := fun v =>
    (L2.inner_indicatorConstLp_one hA hAt v).symm
  rw [e1, avg_fst, real_inner_smul_right, ← integral_inner (integrableOn_orbit h F a b),
    integral_const_mul]
  congr 1
  have hint' : Integrable (Function.uncurry fun τ y => u (t + τ) y)
      ((volume.restrict (Ioc a b)).prod ((volume.restrict (bigSquare r)).restrict A)) :=
    hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap hint']
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  rw [← e1]
  exact integral_congr_ae (ae_restrict_of_ae (density_ae_eq_orbit h hu ht (ha.trans hτ.1.le)))

end PlanarASD.Decay
