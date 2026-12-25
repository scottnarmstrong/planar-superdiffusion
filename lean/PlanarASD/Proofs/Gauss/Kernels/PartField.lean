module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Proofs.Gauss.Kernels.Shell
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Kernels.Increment

/-! # The fields of the paper exist

Proof of `PartFieldExists.Stmt` (proof of Lemma 4.2). The increments of the
parts of `ψ`, of `ψ̃` and of the sums of short shells are parts of the increments of `ψ`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Kernels

variable {μ : Measure ℝ} {γ : ℝ} {φ : Plane → ℝ}

/-- The three kernels have the same increments. -/
theorem tildeKernel_sub (x y : Plane) (p : NoisePoint) :
    tildeKernel γ φ x p - tildeKernel γ φ y p = shellKernel γ φ x p - shellKernel γ φ y p := by
  simp [tildeKernel]

theorem streamKernel_sub (x y : Plane) (p : NoisePoint) :
    streamKernel γ φ x p - streamKernel γ φ y p = shellKernel γ φ x p - shellKernel γ φ y p := by
  simp [streamKernel]

theorem measurable_shellKernel (hφ : IsKernel φ) (x : Plane) : Measurable (shellKernel γ φ x) :=
  measurable_bumpKernel γ hφ.contDiff.continuous x

theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  measurable_fst (MeasurableSet.of_discrete (s := J))

theorem measurable_streamKernel (hφ : IsKernel φ) (x : Plane) : Measurable (streamKernel γ φ x) :=
  (measurable_shellKernel hφ x).sub (measurable_shellKernel hφ 0)

theorem measurable_tildeKernel (hφ : IsKernel φ) (x : Plane) : Measurable (tildeKernel γ φ x) := by
  refine (measurable_shellKernel hφ x).sub ?_
  have h := (measurable_shellKernel (γ := γ) hφ 0).indicator (measurableSet_shells (Ioi 0))
  have e : (fun p : NoisePoint => if 0 < p.1 then shellKernel γ φ 0 p else 0) =
      (shells (Ioi 0)).indicator (shellKernel γ φ 0) := by
    funext p
    simp only [indicator, shells, mem_ofPred_eq, mem_Ioi]
  rw [e]
  exact h

/-- The square of a part is at most the square. -/
theorem partKernel_sq_le (S : Set NoisePoint) (k : Plane → NoisePoint → ℝ) (x : Plane)
    (p : NoisePoint) : partKernel S k x p ^ 2 ≤ k x p ^ 2 := by
  by_cases hp : p ∈ S
  · rw [partKernel, indicator_of_mem hp]
  · rw [partKernel, indicator_of_notMem hp, zero_pow two_ne_zero]; positivity

theorem partKernel_sub_sq_le (S : Set NoisePoint) (k : Plane → NoisePoint → ℝ) (x y : Plane)
    (p : NoisePoint) :
    (partKernel S k x p - partKernel S k y p) ^ 2 ≤ (k x p - k y p) ^ 2 := by
  by_cases hp : p ∈ S
  · rw [partKernel, partKernel, indicator_of_mem hp, indicator_of_mem hp]
  · rw [partKernel, partKernel, indicator_of_notMem hp, indicator_of_notMem hp]
    rw [sub_zero, zero_pow two_ne_zero]; positivity

/-- The increments of a part of a field, uniformly in `γ` and in the part. -/
theorem exists_part_increment_bound [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ k : Plane → NoisePoint → ℝ,
      (∀ x y p, k x p - k y p = shellKernel γ φ x p - shellKernel γ φ y p) →
      ∀ (S : Set NoisePoint) (x y : Plane),
      ∫⁻ p, ENNReal.ofReal ((partKernel S k x p - partKernel S k y p) ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (C * ‖x - y‖ ^ (2 * γ)) := by
  obtain ⟨C, hC, h⟩ := exists_increment_bound hφ hμ hb
  refine ⟨C, hC, fun γ hγ k hk S x y => le_trans (lintegral_mono fun p => ?_) (h γ hγ x y)⟩
  refine ENNReal.ofReal_le_ofReal ((partKernel_sub_sq_le S k x y p).trans (le_of_eq ?_))
  rw [hk]

/-- `ψ̃ 0` has a bounded variance, also for a part of the noise. -/
theorem exists_tilde_zero_bound [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ S : Set NoisePoint,
      ∫⁻ p, ENNReal.ofReal (partKernel S (tildeKernel γ φ) 0 p ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := exists_low_bound hφ hμ hb
  refine ⟨C, hC, fun γ hγ S => (lintegral_mono fun p => ?_).trans ((h γ hγ 0 0).trans ?_)⟩
  · refine ENNReal.ofReal_le_ofReal ((partKernel_sq_le S _ 0 p).trans (le_of_eq ?_))
    by_cases hp : 0 < p.1
    · have : p ∉ shells (Iic 0) := by simpa [shells] using hp
      rw [partKernel, indicator_of_notMem this]
      simp [tildeKernel, hp]
    · have : p ∈ shells (Iic 0) := by simpa [shells] using hp
      rw [partKernel, indicator_of_mem this]
      simp [tildeKernel, hp]
  · simp

end Kernels

open Kernels

/-- The fields of the parts of `ψ`, of `ψ̃` and of the sums of short shells exist. -/
theorem PartFieldExists.proof : PartFieldExists.Stmt := by
  intro φ μ _ hφ hμ Ω _ P _ W hW γ hγ S hS
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  have hγb : γ ∈ Icc b (1 - b) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨C, hC, hinc⟩ := exists_part_increment_bound hφ hμ hb0
  have main : ∀ k : Plane → NoisePoint → ℝ, (∀ x, Measurable (k x)) →
      (∀ x y p, k x p - k y p = shellKernel γ φ x p - shellKernel γ φ y p) →
      MemLp (partKernel S k 0) 2 (noiseMeasure μ) →
      ∃ ψ : Ω → C(Plane, ℝ), IsFieldOf (partKernel S k) W P ψ := by
    intro k hm hk h0
    have hm' : ∀ x, Measurable (partKernel S k x) := fun x => (hm x).indicator hS
    have a : ∀ x y, _ := fun x y => memLp_and_integral_le (m := noiseMeasure μ)
      ((hm' x).sub (hm' y)) (by positivity) (hinc γ hγb k hk S x y)
    refine FieldExists.proof μ Ω P W hW _ (fun x => ?_) γ hγ.1
      fun R => ⟨C, fun x _ y _ => (a x y).2⟩
    have := (a x 0).1.add h0
    rwa [sub_add_cancel] at this
  obtain ⟨C₀, hC₀, h0⟩ := exists_tilde_zero_bound hφ hμ hb0
  refine ⟨main _ (measurable_streamKernel hφ) streamKernel_sub ?_,
    main _ (measurable_tildeKernel hφ) tildeKernel_sub ?_, fun n hn => ?_⟩
  · have : partKernel S (streamKernel γ φ) 0 = 0 := by
      funext p; simp [partKernel, streamKernel, indicator]
    rw [this]
    exact MemLp.zero
  · exact (memLp_and_integral_le ((measurable_tildeKernel hφ 0).indicator hS) hC₀
      (h0 γ hγb S)).1
  · refine main _ (measurable_shellKernel hφ) (fun _ _ _ => rfl) ?_
    obtain ⟨C₁, hC₁, h1⟩ := exists_low_bound hφ hμ hb0
    refine (memLp_and_integral_le ((measurable_shellKernel hφ 0).indicator hS) (by positivity)
      ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (h1 γ hγb n 0))).1
    by_cases hp : p ∈ S
    · rw [partKernel, indicator_of_mem hp, indicator_of_mem (hn hp)]
    · rw [indicator_of_notMem hp, zero_pow two_ne_zero]; positivity

end PlanarASD
