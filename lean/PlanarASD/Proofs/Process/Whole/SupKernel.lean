module

public import Mathlib.Probability.Kernel.Composition.Comp

/-! # The limit of an increasing sequence of kernels

Tool for (12.5), §12.1: the kernels in the squares `(-m-1, m+1)²` increase with `m`; their supremum
is a kernel, and integrals and compositions pass to the limit. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD.Whole

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The supremum of an increasing sequence of measures. -/
theorem exists_iSup_measure (μ : ℕ → Measure α) (h : ∀ A, Monotone fun n => μ n A) :
    ∃ ν : Measure α, ∀ A, MeasurableSet A → ν A = ⨆ n, μ n A := by
  refine ⟨Measure.ofMeasurable (fun A _ => ⨆ n, μ n A) (by simp) fun A hA hd => ?_,
    fun A hA => Measure.ofMeasurable_apply A hA⟩
  simp only [measure_iUnion hd hA]
  refine le_antisymm (iSup_le fun n => ENNReal.tsum_le_tsum fun i =>
    le_iSup (fun n => μ n (A i)) n) ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [ENNReal.finsetSum_iSup_of_monotone fun i => h (A i)]
  exact iSup_mono fun n => ENNReal.sum_le_tsum s

/-- Integrals against the supremum of an increasing sequence of measures. -/
theorem lintegral_iSup_of_monotone {μ : ℕ → Measure α} {ν : Measure α}
    (h : ∀ A, Monotone fun n => μ n A) (hν : ∀ A, MeasurableSet A → ν A = ⨆ n, μ n A)
    {f : α → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂ν = ⨆ n, ∫⁻ x, f x ∂(μ n) := by
  have hle : ∀ f : α → ℝ≥0∞, Monotone fun n => ∫⁻ x, f x ∂(μ n) := fun f n m hnm =>
    lintegral_mono' (Measure.le_iff'.2 fun A => h A hnm) le_rfl
  refine Measurable.ennreal_induction (motive := fun f => ∫⁻ x, f x ∂ν = ⨆ n, ∫⁻ x, f x ∂(μ n))
    (fun c A hA => ?_) (fun f g _ hf hg ihf ihg => ?_) (fun f hf hm ih => ?_) hf
  · simp only [lintegral_indicator_const hA, hν A hA, ENNReal.mul_iSup]
  · simp only [Pi.add_apply, lintegral_add_left hf]
    rw [ihf, ihg, ENNReal.iSup_add_iSup_of_monotone (hle f) (hle g)]
  · simp only [lintegral_iSup hf hm]
    simp only [ih]
    exact iSup_comm

/-- The supremum of an increasing sequence of kernels. -/
theorem exists_iSup_kernel (κ : ℕ → Kernel α β) (h : ∀ x A, Monotone fun n => κ n x A) :
    ∃ T : Kernel α β, ∀ x A, MeasurableSet A → T x A = ⨆ n, κ n x A := by
  choose ν hν using fun x => exists_iSup_measure (fun n => κ n x) (h x)
  refine ⟨⟨ν, Measure.measurable_of_measurable_coe _ fun A hA => ?_⟩, hν⟩
  simp only [hν _ A hA]
  exact Measurable.iSup fun n => (κ n).measurable_coe hA

/-- Compositions pass to the supremum. -/
theorem comp_iSup {κ η ρ : ℕ → Kernel α α} {K E R : Kernel α α}
    (hκ : ∀ x A, Monotone fun n => κ n x A) (hη : ∀ x A, Monotone fun n => η n x A)
    (hK : ∀ x A, MeasurableSet A → K x A = ⨆ n, κ n x A)
    (hE : ∀ x A, MeasurableSet A → E x A = ⨆ n, η n x A)
    (hR : ∀ x A, MeasurableSet A → R x A = ⨆ n, ρ n x A) (hρ : ∀ n, ρ n = η n ∘ₖ κ n) :
    R = E ∘ₖ K := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA, hR x A hA]
  simp only [hρ, Kernel.comp_apply' _ _ _ hA, hE _ A hA]
  rw [lintegral_iSup_of_monotone (hκ x) (hK x) (Measurable.iSup fun n => (η n).measurable_coe hA)]
  refine le_antisymm (iSup_mono fun n => lintegral_mono fun y => le_iSup (fun n => η n y A) n)
    (iSup_le fun m => ?_)
  rw [lintegral_iSup (fun n => (η n).measurable_coe hA) fun a b hab y => hη y A hab]
  refine iSup_le fun n => le_iSup_of_le (max m n) ?_
  exact lintegral_mono' (Measure.le_iff'.2 fun B => hκ x B (le_max_left m n))
    fun y => hη y A (le_max_right m n)

end PlanarASD.Whole
