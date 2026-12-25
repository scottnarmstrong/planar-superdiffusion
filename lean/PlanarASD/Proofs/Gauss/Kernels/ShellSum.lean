module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Kernels.NoiseInt

/-! # A field is the sum over the shells of its parts, in `L²(P)`

Proof of `ShellSum.Stmt` ((1.4), §1.1, proof of Lemma 4.2). -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD

open Kernels

/-- The value of a field at `x` is the sum over the shells of its parts. -/
theorem ShellSum.proof : ShellSum.Stmt := by
  intro μ _ Ω _ P _ W hW k ψ hψ x g hg
  have hshell : ∀ n : ℤ, MeasurableSet (shells {n}) := fun n =>
    measurable_fst (MeasurableSet.of_discrete (s := {n}))
  let F : NoisePoint → ℝ≥0∞ := fun p => ENNReal.ofReal (k x p ^ 2)
  have hF : ∫⁻ p, F p ∂noiseMeasure μ ≠ ∞ := by
    have h := (hψ.eval x)
    have h2 : MemLp (k x) 2 (noiseMeasure μ) := (NoiseInt.of_field hψ x).memLp_kernel
    have := h2.integrable_sq.2
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => sq_nonneg _)] at this
    exact this.ne
  -- the remainder is the integral over the other shells
  have h1 : ∀ s : Finset ℤ, NoiseInt W P ((shells (s : Set ℤ))ᶜ.indicator (k x))
      fun ω => ψ ω x - ∑ n ∈ s, W (g n) ω := fun s => by
    have hs := NoiseInt.sum hW (fun _ : s => 1) (f := fun n => partKernel (shells {(n : ℤ)}) k x)
      (Y := fun n => W (g n)) fun n => ⟨g n, hg n, .rfl⟩
    refine ((NoiseInt.of_field hψ x).sub hW hs).congr (.of_forall fun p => ?_)
      (.of_forall fun ω => ?_)
    · simp only [one_mul, partKernel]
      rw [Finset.sum_coe_sort s fun n => (shells {n}).indicator (k x) p]
      by_cases hp : p.1 ∈ s
      · rw [indicator_of_notMem (by simpa [shells] using hp), Finset.sum_eq_single p.1]
        · rw [indicator_of_mem (by simp [shells]), sub_self]
        · intro n _ hn
          exact indicator_of_notMem (by simpa [shells] using hn.symm) _
        · exact fun h => absurd hp h
      · rw [indicator_of_mem (by simpa [shells] using hp), Finset.sum_eq_zero, sub_zero]
        intro n hn
        refine indicator_of_notMem ?_ _
        simp only [shells, mem_singleton_iff, mem_ofPred_eq]
        rintro rfl
        exact hp hn
    · simp only [one_mul]
      rw [Finset.sum_coe_sort s fun n => W (g n) ω]
  have h2 : ∀ s : Finset ℤ, ∫⁻ ω, ENNReal.ofReal ((ψ ω x - ∑ n ∈ s, W (g n) ω) ^ 2) ∂P =
      ∑' n : {n // n ∉ s}, ∫⁻ p in shells {(n : ℤ)}, F p ∂noiseMeasure μ := fun s => by
    rw [(h1 s).lintegral_sq hW, ← lintegral_iUnion (s := fun n : {n // n ∉ s} => shells {(n : ℤ)})
      (fun n => hshell n)]
    · have hU : ⋃ n : {n // n ∉ s}, shells {(n : ℤ)} = (shells (s : Set ℤ))ᶜ := by
        ext p; simp [shells]
      have hm : MeasurableSet (shells (s : Set ℤ))ᶜ :=
        (measurable_fst (MeasurableSet.of_discrete (s := (s : Set ℤ)))).compl
      rw [hU, ← lintegral_indicator hm]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ (shells (s : Set ℤ))ᶜ
      · rw [indicator_of_mem hp, indicator_of_mem hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]; simp
    · intro m n hmn
      refine disjoint_left.2 fun p hp hp' => hmn (Subtype.ext ?_)
      simp only [shells, mem_singleton_iff, mem_ofPred_eq] at hp hp'
      rw [← hp, ← hp']
  have htot : ∑' n : ℤ, ∫⁻ p in shells {n}, F p ∂noiseMeasure μ ≠ ∞ := by
    rw [← lintegral_iUnion hshell]
    · exact ((setLIntegral_le_lintegral _ _).trans_lt (lt_top_iff_ne_top.2 hF)).ne
    · intro m n hmn
      refine disjoint_left.2 fun p hp hp' => hmn ?_
      simp only [shells, mem_singleton_iff, mem_ofPred_eq] at hp hp'
      rw [← hp, ← hp']
  have h3 := ENNReal.tendsto_tsum_compl_atTop_zero htot
  have h4 : ∀ s : Finset ℤ, eLpNorm (fun ω => ψ ω x - ∑ n ∈ s, W (g n) ω) 2 P =
      (∑' n : {n // n ∉ s}, ∫⁻ p in shells {(n : ℤ)}, F p ∂noiseMeasure μ) ^ (1 / 2 : ℝ) :=
    fun s => by
      rw [← h2, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        ((h1 s).memLp hW).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [h4]
  have h5 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
  exact h5.comp h3

end PlanarASD
