module

public import PlanarASD.Statements.Insertion.Typical

/-! # The parts of an element of `ℋ` on the shells (proof of Lemma 10.5)

The sum of the squares of `shellNorm h n` is at most `‖h‖²`, the integral of `k h` is the sum of
its parts on the shells, and the part on one shell is the integral against `1_shell h`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

variable {μ : Measure ℝ}

theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  measurable_fst (MeasurableSet.of_discrete (s := J))

theorem pairwise_disjoint_shells : Pairwise (Function.onFun Disjoint fun n : ℤ => shells {n}) :=
  fun _ _ h => disjoint_left.2 fun _ ha hb => h (ha.symm.trans hb)

theorem iUnion_shells : ⋃ n : ℤ, shells {n} = univ :=
  eq_univ_of_forall fun p => mem_iUnion.2 ⟨p.1, rfl⟩

theorem shellNorm_nonneg (h : NoiseSpace μ) (n : ℤ) : 0 ≤ shellNorm h n := Real.sqrt_nonneg _

private theorem integrable_sq (h : NoiseSpace μ) :
    Integrable (fun p => h p ^ 2) (noiseMeasure μ) := (Lp.memLp h).integrable_sq

theorem shellNorm_sq (h : NoiseSpace μ) (n : ℤ) :
    shellNorm h n ^ 2 = ∫ p in shells {n}, h p ^ 2 ∂noiseMeasure μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem norm_sq_eq_integral (h : NoiseSpace μ) : ‖h‖ ^ 2 = ∫ p, h p ^ 2 ∂noiseMeasure μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [sq]

theorem sum_shellNorm_sq_le (h : NoiseSpace μ) (T : Finset ℤ) :
    ∑ n ∈ T, shellNorm h n ^ 2 ≤ ‖h‖ ^ 2 := by
  simp only [shellNorm_sq]
  rw [← integral_biUnion_finset T (fun n _ => measurableSet_shells _)
    (pairwise_disjoint_shells.set_pairwise _) fun n _ => (integrable_sq h).integrableOn,
    norm_sq_eq_integral]
  exact setIntegral_le_integral (integrable_sq h) (.of_forall fun _ => sq_nonneg _)

theorem shellNorm_le (h : NoiseSpace μ) (n : ℤ) : shellNorm h n ≤ ‖h‖ := by
  have := sum_shellNorm_sq_le h {n}
  rw [Finset.sum_singleton] at this
  exact (sq_le_sq₀ (shellNorm_nonneg h n) (norm_nonneg h)).1 this

/-- The part of `h` on the shell `3 ^ n`, as an element of `ℋ`. -/
@[expose] noncomputable def shellPart (h : NoiseSpace μ) (n : ℤ) : NoiseSpace μ :=
  ((Lp.memLp h).indicator (measurableSet_shells {n})).toLp _

theorem coeFn_shellPart (h : NoiseSpace μ) (n : ℤ) :
    shellPart h n =ᵐ[noiseMeasure μ] (shells {n}).indicator h := MemLp.coeFn_toLp _

theorem norm_shellPart (h : NoiseSpace μ) (n : ℤ) : ‖shellPart h n‖ = shellNorm h n := by
  refine (sq_eq_sq₀ (norm_nonneg _) (shellNorm_nonneg h n)).1 ?_
  rw [norm_sq_eq_integral, shellNorm_sq, ← integral_indicator (measurableSet_shells _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shellPart h n] with p hp
  rw [hp]
  by_cases hm : p ∈ shells {n}
  · rw [indicator_of_mem hm, indicator_of_mem hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, sq, mul_zero]

theorem shellPart_ae_zero (h : NoiseSpace μ) (n : ℤ) :
    ∀ᵐ p ∂noiseMeasure μ, p.1 ≠ n → shellPart h n p = 0 := by
  filter_upwards [coeFn_shellPart h n] with p hp hne
  rw [hp, indicator_of_notMem (show p ∉ shells {n} from hne)]

theorem integral_shellPart (k : NoisePoint → ℝ) (h : NoiseSpace μ) (n : ℤ) :
    ∫ p, k p * shellPart h n p ∂noiseMeasure μ =
      ∫ p in shells {n}, k p * h p ∂noiseMeasure μ := by
  rw [← integral_indicator (measurableSet_shells _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shellPart h n] with p hp
  rw [hp]
  by_cases hm : p ∈ shells {n}
  · rw [indicator_of_mem hm, indicator_of_mem hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]

/-- The integral of `k h` is the sum over the shells. -/
theorem hasSum_shellPart {k : NoisePoint → ℝ} (hk : MemLp k 2 (noiseMeasure μ))
    (h : NoiseSpace μ) :
    HasSum (fun n => ∫ p, k p * shellPart h n p ∂noiseMeasure μ)
      (∫ p, k p * h p ∂noiseMeasure μ) := by
  have hi : Integrable (fun p => k p * h p) (noiseMeasure μ) := hk.integrable_mul (Lp.memLp h)
  have := hasSum_integral_iUnion (fun n : ℤ => measurableSet_shells {n}) pairwise_disjoint_shells
    hi.integrableOn
  rw [iUnion_shells, setIntegral_univ] at this
  simpa only [integral_shellPart] using this

end PlanarASD.Sites
