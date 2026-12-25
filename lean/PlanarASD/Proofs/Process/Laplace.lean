module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Uniqueness of Laplace transforms

A tool for `DiffusionUnique.Stmt` and `GeneratorTimeForm.Stmt` (§12.1, Definition 12.1): a function
on `(0, ∞)` whose Laplace transform vanishes for every `λ ≥ 1` vanishes almost everywhere.
-/

public section

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace PlanarASD.Process

/-- Two finite measures on `[0,1]` with the same moments coincide. -/
private theorem ext_of_moments {μ μ' : Measure (Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ']
    (h : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂μ = ∫ x, (x : ℝ) ^ n ∂μ') : μ = μ' := by
  set e : Icc (0 : ℝ) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩ with he
  have hsa : IsSelfAdjoint e := by
    ext x
    rfl
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := StarAlgebra.adjoin ℝ {e}) ?_ fun g hg => ?_
  · intro x y hxy
    refine ⟨_, ⟨_, ⟨e, StarAlgebra.self_mem_adjoin_singleton ℝ e, rfl⟩, rfl⟩, ?_⟩
    exact fun h => hxy (Subtype.ext h)
  · have hg' : g ∈ Algebra.adjoin ℝ {e} := by
      have h1 : g ∈ (StarAlgebra.adjoin ℝ {e}).toSubalgebra := hg
      rwa [StarAlgebra.adjoin_toSubalgebra, Set.star_singleton, hsa.star_eq, union_self] at h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg'
    obtain ⟨q, rfl⟩ := hg'
    have hsum : ∀ x, (Polynomial.aeval e q) x =
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x : ℝ) ^ i := by
      intro x
      rw [Polynomial.aeval_eq_sum_range, BoundedContinuousFunction.sum_apply]
      rfl
    have hint : ∀ (m : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure m] (i : ℕ),
        Integrable (fun x : Icc (0 : ℝ) 1 => q.coeff i * (x : ℝ) ^ i) m := by
      intro m _ i
      exact ((e ^ i).integrable m).const_mul _
    change ∫ x, (Polynomial.aeval e q) x ∂μ = ∫ x, (Polynomial.aeval e q) x ∂μ'
    simp only [hsum]
    rw [integral_finsetSum _ fun i _ => hint μ i, integral_finsetSum _ fun i _ => hint μ' i]
    simp only [integral_const_mul, h]

/-- A function on `(0, ∞)` whose Laplace transform vanishes for every `λ ≥ 1` vanishes. -/
theorem ae_eq_zero_of_laplace {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t => Real.exp (-t) * g t) (Ioi 0))
    (h : ∀ lam : ℝ, 1 ≤ lam → ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g t = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), g t = 0 := by
  set ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hρ
  set k : ℝ → ℝ := fun t => Real.exp (-t) * g t with hk
  set T : ℝ → Icc (0 : ℝ) 1 := fun t => projIcc 0 1 zero_le_one (Real.exp (-t)) with hT
  have hTm : Measurable T := by
    have h1 : Continuous T := continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)
    exact h1.measurable
  set d₁ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (k t) with hd₁
  set d₂ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (-k t) with hd₂
  have hkm : AEMeasurable k ρ := hg.aemeasurable
  have hd₁m : AEMeasurable d₁ ρ := hkm.ennreal_ofReal
  have hd₂m : AEMeasurable d₂ ρ := hkm.neg.ennreal_ofReal
  have hf₁ : ∫⁻ t, d₁ t ∂ρ ≠ ⊤ := hg.lintegral_lt_top.ne
  have hf₂ : ∫⁻ t, d₂ t ∂ρ ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  have : IsFiniteMeasure (ρ.withDensity d₁) := isFiniteMeasure_withDensity hf₁
  have : IsFiniteMeasure (ρ.withDensity d₂) := isFiniteMeasure_withDensity hf₂
  have hpow : ∀ t ∈ Ioi (0 : ℝ), ∀ n : ℕ, (T t : ℝ) ^ n = Real.exp (-t) ^ n := by
    intro t ht n
    have h1 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩
    rw [hT]
    simp only [projIcc_of_mem zero_le_one h1]
  -- the moments of the images
  have hmom : ∀ (κ : ℝ → ℝ), AEMeasurable κ ρ → ∀ n : ℕ,
      ∫ x, (x : ℝ) ^ n ∂((ρ.withDensity fun t => ENNReal.ofReal (κ t)).map T) =
        ∫ t, max (κ t) 0 * Real.exp (-t) ^ n ∂ρ := by
    intro κ hκ n
    have hc : Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n := continuous_subtype_val.pow n
    rw [integral_map hTm.aemeasurable hc.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hκ.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [ENNReal.toReal_ofReal', smul_eq_mul, hpow t ht]
  have hle : ∀ (κ : ℝ → ℝ), Integrable κ ρ → ∀ n : ℕ,
      Integrable (fun t => max (κ t) 0 * Real.exp (-t) ^ n) ρ := by
    intro κ hκ n
    refine hκ.pos_part.mul_bdd (c := 1) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le n)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht)))
  have heq : (ρ.withDensity d₁).map T = (ρ.withDensity d₂).map T := by
    refine ext_of_moments fun n => ?_
    rw [hmom k hkm n, hmom (fun t => -k t) hkm.neg n, ← sub_eq_zero,
      ← integral_sub (hle k hg n) (hle (fun t => -k t) hg.neg n)]
    have h1 : (1 : ℝ) ≤ n + 1 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) (h _ h1)
    have h2 : Real.exp (-(n + 1) * t) = Real.exp (-t) ^ n * Real.exp (-t) := by
      rw [← pow_succ, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h3 : max (k t) 0 - max (-k t) 0 = k t := by
      rcases le_total 0 (k t) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    simp only
    rw [← sub_mul, h3, h2, hk]
    ring
  -- pull back by the logarithm
  set L : Icc (0 : ℝ) 1 → ℝ := fun x => -Real.log x with hL
  have hLm : Measurable L := (Real.measurable_log.comp measurable_subtype_coe).neg
  have hback : ∀ d : ℝ → ℝ≥0∞, ((ρ.withDensity d).map T).map L = ρ.withDensity d := by
    intro d
    rw [Measure.map_map hLm hTm]
    refine (Measure.map_congr ?_).trans Measure.map_id
    refine (withDensity_absolutelyContinuous ρ d).ae_le ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have h1 := hpow t ht 1
    simp only [pow_one] at h1
    change -Real.log (T t) = t
    rw [h1, Real.log_exp, neg_neg]
  have hfin : ρ.withDensity d₁ = ρ.withDensity d₂ := by
    rw [← hback d₁, ← hback d₂, heq]
  have hae := (withDensity_eq_iff hd₁m hd₂m hf₁).1 hfin
  filter_upwards [hae] with t ht
  have h1 : k t = 0 := by
    rcases le_total 0 (k t) with h | h
    · rw [hd₁, hd₂] at ht
      simp only [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), ENNReal.ofReal_eq_zero] at ht
      exact le_antisymm ht h
    · rw [hd₁, hd₂] at ht
      simp only [ENNReal.ofReal_of_nonpos h] at ht
      exact le_antisymm h (neg_nonpos.1 (ENNReal.ofReal_eq_zero.1 ht.symm))
  exact (mul_eq_zero.1 h1).resolve_left (Real.exp_ne_zero _)

end PlanarASD.Process
