module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A positive functional on bounded functions that is bounded in `L²` is a measure

For fixed `t > 0` and `x` the map `f ↦ 𝖳_t^Λ f(x)` (§12.1) is the integral against a measure. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD.Whole

/-- Bounded measurable functions. -/
@[expose] def BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

variable {α : Type*} [MeasurableSpace α]

theorem BM.const (c : ℝ) : BM (fun _ : α => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BM.add_mul {f g : α → ℝ} (hf : BM f) (hg : BM g) (c : ℝ) : BM fun x => f x + c * g x := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.add (hg.1.const_mul c), C + |c| * D, fun x => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]
  gcongr
  exacts [hC x, hD x]

theorem BM.indicator_one {A : Set α} (hA : MeasurableSet A) : BM (A.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hA, 1, fun x => by
    by_cases h : x ∈ A <;> simp [h]⟩

theorem BM.integrable {f : α → ℝ} (hf : BM f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)

/-- A functional that is linear, positive and bounded in `L²(m)` is a measure. -/
theorem exists_measure_of_functional (m : Measure α) [IsFiniteMeasure m] (S : (α → ℝ) → ℝ)
    (hS : ∀ f g, BM f → BM g → ∀ c : ℝ, S (fun x => f x + c * g x) = S f + c * S g)
    (h0 : ∀ f, BM f → (∀ x, 0 ≤ f x) → 0 ≤ S f) (K : ℝ)
    (hK : ∀ f, BM f → |S f| ≤ K * √(∫ x, f x ^ 2 ∂m)) :
    ∃ μ : Measure α, IsFiniteMeasure μ ∧
      (∀ A, MeasurableSet A → μ A = ENNReal.ofReal (S (A.indicator fun _ => 1))) ∧
      ∀ f, BM f → ∫ x, f x ∂μ = S f := by
  -- continuity under bounded pointwise convergence
  have hlim : ∀ (f : ℕ → α → ℝ) (g : α → ℝ) (C : ℝ), (∀ n, Measurable (f n)) →
      (∀ n x, |f n x| ≤ C) → BM g → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n => S (f n)) atTop (𝓝 (S g)) := by
    intro f g C hf hfC hg hfg
    obtain ⟨D, hD⟩ := hg.2
    have h1 : Tendsto (fun n => ∫ x, (f n x + (-1) * g x) ^ 2 ∂m) atTop (𝓝 0) := by
      have : Tendsto (fun n => ∫ x, (f n x + (-1) * g x) ^ 2 ∂m) atTop
          (𝓝 (∫ x, (g x + (-1) * g x) ^ 2 ∂m)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (C + D) ^ 2)
          (fun n => (((hf n).add (hg.1.const_mul _)).pow_const 2).aestronglyMeasurable)
          (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
          (ae_of_all _ fun x => ((hfg x).add_const _).pow 2)
        rw [Real.norm_eq_abs, abs_pow]
        have h1 := hfC n x
        have h2 := hD x
        have h3 : |f n x + (-1) * g x| ≤ C + D := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_one, one_mul]
          exact add_le_add h1 h2
        gcongr
      simpa using this
    have h2 : Tendsto (fun n => K * √(∫ x, (f n x + (-1) * g x) ^ 2 ∂m)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul K
      simpa using this
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2
    have hn : BM (f n) := ⟨hf n, C, hfC n⟩
    have := hK _ (hn.add_mul hg (-1))
    rw [hS _ _ hn hg] at this
    rwa [Real.dist_eq, sub_eq_add_neg, ← neg_one_mul]
  have hzero : S (fun _ => 0) = 0 := by
    have := hS _ _ (BM.const (α := α) 0) (BM.const 0) 1
    simp only [mul_zero, add_zero, one_mul] at this
    linarith
  let F : Set α → ℝ := fun A => S (A.indicator fun _ => 1)
  have hF0 : ∀ A, MeasurableSet A → 0 ≤ F A := fun A hA => h0 _ (BM.indicator_one hA) fun x =>
    indicator_nonneg (fun _ _ => zero_le_one) x
  have hsum : ∀ A : ℕ → Set α, (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
      HasSum (fun i => F (A i)) (F (⋃ i, A i)) := by
    intro A hA hd
    have hp : ∀ n, BM (fun x => ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ℝ)) x) ∧
        S (fun x => ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ℝ)) x) =
          ∑ i ∈ Finset.range n, F (A i) := by
      intro n
      induction n with
      | zero => simpa [hzero] using BM.const (α := α) 0
      | succ n ih =>
        have h1 := ih.1.add_mul (BM.indicator_one (hA n)) 1
        have h2 := hS _ _ ih.1 (BM.indicator_one (hA n)) 1
        simp only [one_mul] at h1 h2
        simp only [Finset.sum_range_succ]
        exact ⟨h1, by rw [h2, ih.2]⟩
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i => hF0 _ (hA i)]
    simp only [← (hp _).2]
    have hx : ∀ x, HasSum (fun i => (A i).indicator (fun _ => (1 : ℝ)) x)
        ((⋃ i, A i).indicator (fun _ => (1 : ℝ)) x) := fun x => by
      by_cases h : x ∈ ⋃ i, A i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        rw [indicator_of_mem h fun _ => (1 : ℝ)]
        have hs := hasSum_single (f := fun i => (A i).indicator (fun _ => (1 : ℝ)) x) i
          fun j hj => indicator_of_notMem (fun hxj => (hd hj).le_bot ⟨hxj, hi⟩) _
        simpa [hi] using hs
      · rw [indicator_of_notMem h]
        have : (fun i => (A i).indicator (fun _ => (1 : ℝ)) x) = fun _ => 0 := by
          funext i
          exact indicator_of_notMem (fun hi => h (mem_iUnion.2 ⟨i, hi⟩)) _
        rw [this]
        exact hasSum_zero
    refine hlim _ _ 1 (fun n => (hp n).1.1) (fun n x => ?_)
      (BM.indicator_one (MeasurableSet.iUnion hA)) fun x => (hx x).tendsto_sum_nat
    have h1 : ∀ i, 0 ≤ (A i).indicator (fun _ => (1 : ℝ)) x := fun i =>
      indicator_nonneg (fun _ _ => zero_le_one) x
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h1 i)]
    refine (sum_le_hasSum _ (fun i _ => h1 i) (hx x)).trans ?_
    exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x
  let μ : Measure α := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (F A))
    (by simp [F, hzero]) fun A hA hd => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hF0 _ (hA i)) (hsum A hA hd).summable,
        (hsum A hA hd).tsum_eq]
  have hμ : ∀ A, MeasurableSet A → μ A = ENNReal.ofReal (F A) := fun A hA =>
    Measure.ofMeasurable_apply A hA
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨μ, hfin, hμ, fun f hf => ?_⟩
  -- simple functions
  have hsimple : ∀ g : SimpleFunc α ℝ, ∫ x, g x ∂μ = S g := by
    intro g
    induction g using SimpleFunc.induction with
    | const c hA =>
      rename_i A
      have e : ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0)) =
          fun x => 0 + c * A.indicator (fun _ => (1 : ℝ)) x := by
        ext x
        by_cases h : x ∈ A <;> simp [h]
      rw [e, hS _ _ (BM.const 0) (BM.indicator_one hA), hzero]
      simp only [zero_add]
      rw [integral_const_mul, integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def,
        hμ _ hA, ENNReal.toReal_ofReal (hF0 _ hA)]
    | add _ h1 h2 =>
      rename_i f g _
      have bf : BM f := ⟨f.measurable, by
        obtain ⟨C, hC⟩ := f.exists_forall_norm_le
        exact ⟨C, hC⟩⟩
      have bg : BM g := ⟨g.measurable, by
        obtain ⟨C, hC⟩ := g.exists_forall_norm_le
        exact ⟨C, hC⟩⟩
      have e : ⇑(f + g) = fun x => f x + 1 * g x := by ext x; simp
      rw [e, hS _ _ bf bg, ← h1, ← h2, ← integral_const_mul,
        integral_add (bf.integrable μ) ((bg.integrable μ).const_mul 1)]
  obtain ⟨C, hC⟩ := hf.2
  have hsm : StronglyMeasurable f := hf.1.stronglyMeasurable
  have hC0 : ∀ n x, |hsm.approxBounded |C| n x| ≤ |C| := fun n x =>
    hsm.norm_approxBounded_le (abs_nonneg C) n x
  have ht : ∀ x, Tendsto (fun n => hsm.approxBounded |C| n x) atTop (𝓝 (f x)) := fun x =>
    hsm.tendsto_approxBounded_of_norm_le ((hC x).trans (le_abs_self C))
  have l1 := hlim _ f |C| (fun n => (hsm.approxBounded |C| n).measurable) hC0 hf ht
  have l2 : Tendsto (fun n => ∫ x, hsm.approxBounded |C| n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => |C|)
      (fun n => (hsm.approxBounded |C| n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hC0 n)) (ae_of_all _ ht)
  simp only [hsimple] at l2
  exact tendsto_nhds_unique l2 l1

end PlanarASD.Whole
