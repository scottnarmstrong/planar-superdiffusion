module

public import PlanarASD.Proofs.Gauss.Product.Average
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space

/-! # Approximation of measurable functions by smooth functions of finitely many coordinates

The reduction to smooth functions in the proofs of Lemma 4.7 and Lemma 4.8. A function with
values in `[0, 1]` that is measurable for the coordinates in `𝒢` is a limit in `L¹` of functions in
the class `Smooth` with values in `[0, 1]` that depend only on coordinates in `𝒢`. -/

public section

open MeasureTheory Filter Topology

namespace PlanarASD.GaussProduct

/-- The quadratic Taylor bound of a function with a Lipschitz derivative. -/
theorem taylor_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    (hd : Differentiable ℝ h) {C : NNReal} (hC : LipschitzWith C (fderiv ℝ h)) (x v : E) :
    |h (x + v) - h x - fderiv ℝ h x v| ≤ C * ‖v‖ ^ 2 := by
  have key := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => h y - fderiv ℝ h x y) (f' := fun y => fderiv ℝ h y - fderiv ℝ h x)
    (C := C * ‖v‖) (x := x) (y := x + v)
    (fun y _ => ((hd y).hasFDerivAt.sub (fderiv ℝ h x).hasFDerivAt).hasFDerivWithinAt)
    (fun y hy => by
      rw [← dist_eq_norm]
      exact (hC.dist_le_mul y x).trans (by gcongr; exact hy))
    (Metric.mem_closedBall_self (norm_nonneg v)) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs, map_add] at key
  calc _ = |h (x + v) - (fderiv ℝ h x x + fderiv ℝ h x v) - (h x - fderiv ℝ h x x)| := by
        congr 1; ring
    _ ≤ _ := key.trans (le_of_eq (by ring))

/-- The derivative of a smooth function with compact support is Lipschitz. -/
theorem lipschitz_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    (hd : ContDiff ℝ 2 h) (hc : HasCompactSupport h) : ∃ C, LipschitzWith C (fderiv ℝ h) :=
  (hd.fderiv_right (m := 1) (by norm_num)).lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ)
    (by norm_num)

variable {κ : Type*} {S T : Finset κ} {K K' : ℝ} {f g : (κ → ℝ) → ℝ} {a b : κ → (κ → ℝ) → ℝ}

theorem Smooth.enlarge (h : Smooth S K f a) (hST : S ⊆ T) (hK : K ≤ K') :
    ∃ a' : κ → (κ → ℝ) → ℝ, Smooth T K' f a' ∧ ∀ k, (∀ x, a k x = 0) → ∀ x, a' k x = 0 := by
  classical
  have hK0 := h.nonneg
  refine ⟨fun k => if k ∈ S then a k else 0, ⟨h.meas, fun x => (h.bound x).trans hK, fun k => ?_,
    fun k x => ?_, fun x v => ?_⟩, fun k hk x => ?_⟩
  · split_ifs
    · exact h.ameas k
    · exact measurable_zero
  · split_ifs
    · exact (h.abound k x).trans hK
    · simpa using hK0.trans hK
  · have e : ∑ k ∈ T, (if k ∈ S then a k else 0) x * v k = ∑ k ∈ S, a k x * v k := by
      rw [← Finset.sum_subset hST fun k _ hk => by simp [hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [e]
    refine (h.taylor x v).trans ?_
    have h1 : ∑ k ∈ S, |v k| ≤ ∑ k ∈ T, |v k| :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ k ∈ S, |v k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := hK0.trans hK
    gcongr
  · by_cases hkS : k ∈ S <;> simp [hkS, hk x]

/-- `f` is smooth and depends only on coordinates in `𝒢`. -/
@[expose] def SmoothOn (𝒢 : Set κ) (f : (κ → ℝ) → ℝ) : Prop :=
  ∃ (S : Finset κ) (K : ℝ) (a : κ → (κ → ℝ) → ℝ), Smooth S K f a ∧ ∀ k ∉ 𝒢, ∀ x, a k x = 0

variable {𝒢 : Set κ}

theorem SmoothOn.common (hf : SmoothOn 𝒢 f) (hg : SmoothOn 𝒢 g) :
    ∃ (S : Finset κ) (K : ℝ) (a b : κ → (κ → ℝ) → ℝ), Smooth S K f a ∧ Smooth S K g b ∧
      (∀ k ∉ 𝒢, ∀ x, a k x = 0) ∧ ∀ k ∉ 𝒢, ∀ x, b k x = 0 := by
  classical
  obtain ⟨S, K, a, h1, h2⟩ := hf
  obtain ⟨T, K', b, h3, h4⟩ := hg
  obtain ⟨a', h5, h6⟩ := h1.enlarge (Finset.subset_union_left (s₂ := T)) (le_max_left K K')
  obtain ⟨b', h7, h8⟩ := h3.enlarge (Finset.subset_union_right (s₁ := S)) (le_max_right K K')
  exact ⟨S ∪ T, max K K', a', b', h5, h7, fun k hk => h6 k (h2 k hk), fun k hk => h8 k (h4 k hk)⟩

theorem smoothOn_const (c : ℝ) : SmoothOn 𝒢 fun _ : κ → ℝ => c :=
  ⟨∅, |c|, 0, ⟨measurable_const, fun _ => le_rfl, fun _ => measurable_zero, fun _ _ => by simp,
    fun _ _ => by simp⟩, fun _ _ _ => rfl⟩

theorem SmoothOn.add (hf : SmoothOn 𝒢 f) (hg : SmoothOn 𝒢 g) :
    SmoothOn 𝒢 fun x => f x + g x := by
  obtain ⟨S, K, a, b, h1, h2, h3, h4⟩ := hf.common hg
  refine ⟨S, K + K, fun k x => a k x + b k x, ⟨h1.meas.add h2.meas,
    fun x => (abs_add_le _ _).trans (add_le_add (h1.bound x) (h2.bound x)),
    fun k => (h1.ameas k).add (h2.ameas k),
    fun k x => (abs_add_le _ _).trans (add_le_add (h1.abound k x) (h2.abound k x)),
    fun x v => ?_⟩, fun k hk x => by simp [h3 k hk, h4 k hk]⟩
  have e : f (x + v) + g (x + v) - (f x + g x) - ∑ k ∈ S, (a k x + b k x) * v k =
      (f (x + v) - f x - ∑ k ∈ S, a k x * v k) + (g (x + v) - g x - ∑ k ∈ S, b k x * v k) := by
    simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1.taylor x v) (h2.taylor x v))

theorem SmoothOn.mul (hf : SmoothOn 𝒢 f) (hg : SmoothOn 𝒢 g) :
    SmoothOn 𝒢 fun x => f x * g x := by
  obtain ⟨S, K, a, b, h1, h2, h3, h4⟩ := hf.common hg
  have hK := h1.nonneg
  refine ⟨S, 6 * K ^ 2, fun k x => f x * b k x + g x * a k x, ⟨h1.meas.mul h2.meas,
    fun x => ?_, fun k => (h1.meas.mul (h2.ameas k)).add (h2.meas.mul (h1.ameas k)),
    fun k x => ?_, fun x v => ?_⟩, fun k hk x => by simp [h3 k hk, h4 k hk]⟩
  · rw [abs_mul]
    nlinarith [mul_le_mul (h1.bound x) (h2.bound x) (abs_nonneg _) hK, sq_nonneg K]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul (h1.bound x) (h2.abound k x) (abs_nonneg _) hK,
      mul_le_mul (h2.bound x) (h1.abound k x) (abs_nonneg _) hK, sq_nonneg K]
  · have t1 := h1.step_bounds zero_le_one x v
    have t2 := h2.step_bounds zero_le_one x v
    simp only [one_smul, one_mul] at t1 t2
    set N := ∑ k ∈ S, |v k|
    have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e : f (x + v) * g (x + v) - f x * g x - ∑ k ∈ S, (f x * b k x + g x * a k x) * v k =
        f x * (g (x + v) - g x - ∑ k ∈ S, b k x * v k) +
        g x * (f (x + v) - f x - ∑ k ∈ S, a k x * v k) +
        (f (x + v) - f x) * (g (x + v) - g x) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have q1 := mul_le_mul (h1.bound x) t2.2.2.2 (abs_nonneg _) hK
    have q2 := mul_le_mul (h2.bound x) t1.2.2.2 (abs_nonneg _) hK
    have q3 := mul_le_mul t1.2.1 t2.2.1 (abs_nonneg _) (by positivity)
    nlinarith

theorem SmoothOn.sum {J : Type*} (s : Finset J) {F : J → (κ → ℝ) → ℝ}
    (h : ∀ j ∈ s, SmoothOn 𝒢 (F j)) : SmoothOn 𝒢 fun x => ∑ j ∈ s, F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothOn_const 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A smooth function with compact support of one coordinate. -/
theorem smoothOn_coord {h : ℝ → ℝ} (hd : ContDiff ℝ 2 h) (hc : HasCompactSupport h) {k : κ}
    (hk : k ∈ 𝒢) : SmoothOn 𝒢 fun x => h (x k) := by
  classical
  obtain ⟨C, hC⟩ := lipschitz_fderiv hd hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  have hd' : Continuous fun x => fderiv ℝ h x 1 :=
    (hd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B', hB'⟩ := (hc.fderiv_apply ℝ 1).exists_bound_of_continuous hd'
  have b0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have b1 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  have b2 : (0 : ℝ) ≤ C := C.2
  refine ⟨{k}, B + B' + C, fun j x => if j = k then fderiv ℝ h (x k) 1 else 0,
    ⟨hd.continuous.measurable.comp (measurable_pi_apply k), fun x => ?_, fun j => ?_,
    fun j x => ?_, fun x v => ?_⟩, fun j hj x => ?_⟩
  · have := hB (x k); rw [Real.norm_eq_abs] at this; linarith
  · by_cases hj : j = k
    · simpa [hj, Function.comp_def] using hd'.measurable.comp (measurable_pi_apply k)
    · simp [hj]
  · split_ifs
    · have := hB' (x k); rw [Real.norm_eq_abs] at this; linarith
    · rw [abs_zero]; positivity
  · have t := taylor_of_lipschitz (hd.differentiable (by norm_num)) hC (x k) (v k)
    have e : fderiv ℝ h (x k) (v k) = fderiv ℝ h (x k) 1 * v k := by
      have := (fderiv ℝ h (x k)).map_smul (v k) 1
      rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at this
      exact this
    simp only [Finset.sum_singleton, ite_true, Pi.add_apply]
    rw [← e]
    refine t.trans ?_
    rw [Real.norm_eq_abs]
    gcongr
    linarith
  · have : j ≠ k := fun h => hj (h ▸ hk)
    simp [this]

/-- `u` is a limit in `L¹` of smooth functions with values in `[0, 1]`. -/
@[expose] def Approx (𝒢 : Set κ) (ν : Measure (κ → ℝ)) (u : (κ → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f, SmoothOn 𝒢 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∫ x, |u x - f x| ∂ν ≤ ε

variable {ν : Measure (κ → ℝ)} [IsProbabilityMeasure ν]

theorem integrable_unit {u : (κ → ℝ) → ℝ} (hu : Measurable u) (h : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    Integrable u ν :=
  Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)

theorem SmoothOn.measurable (h : SmoothOn 𝒢 f) : Measurable f := by
  obtain ⟨_, _, _, h, _⟩ := h; exact h.meas

private noncomputable def ind (A : Set (κ → ℝ)) : (κ → ℝ) → ℝ := A.indicator fun _ => 1

private theorem ind_meas {A : Set (κ → ℝ)} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

omit [IsProbabilityMeasure ν] in
private theorem ind_unit (A : Set (κ → ℝ)) (x : κ → ℝ) : 0 ≤ ind A x ∧ ind A x ≤ 1 := by
  by_cases h : x ∈ A <;> simp [ind, h]

private theorem approx_limit {u w : (κ → ℝ) → ℝ} (hu : Measurable u) (hu1 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hw : Measurable w) (hw1 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hA : Approx 𝒢 ν w) {ε : ℝ} (hε : 0 < ε)
    (h : ∫ x, |u x - w x| ∂ν ≤ ε / 2) :
    ∃ f, SmoothOn 𝒢 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∫ x, |u x - f x| ∂ν ≤ ε := by
  obtain ⟨f, h1, h2, h3⟩ := hA (ε / 2) (half_pos hε)
  refine ⟨f, h1, h2, ?_⟩
  have i1 := ((integrable_unit (ν := ν) hu hu1).sub (integrable_unit hw hw1)).abs
  have i2 := ((integrable_unit (ν := ν) hw hw1).sub (integrable_unit h1.measurable h2)).abs
  have i3 := ((integrable_unit (ν := ν) hu hu1).sub (integrable_unit h1.measurable h2)).abs
  have := integral_mono i3 (i1.add i2) fun x => abs_sub_le (u x) (w x) (f x)
  rw [integral_add' i1 i2] at this
  simp only [Pi.sub_apply] at this
  linarith

omit [IsProbabilityMeasure ν] in
private theorem approx_compl {A : Set (κ → ℝ)} (h : Approx 𝒢 ν (ind A)) :
    Approx 𝒢 ν (ind Aᶜ) := by
  intro ε hε
  obtain ⟨f, h1, h2, h3⟩ := h ε hε
  refine ⟨fun x => 1 + (-1) * f x, (smoothOn_const 1).add ((smoothOn_const (-1)).mul h1),
    fun x => ⟨by linarith [(h2 x).2], by linarith [(h2 x).1]⟩, le_trans (le_of_eq ?_) h3⟩
  congr 1; funext x
  by_cases hx : x ∈ A
  · simp only [ind, Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    rw [← abs_neg]; congr 1; ring
  · simp only [ind, Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
    rw [← abs_neg]; congr 1; ring

private theorem approx_inter {A B : Set (κ → ℝ)} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (hA : Approx 𝒢 ν (ind A)) (hB : Approx 𝒢 ν (ind B)) : Approx 𝒢 ν (ind (A ∩ B)) := by
  intro ε hε
  obtain ⟨f, h1, h2, h3⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨g, h4, h5, h6⟩ := hB (ε / 2) (half_pos hε)
  have hfg : ∀ x, 0 ≤ f x * g x ∧ f x * g x ≤ 1 := fun x =>
    ⟨mul_nonneg (h2 x).1 (h5 x).1, 
      (mul_le_mul (h2 x).2 (h5 x).2 (h5 x).1 zero_le_one).trans_eq (one_mul 1)⟩
  refine ⟨fun x => f x * g x, h1.mul h4, hfg, ?_⟩
  have i1 := ((integrable_unit (ν := ν) (ind_meas mA) (ind_unit A)).sub
    (integrable_unit h1.measurable h2)).abs
  have i2 := ((integrable_unit (ν := ν) (ind_meas mB) (ind_unit B)).sub
    (integrable_unit h4.measurable h5)).abs
  have i3 := ((integrable_unit (ν := ν) (ind_meas (mA.inter mB)) (ind_unit _)).sub
    (integrable_unit (h1.measurable.mul h4.measurable) hfg)).abs
  have := integral_mono i3 (i1.add i2) fun x => by
    have e : ind (A ∩ B) x = ind A x * ind B x := by
      by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [ind, hx, hy]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, e]
    have e2 : ind A x * ind B x - f x * g x =
      (ind A x - f x) * ind B x + f x * (ind B x - g x) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ind_unit B x).1, abs_of_nonneg (h2 x).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ind_unit B x).2)
      (mul_le_of_le_one_left (abs_nonneg _) (h2 x).2)
  rw [integral_add' i1 i2] at this
  simp only [Pi.sub_apply, Pi.mul_apply] at this
  linarith

private theorem approx_iUnion_mono {A : ℕ → Set (κ → ℝ)} (mA : ∀ n, MeasurableSet (A n))
    (hm : Monotone A) (hA : ∀ n, Approx 𝒢 ν (ind (A n))) : Approx 𝒢 ν (ind (⋃ n, A n)) := by
  intro ε hε
  have mU := MeasurableSet.iUnion mA
  have h1 : Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 h1).1 (ν.real (⋃ n, A n) - ε / 2) (by linarith)).exists
  refine approx_limit (ind_meas mU) (ind_unit _) (ind_meas (mA n)) (ind_unit _) (hA n) hε ?_
  have hs : A n ⊆ ⋃ n, A n := Set.subset_iUnion A n
  have e : ∀ x, |ind (⋃ n, A n) x - ind (A n) x| = ((⋃ n, A n) \ A n).indicator (fun _ => 1) x := by
    intro x
    by_cases hx : x ∈ A n
    · have hy := hs hx
      simp only [ind, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      rw [Set.indicator_of_notMem fun h => h.2 hx]; simp
    · by_cases hy : x ∈ ⋃ n, A n
      · simp only [ind, Set.indicator_of_notMem hx, Set.indicator_of_mem hy]
        rw [Set.indicator_of_mem (Set.mem_sdiff_of_mem hy hx)]; simp
      · simp only [ind, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
        rw [Set.indicator_of_notMem fun h => hy h.1]; simp
  simp_rw [e]
  rw [integral_indicator_const _ (mU.diff (mA n)), smul_eq_mul, mul_one,
    measureReal_sdiff hs (mA n)]
  linarith

private theorem approx_ball {k : κ} (hk : k ∈ 𝒢) (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Approx 𝒢 ν (ind ((fun x : κ → ℝ => x k) ⁻¹' Metric.ball c R)) := by
  have hr : ∀ n : ℕ, 0 < R * (n + 1) / (n + 2) ∧ R * (n + 1) / (n + 2) < R := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  let A : ℕ → Set (κ → ℝ) := fun n =>
    (fun x : κ → ℝ => x k) ⁻¹' Metric.closedBall c (R * (n + 1) / (n + 2))
  let φ : ∀ n : ℕ, ContDiffBump c := fun n => ⟨R * (n + 1) / (n + 2), R, (hr n).1, (hr n).2⟩
  have mk : Measurable fun x : κ → ℝ => x k := measurable_pi_apply k
  have mA : ∀ n, MeasurableSet (A n) := fun n => mk measurableSet_closedBall
  have hm : Monotone A := fun m n hmn => Set.preimage_mono (Metric.closedBall_subset_closedBall (by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hR.le (sub_nonneg.2 this)]))
  have eU : ⋃ n, A n = (fun x : κ → ℝ => x k) ⁻¹' Metric.ball c R := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_preimage, Metric.mem_closedBall, Metric.mem_ball]
    refine ⟨fun ⟨n, h⟩ => h.trans_lt (hr n).2, fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - dist (x k) c))
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (sub_pos.2 h)] at hn
    rw [le_div_iff₀ (by positivity)]
    nlinarith [dist_nonneg (x := x k) (y := c)]
  intro ε hε
  have h1 : Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 h1).1 (ν.real (⋃ n, A n) - ε) (by linarith)).exists
  have mU := MeasurableSet.iUnion mA
  have hs : A n ⊆ ⋃ n, A n := Set.subset_iUnion A n
  have hf : SmoothOn 𝒢 fun x => φ n (x k) :=
    smoothOn_coord (φ n).contDiff (φ n).hasCompactSupport hk
  have hu : ∀ x : κ → ℝ, 0 ≤ φ n (x k) ∧ φ n (x k) ≤ 1 := fun x => ⟨(φ n).nonneg, (φ n).le_one⟩
  refine ⟨_, hf, hu, ?_⟩
  rw [← eU]
  have i1 := ((integrable_unit (ν := ν) (ind_meas mU) (ind_unit _)).sub
    (integrable_unit hf.measurable hu)).abs
  have i2 : Integrable (((⋃ n, A n) \ A n).indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const _).indicator (mU.diff (mA n))
  refine (integral_mono i1 i2 fun x => ?_).trans ?_
  · simp only [Pi.sub_apply]
    by_cases hx : x ∈ A n
    · have hy := hs hx
      have h1 : φ n (x k) = 1 := (φ n).one_of_mem_closedBall hx
      rw [Set.indicator_of_notMem fun h => h.2 hx, h1]
      simp [ind, Set.indicator_of_mem hy]
    · by_cases hy : x ∈ ⋃ n, A n
      · rw [Set.indicator_of_mem (Set.mem_sdiff_of_mem hy hx)]
        simp only [ind, Set.indicator_of_mem hy]
        rw [abs_of_nonneg (by linarith [(hu x).2])]; linarith [(hu x).1]
      · rw [Set.indicator_of_notMem fun h => hy h.1]
        have h0 : φ n (x k) = 0 := by
          refine (φ n).zero_of_le_dist (not_lt.1 fun h => hy ?_)
          rw [eU]; exact h
        simp [ind, Set.indicator_of_notMem hy, h0]
  · rw [integral_indicator_const _ (mU.diff (mA n)), smul_eq_mul, mul_one,
      measureReal_sdiff hs (mA n)]
    linarith

/-- The events of the coordinates in `𝒢`. -/
@[expose, reducible] def coordSigma (𝒢 : Set κ) : MeasurableSpace (κ → ℝ) :=
  ⨆ k ∈ 𝒢, MeasurableSpace.comap (fun w : κ → ℝ => w k) inferInstance

theorem coordSigma_le (𝒢 : Set κ) : coordSigma 𝒢 ≤ MeasurableSpace.pi :=
  iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

private theorem approx_set {A : Set (κ → ℝ)} (hA : MeasurableSet[coordSigma 𝒢] A) :
    Approx 𝒢 ν (ind A) := by
  have compl : ∀ B : Set (κ → ℝ), MeasurableSet B ∧ Approx 𝒢 ν (ind B) →
      MeasurableSet Bᶜ ∧ Approx 𝒢 ν (ind Bᶜ) := fun B h => ⟨h.1.compl, approx_compl h.2⟩
  have union : ∀ B C : Set (κ → ℝ), MeasurableSet B ∧ Approx 𝒢 ν (ind B) →
      MeasurableSet C ∧ Approx 𝒢 ν (ind C) →
      MeasurableSet (B ∪ C) ∧ Approx 𝒢 ν (ind (B ∪ C)) := fun B C h h' => by
    have := compl _ ⟨h.1.compl.inter h'.1.compl, approx_inter h.1.compl h'.1.compl
      (approx_compl h.2) (approx_compl h'.2)⟩
    rwa [← Set.compl_union, compl_compl] at this
  have empty : MeasurableSet (∅ : Set (κ → ℝ)) ∧ Approx 𝒢 ν (ind (∅ : Set (κ → ℝ))) :=
    ⟨MeasurableSet.empty, fun ε hε => ⟨fun _ => 0, smoothOn_const 0, fun _ => by simp,
      by simpa [ind] using hε.le⟩⟩
  let m : MeasurableSpace (κ → ℝ) :=
    { MeasurableSet' := fun B => MeasurableSet B ∧ Approx 𝒢 ν (ind B)
      measurableSet_empty := empty
      measurableSet_compl := compl
      measurableSet_iUnion := fun B hB => by
        have acc : ∀ n, MeasurableSet (Set.accumulate B n) ∧
            Approx 𝒢 ν (ind (Set.accumulate B n)) := by
          intro n
          induction n with
          | zero => simpa [Set.accumulate_zero_nat] using hB 0
          | succ n ih => rw [Set.accumulate_succ]; exact union _ _ ih (hB (n + 1))
        refine ⟨MeasurableSet.iUnion fun n => (hB n).1, ?_⟩
        rw [← Set.iUnion_accumulate]
        exact approx_iUnion_mono (fun n => (acc n).1) Set.monotone_accumulate fun n => (acc n).2 }
  have hle : coordSigma 𝒢 ≤ m := by
    refine iSup₂_le fun k hk => ?_
    suffices h : ∀ c, MeasurableSet[m] ((fun w : κ → ℝ => w k) ⁻¹' Set.Ioi c) from
      (measurable_of_Ioi (mδ := m) h).comap_le
    intro c
    have e : (fun w : κ → ℝ => w k) ⁻¹' Set.Ioi c =
        ⋃ n : ℕ, (fun w : κ → ℝ => w k) ⁻¹' Metric.ball (c + (n + 1)) (n + 1) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq,
        abs_lt]
      refine ⟨fun h => ?_, fun ⟨n, h1, h2⟩ => by linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (w k - c)
      exact ⟨n, by linarith, by linarith⟩
    rw [e]
    exact @MeasurableSet.iUnion _ _ m _ _ fun n =>
      ⟨measurable_pi_apply k Metric.isOpen_ball.measurableSet, approx_ball hk _ (by positivity)⟩
  exact (hle A hA).2

/-- The approximation of a function with values in `[0, 1]`. -/
theorem approx_of_measurable {u : (κ → ℝ) → ℝ} (hu : Measurable[coordSigma 𝒢] u)
    (hu1 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) : Approx 𝒢 ν u := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 / ε).trans hN
  let A : ℕ → Set (κ → ℝ) := fun j => {x | ((j + 1 : ℕ) : ℝ) ≤ N * u x}
  have mA' : ∀ j, MeasurableSet[coordSigma 𝒢] (A j) := fun j =>
    hu (measurableSet_le measurable_const (measurable_id.const_mul (N : ℝ)))
  have mA : ∀ j, MeasurableSet (A j) := fun j => coordSigma_le 𝒢 _ (mA' j)
  let w : (κ → ℝ) → ℝ := fun x => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ind (A j) x
  have ew : ∀ x, w x = (N : ℝ)⁻¹ * ⌊N * u x⌋₊ := fun x => by
    have h0 : 0 ≤ N * u x := mul_nonneg hN0.le (hu1 x).1
    have h1 : ⌊N * u x⌋₊ ≤ N := by
      have : ⌊N * u x⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith [(hu1 x).2])
      simpa using this
    simp only [w, ind, Set.indicator_apply, A, Set.mem_ofPred_eq, ← Nat.le_floor_iff h0,
      Finset.sum_boole]
    congr 2
    have : (Finset.range N).filter (fun j => j + 1 ≤ ⌊N * u x⌋₊) = Finset.range ⌊N * u x⌋₊ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have huw : ∀ x, w x ≤ u x ∧ u x ≤ w x + (N : ℝ)⁻¹ := fun x => by
    rw [ew]
    have h0 : 0 ≤ N * u x := mul_nonneg hN0.le (hu1 x).1
    have h1 := Nat.floor_le h0
    have h2 := (Nat.lt_floor_add_one (N * u x)).le
    constructor
    · rw [inv_mul_le_iff₀ hN0]; exact h1
    · have : u x = (N : ℝ)⁻¹ * (N * u x) := by field_simp
      rw [this, ← mul_add_one]
      exact mul_le_mul_of_nonneg_left (by simpa [← this] using h2) (by positivity)
  have hw1 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x =>
    ⟨by rw [ew]; positivity, (huw x).1.trans (hu1 x).2⟩
  have mw : Measurable w :=
    (Finset.measurable_fun_sum _ fun j _ => ind_meas (mA j)).const_mul _
  have mu : Measurable u := hu.mono (coordSigma_le 𝒢) le_rfl
  refine approx_limit mu hu1 mw hw1 ?_ hε ?_
  · intro δ hδ
    choose f h1 h2 h3 using fun j => approx_set (ν := ν) (mA' j) δ hδ
    have hr : ∀ x, 0 ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j x ∧
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j x ≤ 1 := fun x => by
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (h2 j x).1), ?_⟩
      rw [inv_mul_le_iff₀ hN0, mul_one]
      exact (Finset.sum_le_sum fun j _ => (h2 j x).2).trans (by simp)
    refine ⟨_, (smoothOn_const (N : ℝ)⁻¹).mul (SmoothOn.sum (Finset.range N) fun j _ => h1 j), hr,
      ?_⟩
    have i1 : ∀ j, Integrable (fun x => |ind (A j) x - f j x|) ν := fun j =>
      ((integrable_unit (ind_meas (mA j)) (ind_unit _)).sub
        (integrable_unit (h1 j).measurable (h2 j))).abs
    have i2 := (integrable_finsetSum (Finset.range N) fun j _ => i1 j).const_mul (N : ℝ)⁻¹
    have i3 := ((integrable_unit (ν := ν) mw hw1).sub (integrable_unit
      ((Finset.measurable_fun_sum (Finset.range N) fun j _ =>
        (h1 j).measurable).const_mul (N : ℝ)⁻¹) hr)).abs
    refine (integral_mono i3 i2 fun x => ?_).trans ?_
    · simp only [Pi.sub_apply, w]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hN0)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    · rw [integral_const_mul, integral_finsetSum _ fun j _ => i1 j, inv_mul_le_iff₀ hN0]
      exact (Finset.sum_le_sum fun j _ => h3 j).trans (by simp)
  · have i := ((integrable_unit (ν := ν) mu hu1).sub (integrable_unit mw hw1)).abs
    refine (integral_mono i (integrable_const (N : ℝ)⁻¹) fun x => ?_).trans ?_
    · simp only [Pi.sub_apply]
      rw [abs_of_nonneg (by linarith [(huw x).1])]; linarith [(huw x).2]
    · simp only [integral_const, probReal_univ, one_smul]
      rw [inv_le_comm₀ hN0 (half_pos hε), inv_div]
      exact hN.le

end PlanarASD.GaussProduct
