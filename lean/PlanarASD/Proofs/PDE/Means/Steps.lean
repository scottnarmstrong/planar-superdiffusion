module

public import PlanarASD.Proofs.PDE.Means.Partition

/-! Horizontal increments of functions which are constant on the squares of generation `n` of the
unit square: the increment of length `τ ≤ 3^{-n}` is carried by strips of
width `τ` on the left of the common edges of neighbouring squares. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

variable {α β : ℝ} {n : ℕ}

/-- The `L²` norm. -/
noncomputable def l2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  √(∫ x, f x ^ 2 ∂μ)

lemma l2_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : 0 ≤ l2 μ f :=
  Real.sqrt_nonneg _

lemma sq_l2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    l2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma l2_eq_toReal {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : l2 μ f = (eLpNorm f 2 μ).toReal := by
  rw [l2, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  norm_num

lemma l2_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : l2 μ (f + g) ≤ l2 μ f + l2 μ g := by
  rw [l2_eq_toReal hf, l2_eq_toReal hg, l2_eq_toReal (hf.add hg),
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/-- The squares of generation `n` which have a neighbour on the right. -/
def adj (n : ℕ) : Finset (Idx n) := Finset.univ.filter fun K => (K 0 : ℕ) + 1 < 3 ^ n

/-- The neighbour on the right. -/
def nxt (K : Idx n) : Idx n :=
  if h : (K 0 : ℕ) + 1 < 3 ^ n then Function.update K 0 ⟨(K 0 : ℕ) + 1, h⟩ else K

lemma mem_adj {K : Idx n} : K ∈ adj n ↔ (K 0 : ℕ) + 1 < 3 ^ n := by
  simp [adj]

lemma nxt_zero {K : Idx n} (h : K ∈ adj n) : (nxt K 0 : ℕ) = (K 0 : ℕ) + 1 := by
  rw [nxt, dite_eq_left (mem_adj.1 h)]
  simp

lemma nxt_one (K : Idx n) : nxt K 1 = K 1 := by
  unfold nxt
  split
  · rw [Function.update_of_ne (by decide)]
  · rfl

lemma nxt_injOn : Set.InjOn (nxt : Idx n → Idx n) (adj n) := by
  intro K hK K' hK' h
  funext d
  fin_cases d
  · have h0 := congrArg (fun k : Idx n => (k 0 : ℕ)) h
    simp only [nxt_zero hK, nxt_zero hK'] at h0
    exact Fin.ext (Nat.add_right_cancel h0)
  · have h1 := congrArg (fun k : Idx n => k 1) h
    simp only [nxt_one] at h1
    exact h1

/-- Sums over the neighbours are sums over some of the squares. -/
lemma sum_adj_nxt_le {F : Idx n → ℝ} (hF : ∀ K, 0 ≤ F K) :
    ∑ K ∈ adj n, F (nxt K) ≤ ∑ K, F K := by
  rw [← Finset.sum_image nxt_injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun K _ _ => hF K

/-- The domain of the increment of length `τ`. -/
def dom (α β τ : ℝ) : Set (ℝ × ℝ) := Ioo α (α + 1 - τ) ×ˢ Ioo β (β + 1)

lemma measurableSet_dom (α β τ : ℝ) : MeasurableSet (dom α β τ) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma dom_subset {τ : ℝ} (hτ : 0 ≤ τ) : dom α β τ ⊆ box α β 1 :=
  prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) Subset.rfl

lemma add_mem_box {τ : ℝ} (hτ : 0 ≤ τ) {q : ℝ × ℝ} (hq : q ∈ dom α β τ) :
    (q.1 + τ, q.2) ∈ box α β 1 :=
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩

instance (α β τ : ℝ) : IsFiniteMeasure (volume.restrict (dom α β τ)) :=
  ⟨by
    rw [Measure.restrict_apply_univ, dom, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

lemma memLp_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

/-- The increment of a function which is constant on the squares of generation `n`. -/
theorem setIntegral_dom_step {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ q, |f q| ≤ B)
    {c : Idx n → ℝ} (hc : ∀ K : Idx n, ∀ q ∈ qcell α β 1 n K, f q = c K) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτn : τ ≤ 1 / 3 ^ n) :
    ∫ q in dom α β τ, (f (q.1 + τ, q.2) - f q) ^ 2 =
      ∑ K ∈ adj n, (c (nxt K) - c K) ^ 2 * (τ * (1 / 3 ^ n)) := by
  set h : ℝ := 1 / 3 ^ n with hh
  have hh0 : 0 < h := by positivity
  have h3 : h * 3 ^ n = 1 := by
    rw [hh, div_mul_cancel₀ _ (by positivity)]
  set g : ℝ × ℝ → ℝ := fun q => (f (q.1 + τ, q.2) - f q) ^ 2 with hg
  have hgm : Measurable g :=
    ((hf.comp ((measurable_fst.add_const τ).prodMk measurable_snd)).sub hf).pow_const 2
  have hgi : IntegrableOn ((dom α β τ).indicator g) (box α β 1) := by
    refine Integrable.of_bound
      (hgm.indicator (measurableSet_dom α β τ)).aestronglyMeasurable ((B + B) ^ 2)
      (Eventually.of_forall fun q => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [hg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (hB (q.1 + τ, q.2))
    have h2 := abs_le.1 (hB q)
    exact sq_le_sq' (by linarith) (by linarith)
  have h1 : ∫ q in dom α β τ, g q = ∫ q in box α β 1, (dom α β τ).indicator g q := by
    rw [setIntegral_indicator (measurableSet_dom α β τ),
      inter_eq_self_of_subset_right (dom_subset hτ)]
  have hcell : ∀ K : Idx n, ∫ q in qcell α β 1 n K, (dom α β τ).indicator g q =
      if K ∈ adj n then (c (nxt K) - c K) ^ 2 * (τ * h) else 0 := by
    intro K
    set a := α + h * (K 0 : ℕ) with ha
    set b := β + h * (K 1 : ℕ) with hb
    have hQ : qcell α β 1 n K = Ioo a (a + h) ×ˢ Ioo b (b + h) := rfl
    have hJ : Ioo b (b + h) ⊆ Ioo β (β + 1) := Ioo_mul_subset (by norm_num) (K 1)
    have hI : Ioo a (a + h) ⊆ Ioo α (α + 1) := Ioo_mul_subset (by norm_num) (K 0)
    have hah : a + h ≤ α + 1 := by
      have := (Ioo_subset_Ioo_iff (lt_add_of_pos_right a hh0)).1 hI
      exact this.2
    have ha0 : α ≤ a := by
      have := (Ioo_subset_Ioo_iff (lt_add_of_pos_right a hh0)).1 hI
      exact this.1
    have hsame : ∀ q ∈ qcell α β 1 n K, q.1 + τ < a + h → g q = 0 := by
      intro q hq hlt
      have hq' : (q.1 + τ, q.2) ∈ qcell α β 1 n K := by
        rw [hQ] at hq ⊢
        exact ⟨⟨by linarith [hq.1.1], hlt⟩, hq.2⟩
      simp only [hg, hc K q hq, hc K _ hq', sub_self]
      ring
    by_cases hK : K ∈ adj n
    · rw [ite_eq_left hK]
      have hn2 : a + h + h ≤ α + 1 := by
        have h4 : (((K 0 : ℕ) + 2 : ℕ) : ℝ) ≤ 3 ^ n := by
          exact_mod_cast Nat.succ_le_of_lt (mem_adj.1 hK)
        push_cast at h4
        have := mul_le_mul_of_nonneg_left h4 hh0.le
        rw [h3] at this
        rw [ha]
        linarith
      set S : Set (ℝ × ℝ) := Ioo (a + h - τ) (a + h) ×ˢ Ioo b (b + h) with hS
      have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
      have hae : ∀ᵐ q ∂volume.restrict (qcell α β 1 n K),
          (dom α β τ).indicator g q = S.indicator (fun _ => (c (nxt K) - c K) ^ 2) q := by
        have hne : ∀ᵐ q : ℝ × ℝ, q.1 ≠ a + h - τ := by
          have : volume ({a + h - τ} ×ˢ (univ : Set ℝ)) = 0 := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
          refine (measure_eq_zero_iff_ae_notMem.1 this).mono fun q hq h => hq ?_
          exact ⟨h, mem_univ _⟩
        filter_upwards [ae_restrict_mem (measurableSet_qcell K), ae_restrict_of_ae hne]
          with q hq hqne
        have hqQ := hq
        rw [hQ] at hq
        have hqd : q ∈ dom α β τ :=
          ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hJ hq.2⟩
        rw [indicator_of_mem hqd]
        rcases lt_or_gt_of_ne hqne with hlt | hlt
        · rw [hsame q hqQ (by linarith),
            indicator_of_notMem (fun hm : q ∈ S => (lt_asymm hlt hm.1.1))]
        · have hqS : q ∈ S := ⟨⟨hlt, hq.1.2⟩, hq.2⟩
          have hq' : (q.1 + τ, q.2) ∈ qcell α β 1 n (nxt K) := by
            have e0 : α + 1 / 3 ^ n * ((nxt K 0 : ℕ) : ℝ) = a + h := by
              rw [nxt_zero hK, ha, hh]
              push_cast
              ring
            have e1 : β + 1 / 3 ^ n * ((nxt K 1 : ℕ) : ℝ) = b := by rw [nxt_one]
            have e2 : qcell α β 1 n (nxt K) =
                Ioo (a + h) (a + h + h) ×ˢ Ioo b (b + h) := by
              rw [← e0, ← e1]
              rfl
            rw [e2]
            exact ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩
          rw [indicator_of_mem hqS]
          simp only [hg, hc K q hqQ, hc _ _ hq']
      rw [integral_congr_ae hae, setIntegral_indicator hSm]
      have hsub : S ⊆ qcell α β 1 n K := by
        rw [hQ]
        exact prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) Subset.rfl
      rw [inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, hS,
        Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith)]
      ring
    · rw [ite_eq_right hK]
      have hlast : α + 1 ≤ a + h := by
        have h4 : (3 : ℝ) ^ n ≤ (((K 0 : ℕ) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_not_lt (fun hlt => hK (mem_adj.2 hlt))
        push_cast at h4
        have := mul_le_mul_of_nonneg_left h4 hh0.le
        rw [h3] at this
        rw [ha]
        linarith
      refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
      by_cases hqd : q ∈ dom α β τ
      · rw [indicator_of_mem hqd]
        exact hsame q hq (by linarith [hqd.1.2])
      · exact indicator_of_notMem hqd _
  rw [h1, setIntegral_box_eq_sum zero_le_one n hgi]
  simp only [hcell]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The increment is at most `(4 τ 3^n)^{1/2}` times the `L²` norm. -/
theorem setIntegral_dom_step_le {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ q, |f q| ≤ B) {c : Idx n → ℝ} (hc : ∀ K : Idx n, ∀ q ∈ qcell α β 1 n K, f q = c K)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτn : τ ≤ 1 / 3 ^ n) :
    ∫ q in dom α β τ, (f (q.1 + τ, q.2) - f q) ^ 2 ≤
      4 * τ * 3 ^ n * ∫ q in box α β 1, f q ^ 2 := by
  have hfm : MemLp f 2 (volume.restrict (box α β 1)) := memLp_of_bdd hf hB
  have hsq : ∫ q in box α β 1, f q ^ 2 = (1 / 3 ^ n) ^ 2 * ∑ K : Idx n, c K ^ 2 := by
    rw [setIntegral_box_eq_sum zero_le_one n hfm.integrable_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [setIntegral_congr_fun (measurableSet_qcell K) (g := fun _ => c K ^ 2)
      (fun q hq => by dsimp only; rw [hc K q hq]), setIntegral_const,
      measureReal_qcell zero_le_one, smul_eq_mul]
  have hsum : ∑ K ∈ adj n, (c (nxt K) - c K) ^ 2 ≤ 4 * ∑ K : Idx n, c K ^ 2 := by
    have h1 : ∑ K ∈ adj n, (c (nxt K) - c K) ^ 2 ≤
        ∑ K ∈ adj n, (2 * c (nxt K) ^ 2 + 2 * c K ^ 2) :=
      Finset.sum_le_sum fun K _ => by nlinarith [sq_nonneg (c (nxt K) + c K)]
    have h2 : ∑ K ∈ adj n, c (nxt K) ^ 2 ≤ ∑ K, c K ^ 2 :=
      sum_adj_nxt_le (F := fun K => c K ^ 2) fun K => sq_nonneg _
    have h3 : ∑ K ∈ adj n, c K ^ 2 ≤ ∑ K, c K ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun K _ _ => sq_nonneg _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  rw [setIntegral_dom_step hf hB hc hτ hτn, ← Finset.sum_mul, hsq]
  have h0 : 0 ≤ τ * (1 / 3 ^ n) := mul_nonneg hτ (by positivity)
  refine (mul_le_mul_of_nonneg_right hsum h0).trans (le_of_eq ?_)
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

end PlanarASD.Means

end
