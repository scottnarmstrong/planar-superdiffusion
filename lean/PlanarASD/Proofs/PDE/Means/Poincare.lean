module

public import PlanarASD.Proofs.PDE.Means.Oscillation
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Proof of `MultiscalePoincare.Stmt`, which replaces Lemma 5.5(ii):
the multiscale Poincaré inequality with the weights `(j+1) 3^{-j}`, for `H¹` and `H¹₀`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient

namespace PlanarASD.Means

variable {α β l : ℝ} {u p₁ p₂ : ℝ × ℝ → ℝ}

/-- The `L²` mean of the means of the field `(p₁, p₂)` on the squares of generation `j`. -/
noncomputable def mnrm (α β l : ℝ) (j : ℕ) (p₁ p₂ : ℝ × ℝ → ℝ) : ℝ :=
  √(scl α β l j p₁ ^ 2 + scl α β l j p₂ ^ 2) / l

lemma mnrm_nonneg (hl : 0 < l) (j : ℕ) : 0 ≤ mnrm α β l j p₁ p₂ :=
  div_nonneg (Real.sqrt_nonneg _) hl.le

lemma mnrm_le (hl : 0 < l) (j : ℕ) (h1 : MemLp p₁ 2 (volume.restrict (box α β l)))
    (h2 : MemLp p₂ 2 (volume.restrict (box α β l))) :
    mnrm α β l j p₁ p₂ ≤ √(nrm α β l p₁ ^ 2 + nrm α β l p₂ ^ 2) / l := by
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) hl.le
  · exact pow_le_pow_left₀ (scl_nonneg _ _) (scl_le hl j h1) 2
  · exact pow_le_pow_left₀ (scl_nonneg _ _) (scl_le hl j h2) 2

lemma summable_weight : Summable fun j : ℕ => ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 3⁻¹)
    (by rw [Real.norm_eq_abs]; norm_num [abs_of_pos])
  have h0 := summable_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  exact (h1.add h0).congr fun j => by rw [pow_one]; ring

lemma summable_weight_mnrm (hl : 0 < l) (h1 : MemLp p₁ 2 (volume.restrict (box α β l)))
    (h2 : MemLp p₂ 2 (volume.restrict (box α β l))) :
    Summable fun j : ℕ => ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (mnrm_nonneg hl j))
    (fun j => mul_le_mul_of_nonneg_left (mnrm_le hl j h1 h2) (by positivity)) ?_
  exact summable_weight.mul_right _

lemma summable_pow_mnrm (hl : 0 < l) (h1 : MemLp p₁ 2 (volume.restrict (box α β l)))
    (h2 : MemLp p₂ 2 (volume.restrict (box α β l))) (m : ℕ) :
    Summable fun i : ℕ => (3 : ℝ)⁻¹ ^ i * mnrm α β l (m + i) p₁ p₂ := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (mnrm_nonneg hl _))
    (fun j => mul_le_mul_of_nonneg_left (mnrm_le hl _ h1 h2) (by positivity)) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

/-- The line representation passes to smaller squares. -/
lemma SqH1.mono {α' β' l' : ℝ} (h : SqH1 α β l u p₁ p₂) (hl' : 0 ≤ l') (ha : α ≤ α')
    (ha' : α' + l' ≤ α + l) (hb : β ≤ β') (hb' : β' + l' ≤ β + l) :
    SqH1 α' β' l' u p₁ p₂ := by
  have hsub : box α' β' l' ⊆ box α β l :=
    prod_mono (Ioo_subset_Ioo ha ha') (Ioo_subset_Ioo hb hb')
  have hm : volume.restrict (box α' β' l') ≤ volume.restrict (box α β l) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨h.memLp.mono_measure hm, h.memLp₁.mono_measure hm, h.memLp₂.mono_measure hm, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hb hb') h.hor] with y hy
    exact hy.mono ha (le_add_of_nonneg_right hl') ha'
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha ha') h.ver] with x hx
    exact hx.mono hb (le_add_of_nonneg_right hl') hb'

lemma SqH1.qcell (h : SqH1 α β l u p₁ p₂) (hl : 0 ≤ l) {m : ℕ} (K : Idx m) :
    SqH1 (α + l / 3 ^ m * (K 0 : ℕ)) (β + l / 3 ^ m * (K 1 : ℕ)) (l / 3 ^ m) u p₁ p₂ := by
  have hh : 0 ≤ l / 3 ^ m := by positivity
  have key : ∀ (a : ℝ) (n : Fin (3 ^ m)), a ≤ a + l / 3 ^ m * (n : ℕ) ∧
      a + l / 3 ^ m * (n : ℕ) + l / 3 ^ m ≤ a + l := by
    intro a n
    have h3 : ((n : ℕ) : ℝ) + 1 ≤ 3 ^ m := by exact_mod_cast Nat.succ_le_of_lt n.2
    have h4 := mul_le_mul_of_nonneg_left h3 hh
    rw [div_mul_cancel₀ l (by positivity : (3 : ℝ) ^ m ≠ 0)] at h4
    have h5 : 0 ≤ l / 3 ^ m * ((n : ℕ) : ℝ) := by positivity
    constructor <;> linarith
  exact h.mono hh (key α (K 0)).1 (key α (K 0)).2 (key β (K 1)).1 (key β (K 1)).2

/-- The mean over one of the nine squares minus the mean over the square. -/
theorem abs_mean_child_le (hl : 0 < l) (h : SqH1 α β l u p₁ p₂) (r : Idx 1) :
    |(⨍ q in Means.qcell α β l 1 r, u q) - ⨍ q in box α β l, u q| ≤
      144 * l * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ := by
  set r₀ : Fin 3 := Fin.cast (pow_one 3) (r 0) with hr₀
  set r₁ : Fin 3 := Fin.cast (pow_one 3) (r 1) with hr₁
  have hcell : Means.qcell α β l 1 r = third α l r₀ ×ˢ third β l r₁ := by
    simp only [Means.qcell, box, third, pow_one, hr₀, hr₁, Fin.val_cast]
  set I : Set ℝ := Ioo α (α + l) with hI
  set J : Set ℝ := Ioo β (β + l) with hJ
  set I' : Set ℝ := third α l r₀ with hI'
  set J' : Set ℝ := third β l r₁ with hJ'
  have hI'I : I' ⊆ I := third_subset hl.le r₀
  have hJ'J : J' ⊆ J := third_subset hl.le r₁
  have hrbox : volume.restrict (box α β l) = (volume.restrict I).prod (volume.restrict J) :=
    restrict_box α β l
  have hui : IntegrableOn u (box α β l) := h.memLp.integrable (by norm_num)
  have hp1i : IntegrableOn p₁ (box α β l) := h.memLp₁.integrable (by norm_num)
  have hp2i : IntegrableOn p₂ (box α β l) := h.memLp₂.integrable (by norm_num)
  set H₁ : ℝ × ℝ → ℝ := fun q => 3 * l * wgt α l r₀ q.1 * J'.indicator (fun _ => 1) q.2
    with hH₁
  set H₂ : ℝ × ℝ → ℝ := fun q => l * wgt β l r₁ q.2 with hH₂
  have hJ'm : MeasurableSet J' := measurableSet_Ioo
  have hH1m : Measurable H₁ :=
    (((continuous_wgt α l r₀).measurable.comp measurable_fst).const_mul _).mul
      ((measurable_const.indicator hJ'm).comp measurable_snd)
  have hH2m : Measurable H₂ :=
    ((continuous_wgt β l r₁).measurable.comp measurable_snd).const_mul _
  have hind1 : ∀ y : ℝ, |J'.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ J' <;> simp [hy]
  have hH1b : ∀ q ∈ box α β l, |H₁ q| ≤ 12 * l := by
    intro q hq
    have h1 := abs_wgt_le hl r₀ hq.1
    have h2 := hind1 q.2
    rw [hH₁]
    dsimp only
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * l)]
    have h3 : 3 * l * |wgt α l r₀ q.1| * |J'.indicator (fun _ => (1 : ℝ)) q.2| ≤
        3 * l * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
        (by positivity)
    linarith
  have hH2b : ∀ q ∈ box α β l, |H₂ q| ≤ 12 * l := by
    intro q hq
    have h1 := abs_wgt_le hl r₁ hq.2
    rw [hH₂]
    dsimp only
    rw [abs_mul, abs_of_pos hl]
    have := mul_le_mul_of_nonneg_left h1 hl.le
    linarith
  have hsame : ∀ (j : ℕ) (k : Idx j), ∀ x ∈ Means.qcell α β l j k,
      ∀ y ∈ Means.qcell α β l j k, |x.1 - y.1| ≤ l * (3 : ℝ)⁻¹ ^ j ∧
        |x.2 - y.2| ≤ l * (3 : ℝ)⁻¹ ^ j := by
    intro j k x hx y hy
    have e : l * (3 : ℝ)⁻¹ ^ j = l / 3 ^ j := by rw [inv_pow, div_eq_mul_inv]
    rw [e, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  have hwosc : ∀ (a : ℝ) (s : Fin 3) (j : ℕ) (x y : ℝ), |x - y| ≤ l * (3 : ℝ)⁻¹ ^ j →
      |wgt a l s x - wgt a l s y| ≤ 4 * (3 : ℝ)⁻¹ ^ j := by
    intro a s j x y hxy
    refine (abs_wgt_sub_le hl s x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [div_le_iff₀ hl, mul_comm]
    exact hxy
  have hH1o : ∀ j : ℕ, 1 ≤ j → ∀ k : Idx j, ∀ x ∈ Means.qcell α β l j k,
      ∀ y ∈ Means.qcell α β l j k, |H₁ x - H₁ y| ≤ 12 * l * (3 : ℝ)⁻¹ ^ j := by
    intro j hj k x hx y hy
    have hJxy : J'.indicator (fun _ => (1 : ℝ)) x.2 = J'.indicator (fun _ => (1 : ℝ)) y.2 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = 1 + i := ⟨j - 1, by omega⟩
      obtain ⟨⟨K, s⟩, rfl⟩ := (comb 1 i).surjective k
      rw [qcell_comb] at hx hy
      have hx' := qcell_subset (by positivity) s hx
      have hy' := qcell_subset (by positivity) s hy
      have hthird : ∀ z : ℝ × ℝ,
          z ∈ box (α + l / 3 ^ 1 * (K 0 : ℕ)) (β + l / 3 ^ 1 * (K 1 : ℕ)) (l / 3 ^ 1) →
          J'.indicator (fun _ => (1 : ℝ)) z.2 =
            if (K 1 : ℕ) = (r₁ : ℕ) then 1 else 0 := by
        intro z hz
        have hz2 := hz.2
        rw [pow_one] at hz2
        by_cases hK : (K 1 : ℕ) = (r₁ : ℕ)
        · have : z.2 ∈ J' := by
            rw [hJ', third, ← hK]
            exact hz2
          simp [this, hK]
        · have : z.2 ∉ J' := by
            intro hc
            rw [hJ', third] at hc
            exact (disjoint_Ioo_mul (a := β) (h := l / 3) (by positivity) hK).le_bot ⟨hz2, hc⟩
          simp [this, hK]
      rw [hthird x hx', hthird y hy']
    have hb := hwosc α r₀ j x.1 y.1 (hsame j k x hx y hy).1
    have e : H₁ x - H₁ y = 3 * l * (wgt α l r₀ x.1 - wgt α l r₀ y.1) *
        J'.indicator (fun _ => (1 : ℝ)) y.2 := by
      simp only [hH₁, hJxy]
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * l)]
    have h3 : 3 * l * |wgt α l r₀ x.1 - wgt α l r₀ y.1| *
        |J'.indicator (fun _ => (1 : ℝ)) y.2| ≤ 3 * l * (4 * (3 : ℝ)⁻¹ ^ j) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (hind1 _) (abs_nonneg _)
        (by positivity)
    linarith
  have hH2o : ∀ j : ℕ, 1 ≤ j → ∀ k : Idx j, ∀ x ∈ Means.qcell α β l j k,
      ∀ y ∈ Means.qcell α β l j k, |H₂ x - H₂ y| ≤ 12 * l * (3 : ℝ)⁻¹ ^ j := by
    intro j _ k x hx y hy
    have hb := hwosc β r₁ j x.2 y.2 (hsame j k x hx y hy).2
    rw [hH₂]
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos hl]
    have h3 := mul_le_mul_of_nonneg_left hb hl.le
    have h4 : 0 ≤ l * (3 : ℝ)⁻¹ ^ j := by positivity
    linarith
  have K1 := abs_setIntegral_mul_le hl hH1m (by positivity : 0 ≤ 12 * l) hH1b hH1o h.memLp₁
  have K2 := abs_setIntegral_mul_le hl hH2m (by positivity : 0 ≤ 12 * l) hH2b hH2o h.memLp₂
  have hH1i : IntegrableOn (fun q => H₁ q * p₁ q) (box α β l) :=
    hp1i.bdd_mul hH1m.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_box _ _ _)).mono fun q hq => hH1b q hq)
  have hH2i : IntegrableOn (fun q => H₂ q * p₂ q) (box α β l) :=
    hp2i.bdd_mul hH2m.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_box _ _ _)).mono fun q hq => hH2b q hq)
  -- the part along horizontal lines
  have hui' : Integrable u ((volume.restrict I).prod (volume.restrict J)) := hrbox ▸ hui
  have huIJ' : Integrable u ((volume.restrict I).prod (volume.restrict J')) := by
    have := hui'.restrict (s := univ ×ˢ J')
    rwa [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hJ'm,
      inter_eq_self_of_subset_left hJ'J] at this
  have huI'J' : Integrable u ((volume.restrict I').prod (volume.restrict J')) := by
    have := huIJ'.restrict (s := I' ×ˢ univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict
      (show MeasurableSet I' from measurableSet_Ioo), inter_eq_self_of_subset_left hI'I] at this
  have hA : (3 / l) * (∫ y in J', ∫ x in I', u (x, y)) -
      (1 / l) * (∫ y in J', ∫ x in I, u (x, y)) =
      -∫ y in J', ∫ t in I, wgt α l r₀ t * p₁ (t, y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (huI'J'.integral_prod_right.const_mul _)
        (huIJ'.integral_prod_right.const_mul _), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ'J h.hor,
      huIJ'.prod_left_ae] with y hy hyi
    exact hy.mean_third hl r₀ hyi
  have hB : (3 / l) * (∫ x in I, ∫ y in J', u (x, y)) -
      (1 / l) * (∫ x in I, ∫ y in J, u (x, y)) =
      -∫ x in I, ∫ t in J, wgt β l r₁ t * p₂ (x, t) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (huIJ'.integral_prod_left.const_mul _)
        (hui'.integral_prod_left.const_mul _), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h.ver, hui'.prod_right_ae] with x hx hxi
    exact hx.mean_third hl r₁ hxi
  have hHA : ∫ q in box α β l, H₁ q * p₁ q =
      3 * l * ∫ y in J', ∫ t in I, wgt α l r₀ t * p₁ (t, y) := by
    have hi : Integrable (fun q => H₁ q * p₁ q)
        ((volume.restrict I).prod (volume.restrict J)) := hrbox ▸ hH1i
    rw [hrbox, integral_prod_symm _ hi, ← integral_const_mul]
    have e : (fun y => ∫ x, H₁ (x, y) * p₁ (x, y) ∂volume.restrict I) =
        J'.indicator fun y => 3 * l * ∫ t in I, wgt α l r₀ t * p₁ (t, y) := by
      funext y
      by_cases hy : y ∈ J'
      · rw [indicator_of_mem hy, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          simp only [hH₁, indicator_of_mem hy]; ring)
      · rw [indicator_of_notMem hy]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun x => by
          simp only [hH₁, indicator_of_notMem hy, mul_zero, zero_mul, Pi.zero_apply])
    rw [e, setIntegral_indicator hJ'm, inter_eq_self_of_subset_right hJ'J]
  have hHB : ∫ q in box α β l, H₂ q * p₂ q =
      l * ∫ x in I, ∫ t in J, wgt β l r₁ t * p₂ (x, t) := by
    have hi : Integrable (fun q => H₂ q * p₂ q)
        ((volume.restrict I).prod (volume.restrict J)) := hrbox ▸ hH2i
    rw [hrbox, integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [hH₂]; ring)
  have hm1 : ∫ q in Means.qcell α β l 1 r, u q = ∫ y in J', ∫ x in I', u (x, y) := by
    rw [hcell, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ huI'J']
  have hm0 : ∫ q in box α β l, u q = ∫ x in I, ∫ y in J, u (x, y) := by
    rw [hrbox, integral_prod _ hui']
  have hswap : ∫ y in J', ∫ x in I, u (x, y) = ∫ x in I, ∫ y in J', u (x, y) := by
    rw [← integral_prod_symm _ huIJ', ← integral_prod _ huIJ']
  have hΔ : (⨍ q in Means.qcell α β l 1 r, u q) - ⨍ q in box α β l, u q =
      -(l ^ 2)⁻¹ * ((∫ q in box α β l, H₁ q * p₁ q) + ∫ q in box α β l, H₂ q * p₂ q) := by
    rw [setAverage_eq, setAverage_eq, measureReal_qcell hl.le, measureReal_box hl.le, hm1,
      hm0, hHA, hHB]
    rw [hswap] at hA
    simp only [smul_eq_mul, pow_one]
    set a := ∫ y in J', ∫ x in I', u (x, y)
    set b := ∫ x in I, ∫ y in J', u (x, y)
    set c := ∫ x in I, ∫ y in J, u (x, y)
    set d := ∫ y in J', ∫ t in I, wgt α l r₀ t * p₁ (t, y)
    set e := ∫ x in I, ∫ t in J, wgt β l r₁ t * p₂ (x, t)
    have hd : d = -((3 / l) * a - (1 / l) * b) := by linarith
    have he : e = -((3 / l) * b - (1 / l) * c) := by linarith
    rw [hd, he]
    field_simp
    ring
  have hs1 := summable_inv3_scl hl h.memLp₁
  have hs2 := summable_inv3_scl hl h.memLp₂
  have hsm : Summable fun j : ℕ => (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ := by
    simpa using summable_pow_mnrm hl h.memLp₁ h.memLp₂ 0
  have hsum : (∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j p₁) +
      ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j p₂ ≤
      2 * l * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ := by
    rw [← hs1.tsum_add hs2, ← tsum_mul_left]
    refine (hs1.add hs2).tsum_le_tsum (fun j => ?_) (hsm.mul_left _)
    have e : l * mnrm α β l j p₁ p₂ = √(scl α β l j p₁ ^ 2 + scl α β l j p₂ ^ 2) := by
      rw [mnrm, mul_div_cancel₀ _ hl.ne']
    have a1 : scl α β l j p₁ ≤ l * mnrm α β l j p₁ p₂ := by
      rw [e]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have a2 : scl α β l j p₂ ≤ l * mnrm α β l j p₁ p₂ := by
      rw [e]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h3 : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 h3, mul_le_mul_of_nonneg_left a2 h3]
  rw [hΔ, neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (l ^ 2)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ((add_le_add K1 K2).trans ?_)
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  ring

/-- The squares of generation `i` in the squares of generation `m` are those of `m + i`. -/
lemma sum_scl_sq (hl : 0 < l) (m i : ℕ) (g : ℝ × ℝ → ℝ) :
    ∑ K : Idx m, scl (α + l / 3 ^ m * (K 0 : ℕ)) (β + l / 3 ^ m * (K 1 : ℕ)) (l / 3 ^ m) i g ^ 2 =
      scl α β l (m + i) g ^ 2 := by
  have e : ∀ (a b s : ℝ) (j : ℕ), 0 ≤ s → scl a b s j g ^ 2 =
      ∑ k : Idx j, (s / 3 ^ j) ^ 2 * (⨍ y in Means.qcell a b s j k, g y) ^ 2 := by
    intro a b s j hs
    rw [scl, nrm, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _), setIntegral_cm_sq hs]
  have hs : l / 3 ^ m / 3 ^ i = l / 3 ^ (m + i) := by rw [div_div, ← pow_add]
  rw [e α β l (m + i) hl.le, sum_comb]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [e _ _ _ i (by positivity)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qcell_comb, hs]

/-- The difference of the means of two consecutive generations. -/
theorem nrm_cm_succ_sub_le (hl : 0 < l) (h : SqH1 α β l u p₁ p₂) (m : ℕ) :
    nrm α β l (cm α β l (m + 1) u - cm α β l m u) ≤
      144 * l ^ 2 * ((3 : ℝ)⁻¹ ^ m * ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * mnrm α β l (m + i) p₁ p₂) := by
  set D := cm α β l (m + 1) u - cm α β l m u with hD
  set s : ℝ := l / 3 ^ m with hs
  have hs0 : 0 < s := by positivity
  set v : ℕ → Idx m → ℝ := fun i K =>
    s * mnrm (α + s * (K 0 : ℕ)) (β + s * (K 1 : ℕ)) s i p₁ p₂ with hv
  have hDm : MemLp D 2 (volume.restrict (box α β l)) :=
    (memLp_cm α β l (m + 1) u _ 2).sub (memLp_cm α β l m u _ 2)
  have hsumK : ∀ K : Idx m, Summable fun i : ℕ => (3 : ℝ)⁻¹ ^ i * v i K := by
    intro K
    have hK := h.qcell hl.le K
    refine ((summable_pow_mnrm hs0 hK.memLp₁ hK.memLp₂ 0).mul_left s).congr fun i => ?_
    rw [zero_add, hv]
    ring
  have hcell : ∀ K : Idx m, ∫ q in Means.qcell α β l m K, D q ^ 2 ≤
      (144 * s) ^ 2 * (∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K) ^ 2 := by
    intro K
    have hK := h.qcell hl.le K
    set a := α + s * (K 0 : ℕ) with ha
    set b := β + s * (K 1 : ℕ) with hb
    have hbox : Means.qcell α β l m K = box a b s := rfl
    have hDK : IntegrableOn (fun q => D q ^ 2) (box a b s) :=
      (hDm.integrable_sq).mono_measure
        (Measure.restrict_mono (hbox ▸ qcell_subset hl.le K) le_rfl)
    set B : ℝ := 144 * s * ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * mnrm a b s i p₁ p₂ with hB
    have hBv : B = 144 * ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K := by
      rw [hB, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun i => ?_
      rw [hv]
      ring
    have hsub : ∀ r : Idx 1, ∫ q in Means.qcell a b s 1 r, D q ^ 2 ≤ (s / 3) ^ 2 * B ^ 2 := by
      intro r
      have hconst : ∀ q ∈ Means.qcell a b s 1 r, D q ^ 2 =
          ((⨍ y in Means.qcell a b s 1 r, u y) - ⨍ y in box a b s, u y) ^ 2 := by
        intro q hq
        have h1 : q ∈ Means.qcell α β l (m + 1) (comb m 1 (K, r)) := by
          rw [qcell_comb]
          exact hq
        have h2 : q ∈ Means.qcell α β l m K := by
          rw [hbox]
          exact qcell_subset hs0.le r hq
        rw [hD, Pi.sub_apply, cm_of_mem hl.le u h1, cm_of_mem hl.le u h2, qcell_comb, hbox]
      rw [setIntegral_congr_fun (measurableSet_qcell r)
        (g := fun _ => ((⨍ y in Means.qcell a b s 1 r, u y) - ⨍ y in box a b s, u y) ^ 2)
        hconst, setIntegral_const, measureReal_qcell hs0.le, smul_eq_mul, pow_one]
      refine mul_le_mul_of_nonneg_left (sq_le_sq' ?_ ?_) (by positivity)
      · exact (abs_le.1 (abs_mean_child_le hs0 hK r)).1
      · exact (abs_le.1 (abs_mean_child_le hs0 hK r)).2
    rw [hbox, setIntegral_box_eq_sum hs0.le 1 hDK]
    refine (Finset.sum_le_sum fun r _ => hsub r).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul, hBv]
    push_cast
    ring
  -- Minkowski's inequality over the squares of generation `m`
  set f : ℕ → EuclideanSpace ℝ (Idx m) := fun i => (3 : ℝ)⁻¹ ^ i • WithLp.toLp 2 (v i) with hf
  have hnorm : ∀ i, ‖f i‖ = l * ((3 : ℝ)⁻¹ ^ i * mnrm α β l (m + i) p₁ p₂) := by
    intro i
    have h3 : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ i := by positivity
    have e : ‖WithLp.toLp 2 (v i)‖ = l * mnrm α β l (m + i) p₁ p₂ := by
      have r1 : l * mnrm α β l (m + i) p₁ p₂ =
          √(scl α β l (m + i) p₁ ^ 2 + scl α β l (m + i) p₂ ^ 2) := by
        rw [mnrm, mul_div_cancel₀ _ hl.ne']
      rw [r1, EuclideanSpace.norm_eq, ← sum_scl_sq hl m i p₁, ← sum_scl_sq hl m i p₂,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Real.norm_eq_abs, sq_abs, ← hs]
      simp only [hv, mnrm]
      rw [mul_div_cancel₀ _ hs0.ne', Real.sq_sqrt (by positivity)]
    rw [hf]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg h3, e]
    ring
  have hsn : Summable fun i => ‖f i‖ :=
    ((summable_pow_mnrm hl h.memLp₁ h.memLp₂ m).mul_left l).congr fun i => (hnorm i).symm
  have hsf : Summable f := hsn.of_norm
  have hcoord : ∀ K, (∑' i, f i) K = ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K := by
    intro K
    have := (EuclideanSpace.proj (𝕜 := ℝ) K).map_tsum hsf
    exact this.trans (tsum_congr fun i => by simp [hf])
  have hmink : √(∑ K : Idx m, (∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K) ^ 2) ≤
      l * ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * mnrm α β l (m + i) p₁ p₂ := by
    have h1 := norm_tsum_le_tsum_norm hsn
    rw [EuclideanSpace.norm_eq, tsum_congr hnorm, tsum_mul_left] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have htot : ∫ q in box α β l, D q ^ 2 ≤
      (144 * s) ^ 2 * ∑ K : Idx m, (∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K) ^ 2 := by
    rw [setIntegral_box_eq_sum hl.le m hDm.integrable_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ => hcell K
  have h144 : (0 : ℝ) ≤ 144 * s := by positivity
  calc nrm α β l D
      ≤ √((144 * s) ^ 2 * ∑ K : Idx m, (∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K) ^ 2) :=
        Real.sqrt_le_sqrt htot
    _ = 144 * s * √(∑ K : Idx m, (∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * v i K) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h144]
    _ ≤ 144 * s * (l * ∑' i : ℕ, (3 : ℝ)⁻¹ ^ i * mnrm α β l (m + i) p₁ p₂) :=
        mul_le_mul_of_nonneg_left hmink h144
    _ = _ := by
        rw [hs, inv_pow]
        field_simp

/-- A finite sum of tails is bounded by the sum with the weights `j + 1`. -/
lemma sum_tail_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hs : Summable fun j : ℕ => ((j : ℝ) + 1) * a j) (M : ℕ) :
    ∑ m ∈ Finset.range M, ∑' i, a (m + i) ≤ ∑' j : ℕ, ((j : ℝ) + 1) * a j := by
  have hsa : Summable a := Summable.of_nonneg_of_le ha
    (fun j => le_mul_of_one_le_left (ha j) (le_add_of_nonneg_left (Nat.cast_nonneg j))) hs
  set b : ℕ → ℕ → ℝ := fun m j => if m ≤ j then a j else 0 with hb
  have hbs : ∀ m, Summable (b m) := fun m =>
    Summable.of_nonneg_of_le (fun j => by simp only [hb]; split_ifs <;> simp [ha])
      (fun j => by simp only [hb]; split_ifs <;> simp [ha]) hsa
  have htail : ∀ m, ∑' i, a (m + i) = ∑' j, b m j := by
    intro m
    have h0 : ∑ i ∈ Finset.range m, b m i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [hb]
        rw [ite_eq_right (not_le.2 (Finset.mem_range.1 hi))]
    rw [← (hbs m).sum_add_tsum_nat_add m, h0, zero_add]
    refine tsum_congr fun i => ?_
    simp only [hb]
    rw [ite_eq_left (Nat.le_add_left m i), add_comm]
  simp only [htail]
  rw [← Summable.tsum_finsetSum fun m _ => hbs m]
  refine (summable_sum fun m _ => hbs m).tsum_le_tsum (fun j => ?_) hs
  have h1 : ∑ m ∈ Finset.range M, b m j = ∑ m ∈ (Finset.range M).filter (· ≤ j), a j := by
    rw [Finset.sum_filter]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ha j)
  have h2 : ((Finset.range M).filter (· ≤ j)).card ≤ j + 1 := by
    refine (Finset.card_le_card (t := Finset.range (j + 1)) fun m hm => ?_).trans
      (Finset.card_range _).le
    rw [Finset.mem_filter] at hm
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hm.2)
  exact_mod_cast h2

/-- The multiscale Poincaré inequality in coordinates. -/
theorem nrm_sub_mean_le (hl : 0 < l) (h : SqH1 α β l u p₁ p₂) :
    nrm α β l (u - fun _ => ⨍ y in box α β l, u y) ≤
      144 * l ^ 2 * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ := by
  set c : ℝ × ℝ → ℝ := fun _ => ⨍ y in box α β l, u y with hc
  set T := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ with hT
  set a : ℕ → ℝ := fun j => (3 : ℝ)⁻¹ ^ j * mnrm α β l j p₁ p₂ with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (by positivity) (mnrm_nonneg hl j)
  have hsa : Summable fun j : ℕ => ((j : ℝ) + 1) * a j :=
    (summable_weight_mnrm hl h.memLp₁ h.memLp₂).congr fun j => by rw [ha, mul_assoc]
  have hmem : ∀ j, MemLp (cm α β l j u) 2 (volume.restrict (box α β l)) := fun j =>
    memLp_cm α β l j u _ 2
  have htel : ∀ M, nrm α β l (cm α β l M u - cm α β l 0 u) ≤
      ∑ m ∈ Finset.range M, 144 * l ^ 2 * ∑' i, a (m + i) := by
    intro M
    induction M with
    | zero => simp [nrm]
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have e : cm α β l (M + 1) u - cm α β l 0 u =
          (cm α β l M u - cm α β l 0 u) + (cm α β l (M + 1) u - cm α β l M u) := by
        abel
      have step : nrm α β l (cm α β l (M + 1) u - cm α β l M u) ≤
          144 * l ^ 2 * ∑' i, a (M + i) := by
        refine (nrm_cm_succ_sub_le hl h M).trans (le_of_eq ?_)
        rw [← tsum_mul_left]
        congr 1
        refine tsum_congr fun i => ?_
        simp only [ha]
        rw [pow_add, mul_assoc]
      rw [e]
      exact (nrm_add_le ((hmem M).sub (hmem 0))
        ((hmem (M + 1)).sub (hmem M))).trans (add_le_add ih step)
  have hbound : ∀ M, nrm α β l (cm α β l M u - cm α β l 0 u) ≤ 144 * l ^ 2 * T := by
    intro M
    refine (htel M).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_tail_le ha0 hsa M).trans (le_of_eq ?_))
      (by positivity)
    rw [hT]
    exact tsum_congr fun j => by rw [ha, mul_assoc]
  have hc0 : MemLp c 2 (volume.restrict (box α β l)) := memLp_const _
  have h0 : nrm α β l (cm α β l 0 u - c) = 0 := by
    have : ∫ q in box α β l, (cm α β l 0 u - c) q ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_box _ _ _)] with q hq
      rw [Pi.sub_apply, cm_zero hl hq, hc]
      simp
    rw [nrm, this, Real.sqrt_zero]
  have hle : ∀ M, nrm α β l (u - c) ≤ nrm α β l (cm α β l M u - u) + 144 * l ^ 2 * T := by
    intro M
    have e : u - c = (u - cm α β l M u) +
        ((cm α β l M u - cm α β l 0 u) + (cm α β l 0 u - c)) := by
      abel
    have m1 := h.memLp.sub (hmem M)
    have m2 := (hmem M).sub (hmem 0)
    have m3 := (hmem 0).sub hc0
    rw [e]
    refine (nrm_add_le m1 (m2.add m3)).trans (add_le_add (nrm_sub_comm _ _).le ?_)
    refine (nrm_add_le m2 m3).trans ?_
    rw [h0, add_zero]
    exact hbound M
  have hlim := (tendsto_nrm_cm_sub hl h.memLp).add_const (144 * l ^ 2 * T)
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim hle

/-! ### The mean of a function of `H¹₀` -/

lemma setIntegral_eq_of_isTest {z : Plane} {l : ℝ} {φ : Plane → ℝ}
    (hφ : IsTest (openSquare z l) φ) :
    ∫ x in openSquare z l, φ x =
      -∫ x in openSquare z l, (x 0 - z 0) * (∇ φ x) 0 := by
  have hd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
  have hc : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport
      fun x => fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    hφ.compact.fderiv_apply ℝ _
  have hz : Continuous fun x : Plane => x 0 - z 0 :=
    (PiLp.continuous_apply 2 _ 0).sub continuous_const
  have hfd : ∀ x : Plane, HasFDerivAt (fun x : Plane => x 0 - z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := fun x =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const _
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
    (μ := (volume : Measure Plane)) (f := fun x : Plane => x 0 - z 0) (g := φ)
    (v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (by
      simp only [(hfd _).fderiv]
      simpa using hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.compact)
    ((hz.mul hc).integrable_of_hasCompactSupport hcs.mul_left)
    ((hz.mul hφ.contDiff.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left)
    (fun x _ => (hfd x).differentiableAt) (fun x _ => hd x)
  simp only [(hfd _).fderiv] at ibp
  have e1 : ∀ x : Plane, (∇ φ x) 0 = fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    intro x
    have := inner_gradient_left (𝕜 := ℝ) (f := φ) (x := x)
      (y := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at this
    simpa using this
  have s1 : ∫ x in openSquare z l, φ x = ∫ x, φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hc => hx (hφ.support hc)
  have s2 : ∫ x in openSquare z l, (x 0 - z 0) * (∇ φ x) 0 =
      ∫ x, (x 0 - z 0) * fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    simp only [e1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun hc => hx (hφ.support hc))]
    simp
  rw [s1, s2, ibp, neg_neg]
  simp

lemma tendsto_setIntegral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {g k : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hk : MemLp k 2 μ) (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, k x * f n x ∂μ) atTop (nhds (∫ x, k x * g x ∂μ)) := by
  refine tendsto_integral_of_L1' _
    (Eventually.of_forall fun n => hk.integrable_mul (hf n)) ?_
  have hle : ∀ n, eLpNorm ((fun x => k x * f n x) - fun x => k x * g x) 1 μ ≤
      eLpNorm k 2 μ * eLpNorm (fun x => f n x - g x) 2 μ := by
    intro n
    have e : ((fun x => k x * f n x) - fun x => k x * g x) = k • fun x => f n x - g x := by
      funext x
      simp [mul_sub]
    rw [e]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hk.aestronglyMeasurable ((hf n).sub hg).aestronglyMeasurable
  have hlim := ENNReal.Tendsto.const_mul h (Or.inr hk.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) hle

/-- The integral of a function of `H¹₀` of a square is given by its gradient. -/
theorem setIntegral_eq_of_isH10 {z : Plane} {l : ℝ} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 (openSquare z l) u p) :
    ∫ x in openSquare z l, u x = -∫ x in openSquare z l, (x 0 - z 0) * p x 0 := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  set μ := volume.restrict (openSquare z l) with hμ
  have hφm : ∀ n, MemLp (φ n) 2 μ := fun n =>
    (hφ n).contDiff.continuous.memLp_of_hasCompactSupport (hφ n).compact
  have hφg : ∀ n, MemLp (fun x => ∇ (φ n) x) 2 μ := by
    intro n
    have hcont : Continuous fun x => ∇ (φ n) x :=
      (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        ((hφ n).contDiff.continuous_fderiv (by simp))
    refine hcont.memLp_of_hasCompactSupport ?_
    exact ((hφ n).compact.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm)
      (map_zero _)
  have hk : MemLp (fun x : Plane => x 0 - z 0) 2 μ := by
    refine MemLp.of_bound ((PiLp.continuous_apply 2 _ 0).sub
      continuous_const).aestronglyMeasurable (l / 2) ?_
    filter_upwards [ae_restrict_mem (isOpen_openSquare z l).measurableSet] with x hx
    exact (hx 0).le
  have hcomp : ∀ n, eLpNorm (fun x => (∇ (φ n) x) 0 - p x 0) 2 μ ≤
      eLpNorm (fun x => ∇ (φ n) x - p x) 2 μ := by
    intro n
    refine eLpNorm_mono
      (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable
        ((hφg n).sub h.gradMemLp).aestronglyMeasurable).congr
          (Eventually.of_forall fun x => by simp)) fun x => ?_
    have := PiLp.norm_apply_le (∇ (φ n) x - p x) 0
    simpa using this
  have l1 : Tendsto (fun n => ∫ x, (1 : ℝ) * φ n x ∂μ) atTop (nhds (∫ x, 1 * u x ∂μ)) :=
    tendsto_setIntegral_mul hφm h.memLp (memLp_const 1) h1
  have l2 : Tendsto (fun n => ∫ x, (x 0 - z 0) * (∇ (φ n) x) 0 ∂μ) atTop
      (nhds (∫ x, (x 0 - z 0) * p x 0 ∂μ)) := by
    refine tendsto_setIntegral_mul (f := fun n x => (∇ (φ n) x) 0) (g := fun x => p x 0)
      (fun n => (hφg n).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      (h.gradMemLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) hk ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => zero_le) hcomp
  simp only [one_mul] at l1
  refine tendsto_nhds_unique l1 (l2.neg.congr fun n => ?_)
  exact (setIntegral_eq_of_isTest (hφ n)).symm

end PlanarASD.Means

namespace PlanarASD

open Means

/-- The multiscale Poincaré inequality with the weights `(j+1) 3^{-j}`. -/
theorem MultiscalePoincare.proof : MultiscalePoincare.Stmt := by
  refine ⟨150, by norm_num, fun z l hl u p => ?_⟩
  have main : IsH1 (openSquare z l) u p →
      √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) ≤
        144 * l * ∑' j : ℕ, scaleWeight j *
          √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) ∧
      ∑' j : ℕ, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) =
        ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j *
          mnrm (z 0 - l / 2) (z 1 - l / 2) l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) := by
    intro h
    set α := z 0 - l / 2 with hα
    set β := z 1 - l / 2 with hβ
    have hS := (sqH1_of_isH1 hl h).1
    rw [← hα, ← hβ] at hS
    have hv : volume.real (openSquare z l) = l ^ 2 := measureReal_openSquare z hl.le
    have hmean : ∀ g : Plane → ℝ, ⨍ x in openSquare z l, g x =
        ⨍ q in box α β l, g (pt q) := by
      intro g
      rw [setAverage_eq, setAverage_eq, hv, measureReal_box hl.le, setIntegral_openSquare]
    have hpi : ∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)), IntegrableOn p (cell z l j k) := by
      intro j k
      have hsub : cell z l j k ⊆ openSquare z l := by
        intro x hx
        have h1 : pt (x 0, x 1) ∈ cell z l j k := by rwa [pt_coords]
        have h2 : (x 0, x 1) ∈ Means.qcell α β l j k := by
          rw [hα, hβ, ← preimage_cell]
          exact h1
        have h3 := qcell_subset hl.le k h2
        rw [hα, hβ, ← preimage_openSquare] at h3
        simpa [pt_coords] using h3
      exact (h.gradMemLp.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hcoord : ∀ (j : ℕ) (i : Fin 2) (x : Plane),
        cellMean z l j p x i = cellMean z l j (fun y => p y i) x := by
      intro j i x
      have e : ∀ v : Plane, v i = EuclideanSpace.proj (𝕜 := ℝ) i v := fun v => rfl
      rw [e, cellMean, cellMean, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (EuclideanSpace.proj (𝕜 := ℝ) i) (⨍ y in cell z l j k, p y) =
          ⨍ y in cell z l j k, p y i := by
        rw [setAverage_eq, setAverage_eq, map_smul,
          ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hpi j k)]
        rfl
      by_cases hx : x ∈ cell z l j k
      · rw [indicator_of_mem hx, indicator_of_mem hx, this]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
    have hN : ∀ j : ℕ, √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) =
        mnrm α β l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) := by
      intro j
      have hnorm : ∀ q : ℝ × ℝ, ‖cellMean z l j p (pt q)‖ ^ 2 =
          cm α β l j (fun q => p (pt q) 0) q ^ 2 + cm α β l j (fun q => p (pt q) 1) q ^ 2 := by
        intro q
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, hcoord, hcoord, cellMean_pt, cellMean_pt]
      rw [hmean, setAverage_eq, measureReal_box hl.le, smul_eq_mul]
      simp only [hnorm]
      rw [integral_add (memLp_cm α β l j _ _ 2).integrable_sq
        (memLp_cm α β l j _ _ 2).integrable_sq, mnrm, scl, scl, nrm, nrm,
        Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _), inv_mul_eq_div,
        Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le]
    have hsum : ∑' j : ℕ, scaleWeight j *
        √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) =
        ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j *
          mnrm α β l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) :=
      tsum_congr fun j => by rw [hN j, scaleWeight]
    refine ⟨?_, hsum⟩
    have hmain := nrm_sub_mean_le hl hS
    have hL : √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) =
        nrm α β l ((fun q => u (pt q)) - fun _ => ⨍ y in box α β l, u (pt y)) / l := by
      rw [hmean, hmean, setAverage_eq, measureReal_box hl.le, smul_eq_mul, inv_mul_eq_div,
        Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le]
      rfl
    rw [hL, hsum, div_le_iff₀ hl]
    refine hmain.trans (le_of_eq ?_)
    ring
  have hsum0 : 0 ≤ ∑' j : ℕ, scaleWeight j *
      √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) :=
    tsum_nonneg fun j => mul_nonneg (by unfold scaleWeight; positivity) (Real.sqrt_nonneg _)
  constructor
  · intro h
    refine (main h).1.trans (mul_le_mul_of_nonneg_right ?_ hsum0)
    linarith
  · intro h10
    have h : IsH1 (openSquare z l) u p := h10.toIsH1
    obtain ⟨h1, h2⟩ := main h
    set S := openSquare z l with hS
    set m : ℝ := ⨍ y in S, u y with hm
    set T := ∑' j : ℕ, scaleWeight j * √(⨍ x in S, ‖cellMean z l j p x‖ ^ 2) with hT
    set α := z 0 - l / 2 with hα
    set β := z 1 - l / 2 with hβ
    have hSq := (sqH1_of_isH1 hl h).1
    rw [← hα, ← hβ] at hSq
    have hv : volume.real S = l ^ 2 := measureReal_openSquare z hl.le
    -- the mean
    have hmb : |m| ≤ 6 * l * T := by
      set H : ℝ × ℝ → ℝ := fun q => q.1 - z 0 with hH
      have hHm : Measurable H := measurable_fst.sub_const _
      have hHb : ∀ q ∈ box α β l, |H q| ≤ l := by
        intro q hq
        have h1 := hq.1.1
        have h2 := hq.1.2
        rw [hα] at h1 h2
        rw [hH, abs_le]
        constructor <;> dsimp only <;> linarith
      have hHo : ∀ j : ℕ, 1 ≤ j → ∀ k : Idx j, ∀ x ∈ Means.qcell α β l j k,
          ∀ y ∈ Means.qcell α β l j k, |H x - H y| ≤ l * (3 : ℝ)⁻¹ ^ j := by
        intro j _ k x hx y hy
        have e : l * (3 : ℝ)⁻¹ ^ j = l / 3 ^ j := by rw [inv_pow, div_eq_mul_inv]
        rw [e, hH, abs_le]
        constructor <;> dsimp only <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
      have K := abs_setIntegral_mul_le hl hHm hl.le hHb hHo hSq.memLp₁
      have hint : ∫ x in S, u x = -∫ q in box α β l, H q * p (pt q) 0 := by
        rw [hS, setIntegral_eq_of_isH10 h10, setIntegral_openSquare]
        rfl
      have hsm : Summable fun j : ℕ => (3 : ℝ)⁻¹ ^ j *
          mnrm α β l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) := by
        simpa using summable_pow_mnrm hl hSq.memLp₁ hSq.memLp₂ 0
      have hle : ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j (fun q => p (pt q) 0) ≤ l * T := by
        rw [h2, ← tsum_mul_left]
        refine (summable_inv3_scl hl hSq.memLp₁).tsum_le_tsum (fun j => ?_)
          ((summable_weight_mnrm hl hSq.memLp₁ hSq.memLp₂).mul_left l)
        have a1 : scl α β l j (fun q => p (pt q) 0) ≤
            l * mnrm α β l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) := by
          rw [mnrm, mul_div_cancel₀ _ hl.ne']
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
        have h3 : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ j := by positivity
        have h4 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h5 := mnrm_nonneg (α := α) (β := β) (p₁ := fun q => p (pt q) 0)
          (p₂ := fun q => p (pt q) 1) hl j
        refine (mul_le_mul_of_nonneg_left a1 h3).trans ?_
        have h6 := mul_nonneg (mul_nonneg h4 h3) (mul_nonneg hl.le h5)
        nlinarith
      rw [hm, setAverage_eq, hv, smul_eq_mul, hint, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (l ^ 2)⁻¹), abs_neg,
        inv_mul_le_iff₀ (by positivity)]
      refine K.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_))
      ring
    -- the triangle inequality
    have hu : MemLp u 2 (volume.restrict S) := h.memLp
    have hsq : ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict S) →
        √(⨍ x in S, f x ^ 2) = (eLpNorm f 2 (volume.restrict S)).toReal / l := by
      intro f hf
      rw [setAverage_eq, hv, smul_eq_mul, inv_mul_eq_div, Real.sqrt_div' _ (sq_nonneg l),
        Real.sqrt_sq hl.le, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
      norm_num
    have hc : ∀ c : ℝ, MemLp (fun _ : Plane => c) 2 (volume.restrict S) := fun c =>
      memLp_const c
    have hd : MemLp (fun x => u x - m) 2 (volume.restrict S) := hu.sub (hc m)
    have htri : √(⨍ x in S, u x ^ 2) ≤ √(⨍ x in S, (u x - m) ^ 2) + |m| := by
      have hmn : (eLpNorm (fun _ : Plane => m) 2 (volume.restrict S)).toReal / l = |m| := by
        rw [← hsq _ (hc m), setAverage_eq, setIntegral_const, smul_smul,
          inv_mul_cancel₀ (by rw [hv]; positivity), one_smul, Real.sqrt_sq_eq_abs]
      rw [hsq u hu, hsq _ hd, ← hmn, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      rw [← ENNReal.toReal_add hd.eLpNorm_ne_top (hc m).eLpNorm_ne_top]
      refine ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨hd.eLpNorm_ne_top, (hc m).eLpNorm_ne_top⟩) ?_
      have e : u = (fun x => u x - m) + fun _ => m := by
        funext x
        simp
      conv_lhs => rw [e]
      exact eLpNorm_add_le (by norm_num)
    refine htri.trans ((add_le_add h1 hmb).trans (le_of_eq ?_))
    ring

end PlanarASD

end
