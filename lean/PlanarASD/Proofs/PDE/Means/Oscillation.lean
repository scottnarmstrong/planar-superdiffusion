module

public import PlanarASD.Proofs.PDE.Means.Partition
public import PlanarASD.Proofs.PDE.Means.H1Slices

/-! The test fields of the multiscale Poincaré inequality: the mean
of `u` over one of the nine squares of generation one differs from its mean over the square by a
pairing of the gradient with a piecewise linear field, hence by the means of the gradient on all
scales. This replaces the Fourier series of the proof of Lemma 5.5. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

variable {α β l : ℝ}

/-- The `L²` norm of the means of `g` on the squares of generation `j`. -/
noncomputable def scl (α β l : ℝ) (j : ℕ) (g : ℝ × ℝ → ℝ) : ℝ := nrm α β l (cm α β l j g)

lemma scl_nonneg (j : ℕ) (g : ℝ × ℝ → ℝ) : 0 ≤ scl α β l j g := nrm_nonneg _

lemma scl_le (hl : 0 < l) (j : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (box α β l))) : scl α β l j g ≤ nrm α β l g :=
  nrm_cm_le hl hg

/-- The integral of the absolute value is bounded by the side times the `L²` norm. -/
lemma setIntegral_abs_le (hl : 0 ≤ l) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (box α β l))) :
    ∫ q in box α β l, |f q| ≤ l * nrm α β l f := by
  have hfin : volume (box α β l) ≠ ∞ := by
    rw [volume_box]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hfa : MemLp (fun q => |f q|) 2 (volume.restrict (box α β l)) := by
    simpa [Real.norm_eq_abs] using hf.norm
  have h := sq_setIntegral_le hfin hfa
  simp only [sq_abs] at h
  rw [measureReal_box hl] at h
  have h0 : 0 ≤ ∫ q in box α β l, |f q| := integral_nonneg fun q => abs_nonneg _
  have h1 : 0 ≤ ∫ q in box α β l, f q ^ 2 := integral_nonneg fun q => sq_nonneg _
  refine (sq_le_sq₀ h0 (mul_nonneg hl (nrm_nonneg _))).1 ?_
  rwa [mul_pow, nrm, Real.sq_sqrt h1]

lemma summable_inv3_scl (hl : 0 < l) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (box α β l))) :
    Summable fun j : ℕ => (3 : ℝ)⁻¹ ^ j * scl α β l j g := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (scl_nonneg _ _))
    (fun j => mul_le_mul_of_nonneg_left (scl_le hl j hg) (by positivity)) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

/-- Pairing with a field of small oscillation on the squares: only the means of `g` count. -/
theorem abs_setIntegral_mul_le (hl : 0 < l) {H g : ℝ × ℝ → ℝ} (hHm : Measurable H) {M : ℝ}
    (hM : 0 ≤ M) (hHb : ∀ q ∈ box α β l, |H q| ≤ M)
    (hosc : ∀ j : ℕ, 1 ≤ j → ∀ k : Idx j, ∀ x ∈ qcell α β l j k, ∀ y ∈ qcell α β l j k,
      |H x - H y| ≤ M * (3 : ℝ)⁻¹ ^ j)
    (hg : MemLp g 2 (volume.restrict (box α β l))) :
    |∫ q in box α β l, H q * g q| ≤
      6 * M * l * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j g := by
  set μ := volume.restrict (box α β l) with hμ
  have hHmem : MemLp H ∞ μ :=
    memLp_top_of_bound hHm.aestronglyMeasurable M
      ((ae_restrict_mem (measurableSet_box _ _ _)).mono fun q hq => hHb q hq)
  have hH2 : MemLp H 2 μ := hHmem.mono_exponent (by simp)
  have hHi : IntegrableOn H (box α β l) := hHmem.integrable (by simp)
  have hgi : Integrable g μ := hg.integrable (by norm_num)
  have hmem : ∀ (j : ℕ) (f : ℝ × ℝ → ℝ), MemLp (cm α β l j f) 2 μ := fun j f =>
    memLp_cm α β l j f μ 2
  have hint : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
      Integrable (fun q => f₁ q * f₂ q) μ := fun h1 h2 => h1.integrable_mul h2
  have hself : ∀ j : ℕ, ∫ q in box α β l, cm α β l j H q * g q =
      ∫ q in box α β l, cm α β l j H q * cm α β l j g q := by
    intro j
    refine setIntegral_mul_cm hl (fun k => ⟨_, fun q hq => cm_of_mem hl.le H hq⟩)
      (hint (hmem j H) hg) (hint (hmem j H) (hmem j g))
  have hconst : ∀ (j : ℕ) (k : Idx (j + 1)), ∃ c : ℝ, ∀ q ∈ qcell α β l (j + 1) k,
      cm α β l j H q = c := by
    intro j k
    obtain ⟨K, hK⟩ := exists_qcell_subset (α := α) (β := β) hl.le j k
    exact ⟨_, fun q hq => cm_of_mem hl.le H (hK hq)⟩
  have hclose : ∀ j : ℕ, 1 ≤ j → ∀ᵐ q ∂μ, |cm α β l j H q - H q| ≤ M * (3 : ℝ)⁻¹ ^ j := by
    intro j hj
    have h1 : ∀ᵐ q ∂μ, q ∈ box α β l := ae_restrict_mem (measurableSet_box _ _ _)
    have h2 : ∀ᵐ q ∂μ, (q ∈ (⋃ k, qcell α β l j k)) = (q ∈ box α β l) :=
      ae_restrict_of_ae (ae_eq_iUnion_qcell (j := j) hl.le)
    filter_upwards [h1, h2] with q hq hq'
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hq' ▸ hq : q ∈ ⋃ k, qcell α β l j k)
    rw [cm_of_mem hl.le H hk]
    exact abs_setAverage_sub_le hl (hHi.mono_set (qcell_subset hl.le k))
      (fun x hx => hosc j hj k x hx q hk)
  have hcmb : ∀ j : ℕ, ∀ᵐ q ∂μ, |cm α β l j H q| ≤ M := by
    intro j
    have h1 : ∀ᵐ q ∂μ, q ∈ box α β l := ae_restrict_mem (measurableSet_box _ _ _)
    have h2 : ∀ᵐ q ∂μ, (q ∈ (⋃ k, qcell α β l j k)) = (q ∈ box α β l) :=
      ae_restrict_of_ae (ae_eq_iUnion_qcell (j := j) hl.le)
    filter_upwards [h1, h2] with q hq hq'
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hq' ▸ hq : q ∈ ⋃ k, qcell α β l j k)
    have hv : 0 < (l / 3 ^ j) ^ 2 := by positivity
    have hfin : volume (qcell α β l j k) < ∞ := by
      rw [volume_qcell]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hb : ‖∫ y in qcell α β l j k, H y‖ ≤ M * volume.real (qcell α β l j k) :=
      norm_setIntegral_le_of_norm_le_const (μ := volume) hfin
        (fun x hx => by simpa using hHb x (qcell_subset hl.le k hx))
    rw [measureReal_qcell hl.le, Real.norm_eq_abs] at hb
    rw [cm_of_mem hl.le H hk, setAverage_eq, measureReal_qcell hl.le, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hv), inv_mul_le_iff₀ hv, mul_comm ((l / 3 ^ j) ^ 2)]
    exact hb
  -- the difference of two consecutive means
  have hdiff : ∀ j : ℕ, ∀ᵐ q ∂μ,
      |cm α β l (j + 1) H q - cm α β l j H q| ≤ 6 * M * (3 : ℝ)⁻¹ ^ (j + 1) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · filter_upwards [hcmb 1, hcmb 0] with q h1 h2
      rw [abs_le] at h1 h2 ⊢
      simp only [zero_add, pow_one]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · filter_upwards [hclose (j + 1) (by omega), hclose j hj] with q h1 h2
      have e : (3 : ℝ)⁻¹ ^ j = 3 * (3 : ℝ)⁻¹ ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [e] at h2
      have h0 : 0 ≤ M * (3 : ℝ)⁻¹ ^ (j + 1) := by positivity
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- one term of the telescoping sum
  have hterm : ∀ (f : ℝ × ℝ → ℝ) (c : ℝ), 0 ≤ c → MemLp f 2 μ → ∀ j : ℕ,
      (∀ᵐ q ∂μ, |f q| ≤ c) →
      |∫ q in box α β l, f q * cm α β l j g q| ≤ c * (l * scl α β l j g) := by
    intro f c hc hf j hfb
    have h1 : |∫ q in box α β l, f q * cm α β l j g q| ≤
        ∫ q in box α β l, c * |cm α β l j g q| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        (((hmem j g).integrable (by norm_num)).abs.const_mul c) ?_
      filter_upwards [hfb] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_abs_le hl.le (hmem j g)) hc)
  have hsum : ∀ J : ℕ, |∫ q in box α β l, cm α β l J H q * g q| ≤
      ∑ j ∈ Finset.range (J + 1), 6 * M * l * ((3 : ℝ)⁻¹ ^ j * scl α β l j g) := by
    intro J
    induction J with
    | zero =>
      rw [hself 0, Finset.sum_range_one, pow_zero, one_mul]
      refine (hterm _ M hM (hmem 0 H) 0 (hcmb 0)).trans ?_
      have h0 := mul_nonneg (mul_nonneg hM hl.le) (scl_nonneg (α := α) (β := β) (l := l) 0 g)
      nlinarith
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have e : ∫ q in box α β l, cm α β l (J + 1) H q * g q =
          (∫ q in box α β l, cm α β l J H q * g q) +
            ∫ q in box α β l,
              (cm α β l (J + 1) H - cm α β l J H) q * cm α β l (J + 1) g q := by
        have a : ∫ q in box α β l, cm α β l J H q * g q =
            ∫ q in box α β l, cm α β l J H q * cm α β l (J + 1) g q :=
          setIntegral_mul_cm hl (hconst J) (hint (hmem J H) hg)
            (hint (hmem J H) (hmem (J + 1) g))
        rw [hself (J + 1), a, ← integral_add (hint (hmem J H) (hmem (J + 1) g))
          (hint ((hmem (J + 1) H).sub (hmem J H)) (hmem (J + 1) g))]
        exact integral_congr_ae (Eventually.of_forall fun q => by
          simp only [Pi.sub_apply]; ring)
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ih ?_)
      refine (hterm _ (6 * M * (3 : ℝ)⁻¹ ^ (J + 1)) (by positivity)
        ((hmem (J + 1) H).sub (hmem J H)) (J + 1) (hdiff J)).trans (le_of_eq ?_)
      ring
  have hs := (summable_inv3_scl hl hg).mul_left (6 * M * l)
  have hle : ∀ J : ℕ, |∫ q in box α β l, cm α β l J H q * g q| ≤
      6 * M * l * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j g := by
    intro J
    refine (hsum J).trans ?_
    rw [← tsum_mul_left]
    exact hs.sum_le_tsum _ fun j _ =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (scl_nonneg _ _))
  have hlim : Tendsto (fun J => ∫ q in box α β l, cm α β l J H q * g q) atTop
      (nhds (∫ q in box α β l, H q * g q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun J : ℕ => M * (3 : ℝ)⁻¹ ^ J * ∫ q in box α β l, |g q|) atTop
        (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).const_mul M).mul_const (∫ q in box α β l, |g q|)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun J => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with J hJ
    rw [← integral_sub (hint (hmem J H) hg) (hint hH2 hg), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.abs.const_mul _) ?_
    filter_upwards [hclose J hJ] with q hq
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  exact le_of_tendsto' hlim.abs hle

/-! ### The piecewise linear weight -/

/-- The primitive of `3 · 1_{r-th third} - 1` in the unit variable. -/
noncomputable def wgt (α l : ℝ) (r : Fin 3) (t : ℝ) : ℝ :=
  3 * max 0 (min ((t - α) / l - (r : ℕ) / 3) (1 / 3)) - (t - α) / l

lemma continuous_wgt (α l : ℝ) (r : Fin 3) : Continuous (wgt α l r) := by
  unfold wgt
  fun_prop

lemma abs_wgt_le (hl : 0 < l) (r : Fin 3) {t : ℝ} (ht : t ∈ Ioo α (α + l)) :
    |wgt α l r t| ≤ 1 := by
  have h0 : 0 ≤ (t - α) / l := div_nonneg (by linarith [ht.1]) hl.le
  have h1 : (t - α) / l ≤ 1 := (div_le_one hl).2 (by linarith [ht.2])
  have h2 : 0 ≤ max 0 (min ((t - α) / l - (r : ℕ) / 3) (1 / 3)) := le_max_left _ _
  have h3 : max 0 (min ((t - α) / l - (r : ℕ) / 3) (1 / 3)) ≤ 1 / 3 :=
    max_le (by norm_num) (min_le_right _ _)
  unfold wgt
  rw [abs_le]
  constructor <;> linarith

lemma abs_wgt_sub_le (hl : 0 < l) (r : Fin 3) (s t : ℝ) :
    |wgt α l r s - wgt α l r t| ≤ 4 * (|s - t| / l) := by
  have hd : |(s - α) / l - (t - α) / l| = |s - t| / l := by
    rw [div_sub_div_same, abs_div, abs_of_pos hl]
    congr 2
    ring
  have hm : |max 0 (min ((s - α) / l - (r : ℕ) / 3) (1 / 3)) -
      max 0 (min ((t - α) / l - (r : ℕ) / 3) (1 / 3))| ≤ |s - t| / l := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, sub_sub_sub_cancel_right, hd]
    exact max_le le_rfl (div_nonneg (abs_nonneg _) hl.le)
  unfold wgt
  rw [abs_le] at hm ⊢
  have hd' := abs_le.1 hd.le
  constructor <;> linarith [hm.1, hm.2, hd'.1, hd'.2]

/-- The third of index `r` of the interval `(α, α + l)`. -/
def third (α l : ℝ) (r : Fin 3) : Set ℝ := Ioo (α + l / 3 * (r : ℕ)) (α + l / 3 * (r : ℕ) + l / 3)

lemma third_subset (hl : 0 ≤ l) (r : Fin 3) : third α l r ⊆ Ioo α (α + l) := by
  have := Ioo_mul_subset (a := α) (j := 1) hl (Fin.cast (by norm_num) r)
  simpa [third, pow_one] using this

/-- The difference of the mean over a third and the mean over the whole interval. -/
theorem LineAC.mean_third (hl : 0 < l) (r : Fin 3) {f g : ℝ → ℝ} (h : LineAC α (α + l) f g)
    (hf : IntegrableOn f (Ioo α (α + l))) :
    (3 / l) * (∫ x in third α l r, f x) - (1 / l) * (∫ x in Ioo α (α + l), f x) =
      -∫ t in Ioo α (α + l), wgt α l r t * g t := by
  set w : ℝ → ℝ := fun x => (third α l r).indicator (fun _ => 3 / l) x - 1 / l with hw
  have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
  have hr2 : ((r : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ r.2
  have hlr0 : 0 ≤ l / 3 * (r : ℕ) := mul_nonneg (by positivity) hr0
  have hlr2 : l / 3 * (r : ℕ) ≤ l / 3 * 2 := mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hind : IntegrableOn ((third α l r).indicator fun _ => 3 / l) (Ioo α (α + l)) :=
    (integrable_const _).indicator measurableSet_Ioo
  have hwi : IntegrableOn w (Ioo α (α + l)) := hind.sub (integrable_const _)
  have hlen : volume.real (Ioo α (α + l)) = l := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hlen3 : volume.real (third α l r) = l / 3 := by
    rw [third, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hw0 : ∫ x in Ioo α (α + l), w x = 0 := by
    rw [hw, integral_sub hind (integrable_const _), setIntegral_indicator
      (show MeasurableSet (third α l r) from measurableSet_Ioo),
      inter_eq_self_of_subset_right (third_subset hl.le r), setIntegral_const, setIntegral_const,
      hlen, hlen3]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hprim : ∀ t ∈ Ioo α (α + l), ∫ s in α..t, w s = wgt α l r t := by
    intro t ht
    have hi1 : IntegrableOn ((third α l r).indicator fun _ => 3 / l) (Ioc α t) :=
      (integrable_const _).indicator measurableSet_Ioo
    rw [intervalIntegral.integral_of_le ht.1.le, hw,
      integral_sub hi1 (integrable_const _),
      setIntegral_indicator (show MeasurableSet (third α l r) from measurableSet_Ioo),
      setIntegral_const, setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le]
    have hset : volume.real (Ioc α t ∩ third α l r) =
        max 0 (min (t - α - l / 3 * (r : ℕ)) (l / 3)) := by
      have e : Ioc α t ∩ third α l r =ᵐ[volume]
          Ioo (α + l / 3 * (r : ℕ)) (min t (α + l / 3 * (r : ℕ) + l / 3)) := by
        have e1 : Ioc α t ∩ third α l r =ᵐ[volume] (Ioo α t ∩ third α l r : Set ℝ) :=
          Ioo_ae_eq_Ioc.symm.inter (ae_eq_refl _)
        refine e1.trans (Filter.EventuallyEq.of_eq ?_)
        rw [third, Ioo_inter_Ioo, max_eq_right (by linarith)]
      rw [measureReal_congr e, Real.volume_real_Ioo, max_comm]
      congr 1
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    rw [hset]
    simp only [smul_eq_mul, wgt]
    have hscale : max 0 (min (t - α - l / 3 * (r : ℕ)) (l / 3)) =
        l * max 0 (min ((t - α) / l - (r : ℕ) / 3) (1 / 3)) := by
      rw [mul_max_of_nonneg _ _ hl.le, mul_zero, mul_min_of_nonneg _ _ hl.le]
      congr 2
      · field_simp
      · ring
    rw [hscale]
    field_simp
  have ibp := h.integral_mul (by linarith) hwi hw0
  have hL : ∫ x in Ioo α (α + l), w x * f x =
      (3 / l) * (∫ x in third α l r, f x) - (1 / l) * (∫ x in Ioo α (α + l), f x) := by
    have e : (fun x => w x * f x) =
        fun x => (third α l r).indicator (fun x => 3 / l * f x) x - 1 / l * f x := by
      funext x
      by_cases hx : x ∈ third α l r <;> simp [hw, hx, sub_mul]
    have hi : IntegrableOn ((third α l r).indicator fun x => 3 / l * f x) (Ioo α (α + l)) :=
      (hf.const_mul (3 / l)).indicator measurableSet_Ioo
    rw [e, integral_sub hi (hf.const_mul (1 / l)),
      setIntegral_indicator (show MeasurableSet (third α l r) from measurableSet_Ioo),
      inter_eq_self_of_subset_right (third_subset hl.le r), integral_const_mul,
      integral_const_mul]
  rw [← hL, ibp]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [hprim t ht]

end PlanarASD.Means

end
