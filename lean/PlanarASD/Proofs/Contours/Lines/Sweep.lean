module

public import PlanarASD.Proofs.PDE.Means.LineHolder

/-! The measure of the levels which are swept out along many lines, for (9.15) in the proof of
Proposition 9.2. A level `t` which is attained, for all `y` in an interval of length `h`, on one of
the short intervals `I_j × {y}` that lie in `G`, costs: `h |T| ≤ ∫ Σ_j |u(I_j × {y})| dy`, and the
sum is bounded by Lemma 9.3 (ii) and the area of `G`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.CurveLines

variable {f : ℝ → ℝ → ℝ} {G : Set (ℝ × ℝ)} {α β L ℓ s C : ℝ} {n : ℕ} {I₀ : Set ℝ}

/-- The `j`-th of the short intervals. -/
@[expose] def piece (α ℓ : ℝ) (j : ℕ) : Set ℝ := Icc (α + j * ℓ) (α + (j + 1) * ℓ)

/-- The pairs `(y, t)` such that `t` is attained on the piece `j` at the height `y`, and this piece
lies in `G`. -/
@[expose] def hit (f : ℝ → ℝ → ℝ) (G : Set (ℝ × ℝ)) (α β L ℓ : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc β (β + L) ∧ (∀ x ∈ piece α ℓ j, (x, q.1) ∈ G) ∧
    ∃ x ∈ piece α ℓ j, f x q.1 = q.2}

lemma piece_subset (hℓ : 0 ≤ ℓ) (hn : (n : ℝ) * ℓ = L) {j : ℕ} (hj : j < n) :
    piece α ℓ j ⊆ Icc α (α + L) := by
  refine Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hℓ)) ?_
  refine add_le_add_right ?_ α
  rw [← hn]
  refine mul_le_mul_of_nonneg_right ?_ hℓ
  exact_mod_cast hj

lemma isCompact_hit (hℓ : 0 ≤ ℓ) (hn : (n : ℝ) * ℓ = L) {j : ℕ} (hj : j < n) (hG : IsClosed G)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Icc α (α + L) ×ˢ Icc β (β + L))) :
    IsCompact (hit f G α β L ℓ j) := by
  set D : Set (ℝ × ℝ) := piece α ℓ j ×ˢ Icc β (β + L) with hD
  have hDc : IsCompact D := by
    unfold piece at hD
    exact hD ▸ isCompact_Icc.prod isCompact_Icc
  have hfD : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) D :=
    hf.mono (Set.prod_mono (piece_subset hℓ hn hj) Subset.rfl)
  set W : Set (ℝ × ℝ) := D ∩ {p | ∀ x ∈ piece α ℓ j, (x, p.2) ∈ G} with hW
  have hWc : IsCompact W := by
    refine hDc.inter_right ?_
    have e : {p : ℝ × ℝ | ∀ x ∈ piece α ℓ j, (x, p.2) ∈ G} =
        ⋂ x ∈ piece α ℓ j, (fun p : ℝ × ℝ => (x, p.2)) ⁻¹' G := by
      ext p
      simp
    rw [e]
    exact isClosed_biInter fun x _ => hG.preimage (continuous_const.prodMk continuous_snd)
  have e : hit f G α β L ℓ j = (fun p : ℝ × ℝ => (p.2, f p.1 p.2)) '' W := by
    ext ⟨y, t⟩
    constructor
    · rintro ⟨hy, hGy, x, hx, hxt⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, hGy⟩, Prod.ext rfl hxt⟩
    · rintro ⟨⟨x, y'⟩, ⟨⟨hx, hy⟩, hGy⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      exact ⟨hy, hGy, x, hx, h2⟩
  rw [e]
  exact hWc.image_of_continuousOn
    (continuousOn_snd.prodMk (hfD.mono inter_subset_left))

/-- The levels swept out along lines. -/
theorem volume_swept_le (hℓ : 0 < ℓ) (hn : (n : ℝ) * ℓ = L) (hG : IsClosed G)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Icc α (α + L) ×ˢ Icc β (β + L)))
    (hI₀ : Icc α (α + L) ⊆ I₀)
    (hosc : ∀ y ∈ Icc β (β + L), ∀ c d : ℝ, c < d → Icc c d ⊆ Icc α (α + L) →
      ∀ x ∈ Icc c d, ∀ x' ∈ Icc c d, ENNReal.ofReal (|f x y - f x' y| ^ 2) ≤
        ENNReal.ofReal (C * (d - c) ^ (2 * s - 1)) * lineSeminormSq s (Icc c d) (f · y))
    (hF : AEMeasurable (fun y => lineSeminormSq s I₀ (f · y)) (volume.restrict (Icc β (β + L))))
    {h : ℝ} (T : Set ℝ)
    (hT : ∀ t ∈ T, ∃ c, Icc c (c + h) ⊆ Icc β (β + L) ∧
      ∀ y ∈ Icc c (c + h), ∃ j < n, (y, t) ∈ hit f G α β L ℓ j) :
    ENNReal.ofReal h * volume T ≤
      ENNReal.ofReal (C * ℓ ^ (2 * s - 1)) ^ (1 / 2 : ℝ) *
        (volume G / ENNReal.ofReal ℓ) ^ (1 / 2 : ℝ) *
        (∫⁻ y in Icc β (β + L), lineSeminormSq s I₀ (f · y)) ^ (1 / 2 : ℝ) := by
  classical
  set ν := volume.restrict (Icc β (β + L)) with hν
  have hm : ∀ j ∈ Finset.range n, MeasurableSet (hit f G α β L ℓ j) := fun j hj =>
    (isCompact_hit hℓ.le hn (Finset.mem_range.1 hj) hG hf).measurableSet
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ∑ j ∈ Finset.range n, (hit f G α β L ℓ j).indicator 1 q with hΦ
  have hΦm : Measurable Φ :=
    Finset.measurable_sum _ fun j hj => measurable_one.indicator (hm j hj)
  -- every level in `T` is counted on an interval of length `h`
  have low : ∀ t ∈ T, ENNReal.ofReal h ≤ ∫⁻ y, Φ (y, t) := by
    intro t ht
    obtain ⟨c, _, hc⟩ := hT t ht
    calc ENNReal.ofReal h = volume (Icc c (c + h)) := by
          rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ∫⁻ y, (Icc c (c + h)).indicator 1 y := (lintegral_indicator_one measurableSet_Icc).symm
      _ ≤ ∫⁻ y, Φ (y, t) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Icc c (c + h)
          · obtain ⟨j, hj, hq⟩ := hc y hy
            rw [indicator_of_mem hy]
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
              (Finset.mem_range.2 hj))
            rw [indicator_of_mem hq]
            exact le_rfl
          · rw [indicator_of_notMem hy]
            exact zero_le
  set Ψ : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, Φ (y, t) with hΨ
  have hΨm : Measurable Ψ := hΦm.lintegral_prod_left'
  have cheb : ENNReal.ofReal h * volume T ≤ ∫⁻ t, Ψ t := by
    refine le_trans (mul_le_mul_right (measure_mono fun t ht => ?_) _)
      (mul_meas_ge_le_lintegral hΨm (ENNReal.ofReal h))
    exact low t ht
  have swap : ∫⁻ t, Ψ t = ∫⁻ y, ∫⁻ t, Φ (y, t) :=
    lintegral_lintegral_swap (f := fun t y => Φ (y, t))
      (hΦm.comp measurable_swap).aemeasurable
  -- the sum at one height
  set J : ℝ → Finset ℕ := fun y =>
    (Finset.range n).filter fun j => ∀ x ∈ piece α ℓ j, (x, y) ∈ G with hJ
  set F : ℝ → ℝ≥0∞ := fun y => lineSeminormSq s I₀ (f · y) with hFd
  set K : ℝ≥0∞ := ENNReal.ofReal (C * ℓ ^ (2 * s - 1)) ^ (1 / 2 : ℝ) with hK
  set cnt : ℝ → ℝ≥0∞ := fun y => ((J y).card : ℝ≥0∞) with hcnt
  have line : ∀ y ∈ Icc β (β + L),
      ∫⁻ t, Φ (y, t) ≤ K * (cnt y ^ (1 / 2 : ℝ) * F y ^ (1 / 2 : ℝ)) := by
    intro y hy
    set N : ℕ → ℝ≥0∞ := fun j => lineSeminormSq s (piece α ℓ j) (f · y) with hN
    have one : ∀ j ∈ Finset.range n, ∫⁻ t, (hit f G α β L ℓ j).indicator 1 (y, t) ≤
        if j ∈ J y then K * N j ^ (1 / 2 : ℝ) else 0 := by
      intro j hj
      have hjn := Finset.mem_range.1 hj
      set V : Set ℝ := (f · y) '' piece α ℓ j with hV
      have hsub : ∀ t, (y, t) ∈ hit f G α β L ℓ j → t ∈ V ∧ j ∈ J y := by
        rintro t ⟨-, hGy, x, hx, hxt⟩
        exact ⟨⟨x, hx, hxt⟩, Finset.mem_filter.2 ⟨hj, hGy⟩⟩
      split_ifs with hjJ
      swap
      · refine (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t => ?_)).le
        exact indicator_of_notMem (fun h => hjJ (hsub t h).2) _
      have hle : ∫⁻ t, (hit f G α β L ℓ j).indicator 1 (y, t) ≤ volume V := by
        refine le_trans (lintegral_mono fun t => ?_)
          (lintegral_indicator_one_le V)
        by_cases ht : (y, t) ∈ hit f G α β L ℓ j
        · rw [indicator_of_mem ht, indicator_of_mem (hsub t ht).1]
          exact le_rfl
        · rw [indicator_of_notMem ht]
          exact zero_le
      refine hle.trans ((Real.volume_le_diam V).trans (Metric.ediam_le fun a ha b hb => ?_))
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨x', hx', rfl⟩ := hb
      have hlt : α + j * ℓ < α + (j + 1) * ℓ := by
        refine add_lt_add_right ?_ α
        exact mul_lt_mul_of_pos_right (lt_add_one _) hℓ
      have h1 := hosc y hy _ _ hlt (piece_subset hℓ.le hn hjn) x hx x' hx'
      rw [show α + (j + 1) * ℓ - (α + j * ℓ) = ℓ by ring] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
      refine le_trans (le_of_eq ?_) h2
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
    have m1 : ∀ j ∈ Finset.range n,
        Measurable fun t => (hit f G α β L ℓ j).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, t) :=
      fun j hj => (measurable_one.indicator (hm j hj)).comp measurable_prodMk_left
    have hsum : ∫⁻ t, Φ (y, t) ≤ ∑ j ∈ J y, K * N j ^ (1 / 2 : ℝ) := by
      simp only [hΦ]
      rw [lintegral_finsetSum _ m1]
      refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    have hN2 : ∑ j ∈ J y, N j ≤ F y := by
      have e : ∀ j, N j = lineSeminormSq s (Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) (f · y) := by
        intro j
        simp only [hN, piece, lineSeminormSq, restrict_Ioo_eq_restrict_Icc]
      simp only [e]
      refine Means.sum_lineSeminormSq_le (S := I₀) _ (fun j _ => measurableSet_Ioo) ?_ ?_
      · intro i _ j _ hij
        have key : ∀ i j : ℕ, i < j → Disjoint (Ioo (α + i * ℓ) (α + (i + 1) * ℓ))
            (Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) := by
          intro i j hij
          refine disjoint_left.2 fun x hx hx' => ?_
          have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
          have h2 := mul_le_mul_of_nonneg_right h1 hℓ.le
          linarith [hx.2, hx'.1]
        rcases lt_or_gt_of_ne hij with h | h
        · exact key _ _ h
        · exact (key _ _ h).symm
      · intro j hj
        have hjn := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        exact Ioo_subset_Icc_self.trans ((piece_subset hℓ.le hn hjn).trans hI₀)
    refine hsum.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ K
    have hh := ENNReal.inner_le_Lp_mul_Lq (J y) (fun _ => (1 : ℝ≥0∞))
      (fun j => N j ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
    have e1 : ∀ j, (N j ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = N j := by
      intro j
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, e1] at hh
    exact hh.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hN2 (by norm_num)) _)
  -- the area of `G`
  have hcntm : AEMeasurable cnt ν := by
    have e : cnt = fun y => ∑ j ∈ Finset.range n,
        {y : ℝ | ∀ x ∈ piece α ℓ j, (x, y) ∈ G}.indicator 1 y := by
      funext y
      simp only [hcnt, hJ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp
    rw [e]
    refine (Finset.measurable_sum _ fun j _ => measurable_one.indicator ?_).aemeasurable
    have e2 : {y : ℝ | ∀ x ∈ piece α ℓ j, (x, y) ∈ G} =
        ⋂ x ∈ piece α ℓ j, (fun y => (x, y)) ⁻¹' G := by
      ext y
      simp
    rw [e2]
    exact (isClosed_biInter fun x _ =>
      hG.preimage (continuous_const.prodMk continuous_id)).measurableSet
  have area : ∫⁻ y, cnt y ∂ν ≤ volume G / ENNReal.ofReal ℓ := by
    have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hℓ0) (Or.inl ENNReal.ofReal_ne_top),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hG.measurableSet]
    refine lintegral_mono fun y => ?_
    have hd : ((J y : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun j : ℕ => Ioo (α + j * ℓ) (α + (j + 1) * ℓ) := by
      intro i _ j _ hij
      have key : ∀ i j : ℕ, i < j → Disjoint (Ioo (α + i * ℓ) (α + (i + 1) * ℓ))
          (Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) := by
        intro i j hij
        refine disjoint_left.2 fun x hx hx' => ?_
        have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        have h2 := mul_le_mul_of_nonneg_right h1 hℓ.le
        linarith [hx.2, hx'.1]
      rcases lt_or_gt_of_ne hij with h | h
      · exact key _ _ h
      · exact (key _ _ h).symm
    calc cnt y * ENNReal.ofReal ℓ
        = ∑ j ∈ J y, volume (Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) := by
          have e : ∀ j : ℕ, volume (Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) = ENNReal.ofReal ℓ := by
            intro j
            rw [Real.volume_Ioo]
            congr 1
            ring
          simp only [e, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = volume (⋃ j ∈ J y, Ioo (α + j * ℓ) (α + (j + 1) * ℓ)) :=
          (measure_biUnion_finset hd fun _ _ => measurableSet_Ioo).symm
      _ ≤ volume ((fun x => (x, y)) ⁻¹' G) := by
          refine measure_mono (iUnion₂_subset fun j hj x hx => ?_)
          exact (Finset.mem_filter.1 hj).2 x (Ioo_subset_Icc_self hx)
  have last : ∫⁻ y, ∫⁻ t, Φ (y, t) = ∫⁻ y, ∫⁻ t, Φ (y, t) ∂volume ∂ν := by
    refine (setLIntegral_eq_of_support_subset fun y hy => ?_).symm
    by_contra h
    refine hy (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t => ?_))
    refine Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hq => h hq.1) _
  have holder : ∫⁻ y, cnt y ^ (1 / 2 : ℝ) * F y ^ (1 / 2 : ℝ) ∂ν ≤
      (∫⁻ y, cnt y ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, F y ∂ν) ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (f := fun y => cnt y ^ (1 / 2 : ℝ)) (g := fun y => F y ^ (1 / 2 : ℝ))
      (hcntm.pow_const _) (hF.pow_const _)
    have e1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
      intro a
      rw [← ENNReal.rpow_mul]
      norm_num
    simpa only [Pi.mul_apply, e1] using hh
  calc ENNReal.ofReal h * volume T ≤ ∫⁻ y, ∫⁻ t, Φ (y, t) ∂volume ∂ν :=
        (cheb.trans swap.le).trans last.le
    _ ≤ ∫⁻ y, K * (cnt y ^ (1 / 2 : ℝ) * F y ^ (1 / 2 : ℝ)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy using line y hy
    _ = K * ∫⁻ y, cnt y ^ (1 / 2 : ℝ) * F y ^ (1 / 2 : ℝ) ∂ν := by
        refine lintegral_const_mul' _ _ ?_
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    _ ≤ K * ((volume G / ENNReal.ofReal ℓ) ^ (1 / 2 : ℝ) * (∫⁻ y, F y ∂ν) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (holder.trans (mul_le_mul_left
          (ENNReal.rpow_le_rpow area (by norm_num)) _)) K
    _ = _ := (mul_assoc _ _ _).symm

end PlanarASD.CurveLines

end
