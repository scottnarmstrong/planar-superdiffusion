module

public import PlanarASD.Defs.Sites
public import PlanarASD.Proofs.Insertion.Disk.Curves
import PlanarASD.Proofs.Insertion.NewLaw.Events
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # The function in the disk before and after the shift

For `OneDisk`: the three events before the shift (proof of Lemma 10.7) as a set of functions, the
smooth function `g` in the coordinates of the pattern, and "the field after the shift". All of
this is deterministic. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.OneDisk

variable {c₁ γ α κ r : ℝ}

theorem zoom_centre (γ : ℝ) (f : C(Plane, ℝ)) (x : Plane) :
    zoom γ 0 (1 / 27) f x = (1 / 27 : ℝ) ^ (-γ) * f ((1 / 27 : ℝ) • x) := by
  change (1 / 27 : ℝ) ^ (-γ) * f (0 + (1 / 27 : ℝ) • x) = _
  rw [zero_add]

theorem norm_le_of_mem {x : Plane} {l : ℝ} (hx : x ∈ closedSquare 0 l) : ‖x‖ ≤ l := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by linarith [h0.1, h0.2], ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

/-- `𝒫_r` depends only on the values in `[-1,1]²`, §10.5. -/
theorem patternSet_congr {f f' : C(Plane, ℝ)} (h : ∀ x ∈ closedSquare 0 2, f x = f' x)
    (hf : f ∈ patternSet c₁ γ α r) : f' ∈ patternSet c₁ γ α r := by
  have e1 : ∀ t : ℝ, closedSquare 0 2 ∩ {y | t < f y} = closedSquare 0 2 ∩ {y | t < f' y} :=
    fun t => by
      ext x
      exact and_congr_right fun hx => by simp only [mem_ofPred_eq, h x hx]
  have e2 : ∀ t : ℝ, closedSquare 0 2 ∩ {y | f y < t} = closedSquare 0 2 ∩ {y | f' y < t} :=
    fun t => by
      ext x
      exact and_congr_right fun hx => by simp only [mem_ofPred_eq, h x hx]
  simp only [patternSet, mem_ofPred_eq, IsAccessible, e1, e2] at hf ⊢
  exact hf

/-- `𝒫_r^κ` depends only on the values in a disk. -/
theorem patternCore_congr (hκ : κ ≤ 1) {f f' : C(Plane, ℝ)}
    (h : ∀ x ∈ Metric.closedBall (0 : Plane) 2, f x = f' x) (hf : f ∈ patternCore c₁ γ α κ r) :
    f' ∈ patternCore c₁ γ α κ r := by
  have hb : ∀ e x : Plane, ‖e‖ = 1 → x ∈ Metric.closedBall e κ →
      x ∈ Metric.closedBall (0 : Plane) 2 := fun e x he hx => by
    rw [mem_closedBall_iff_norm] at hx
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (x - e) e
    rw [sub_add_cancel] at this
    linarith
  refine ⟨patternSet_congr (fun x hx => h x (mem_closedBall_zero_iff.2 (norm_le_of_mem hx))) hf.1,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [← h x (hb _ x norm_e₁ hx)]
    exact hf.2.1 x hx
  · rw [← h x (hb _ x (by rw [norm_neg, norm_e₁]) hx)]
    exact hf.2.2 x hx

theorem isOpen_patternCore (c₁ γ α κ r : ℝ) : IsOpen (patternCore c₁ γ α κ r) :=
  (NewLaw.isOpen_patternSet c₁ γ α r).inter
    ((ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall e₁ κ) isOpen_Ioi).inter
      (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall (-e₁) κ) isOpen_Iio))

/-- The first event, (10.12) in the proof of Lemma 10.7. -/
@[expose] def innerPattern (c₁ γ α κ r : ℝ) (g : C(Plane, ℝ)) : Set C(Plane, ℝ) :=
  {f | zoom γ 0 (1 / 27) (g + f) ∈ patternCore c₁ γ α κ r}

/-- `|f| ≤ t` in the part `{s ≤ |x| ≤ 2}` of the disk. -/
@[expose] def smallFrom (s t : ℝ) : Set C(Plane, ℝ) :=
  {f | ∀ x ∈ Metric.closedBall (0 : Plane) 2, s ≤ ‖x‖ → |f x| ≤ t}

theorem measurableSet_innerPattern (c₁ γ α κ r : ℝ) (g : C(Plane, ℝ)) :
    MeasurableSet (innerPattern c₁ γ α κ r g) :=
  ((isOpen_patternCore c₁ γ α κ r).preimage
    ((NewLaw.continuous_zoom γ 0 (1 / 27)).comp (continuous_const.add continuous_id))).measurableSet

theorem measurableSet_smallFrom (s t : ℝ) : MeasurableSet (smallFrom s t) := by
  refine IsClosed.measurableSet ?_
  simp only [smallFrom, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_eval_const x).abs continuous_const

/-- `ι^(-γ) g(ι ·)` is bounded in `C²([-3,3]²)`, proof of Lemma 10.7. -/
theorem zoom_smooth (hγ : γ ∈ Ioo (0 : ℝ) 1) {M M₁ : ℝ} (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    {g : C(Plane, ℝ)} (hg : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ M)
    (hs : HasSmoothBound M₁ g) :
    SmoothNear (closedSquare 0 6) (zoom γ 0 (1 / 27) g) ∧
      ∀ j ≤ 2, ∀ x ∈ closedSquare 0 6,
        ‖iteratedFDeriv ℝ j (zoom γ 0 (1 / 27) g) x‖ ≤ 27 * (M + M₁) := by
  obtain ⟨⟨U, hU, hKU, hgU⟩, hb⟩ := hs
  set A : Plane →L[ℝ] Plane := (1 / 27 : ℝ) • ContinuousLinearMap.id ℝ Plane with hA
  have hAx : ∀ x, A x = (1 / 27 : ℝ) • x := fun x => rfl
  have hAn : ‖A‖ ≤ 1 := by
    refine (norm_smul_le (1 / 27 : ℝ) (ContinuousLinearMap.id ℝ Plane)).trans ?_
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Plane)
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  have hV : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have hc : (0 : ℝ) ≤ (1 / 27 : ℝ) ^ (-γ) := by positivity
  have hc27 : (1 / 27 : ℝ) ^ (-γ) ≤ 27 := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    calc (27 : ℝ) ^ γ ≤ 27 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.2.le
      _ = 27 := Real.rpow_one _
  have hz : ⇑(zoom γ 0 (1 / 27) g) = fun x => (1 / 27 : ℝ) ^ (-γ) • (g ∘ A) x := by
    funext x
    rw [zoom_centre, smul_eq_mul, Function.comp_apply, hAx]
  have hgA : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ A) (A ⁻¹' U) :=
    hgU.comp A.contDiff.contDiffOn fun _ h => h
  have hin : ∀ x ∈ closedSquare 0 6, A x ∈ Metric.closedBall (0 : Plane) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, hAx, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_le_of_mem hx]
  refine ⟨⟨A ⁻¹' U, hV, fun x hx => hKU (hin x hx), ?_⟩, fun j hj x hx => ?_⟩
  · rw [hz]
    exact hgA.const_smul ((1 / 27 : ℝ) ^ (-γ))
  have hx1 := hin x hx
  have hxV : x ∈ A ⁻¹' U := hKU hx1
  have hat : ContDiffAt ℝ j (g ∘ A) x := (hgA.contDiffAt (hV.mem_nhds hxV)).of_le
    (by exact_mod_cast le_top)
  have h1 : iteratedFDeriv ℝ j (g ∘ A) x =
      (iteratedFDeriv ℝ j g (A x)).compContinuousLinearMap fun _ => A := by
    have := A.iteratedFDerivWithin_comp_right hgU hU.uniqueDiffOn hV.uniqueDiffOn hxV
      (i := j) (by exact_mod_cast le_top)
    rwa [iteratedFDerivWithin_of_isOpen j hV hxV, iteratedFDerivWithin_of_isOpen j hU hxV] at this
  have h2 : ‖iteratedFDeriv ℝ j (g ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j g (A x)‖ := by
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hAn
  have h3 : ‖iteratedFDeriv ℝ j g (A x)‖ ≤ M + M₁ := by
    have h4 := hb _ hx1
    have h5 := norm_nonneg (iteratedFDeriv ℝ 1 g (A x))
    have h6 := norm_nonneg (iteratedFDeriv ℝ 2 g (A x))
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      linarith [hg _ (Metric.closedBall_subset_closedBall (by norm_num) hx1)]
    · linarith
    · linarith
  rw [hz, iteratedFDeriv_const_smul_apply' hat, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul hc27 (h2.trans h3) (norm_nonneg _) (by norm_num)

/-- **The field after the shift**, proof of Lemma 10.7. -/
theorem hasInsertion_of_bridge {ζ M₀ M₄ ρ₀ m : ℝ} {q q' : Plane} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hm : m = (1 / 27 : ℝ) ^ γ * κ) (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 10))
    (hρ : ρ₀ ≤ 1 / 4) (hq : ‖q‖ = 2) (hq' : ‖q'‖ = 2) {g f H : C(Plane, ℝ)}
    (hH : IsBridge (κ / 27) ρ₀ (2 * M₀ + M₄ + 4) (min ζ m / 8) q q' H)
    (hg : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ 2 * M₀ + 2)
    (hp : ∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q ρ₀, 3 / 4 * ζ < g x)
    (hn : ∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q' ρ₀, g x < -(3 / 4 * ζ))
    (h1 : f ∈ innerPattern c₁ γ α κ r g) (h2 : f ∈ smallFrom (3 / 2) (ζ / 4))
    (h3 : f ∈ smallFrom 0 M₄) :
    HasInsertion (min m (ζ / 2) / 4) (4 * M₀ + 2 * M₄ + 7) c₁ γ α r q q' (g + (f + H)) := by
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by positivity) hκ.1
  have hζ0 := hζ.1
  have hζ1 := hζ.2
  have a1 : min ζ m ≤ ζ := min_le_left _ _
  have a2 : min ζ m ≤ m := min_le_right _ _
  have a3 : 0 < min ζ m := lt_min hζ0 hm0
  have b1 : min m (ζ / 2) ≤ m := min_le_left _ _
  have b2 : min m (ζ / 2) ≤ ζ / 2 := min_le_right _ _
  have hf : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |f x| ≤ M₄ := fun x hx => h3 x hx (norm_nonneg _)
  have hc : (0 : ℝ) < (1 / 27 : ℝ) ^ γ := by positivity
  have hscale : ∀ t : ℝ, (1 / 27 : ℝ) ^ (-γ) * t = t / (1 / 27 : ℝ) ^ γ := fun t =>
    (congrArg (· * t) (Real.rpow_neg (by norm_num) γ)).trans (div_eq_inv_mul _ _).symm
  -- the values near `± ι e₁`
  have hin : ∀ e x : Plane, x ∈ Metric.ball ((1 / 27 : ℝ) • e) (κ / 27) →
      (27 : ℝ) • x ∈ Metric.closedBall e κ ∧ (1 / 27 : ℝ) • (27 : ℝ) • x = x := fun e x hx => by
    have e1 : (1 / 27 : ℝ) • (27 : ℝ) • x = x := by rw [smul_smul]; norm_num
    refine ⟨?_, e1⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall_iff_norm]
    have e2 : (27 : ℝ) • x - e = (27 : ℝ) • (x - (1 / 27 : ℝ) • e) := by
      rw [smul_sub, smul_smul]; norm_num
    rw [e2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hnear : ∀ q₀ x : Plane, ‖q₀‖ = 2 → x ∈ Metric.ball q₀ ρ₀ → 3 / 2 ≤ ‖x‖ :=
    fun q₀ x h0 hx => by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
      have := norm_sub_norm_le q₀ x
      linarith
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have e : (g + (f + H)) x = g x + (f x + H x) := rfl
    rw [e]
    have := abs_add_three (g x) (f x) (H x)
    rw [add_assoc] at this
    linarith [hg x hx, hf x hx, hH.bound x]
  · refine hH.above.mono fun x hx => ⟨hx.1, ?_⟩
    change min m (ζ / 2) / 4 < g x + (f x + H x)
    obtain ⟨hx2, hx3, hx4 | hx4 | hx4⟩ := hx
    · obtain ⟨i1, i2⟩ := hin _ x hx4
      have := h1.2.1 _ i1
      rw [zoom_centre, i2, hscale, lt_div_iff₀ hc] at this
      change κ * _ < g x + f x at this
      rw [mul_comm, ← hm] at this
      linarith
    · have := h2 x hx2 (hnear q x hq hx4)
      linarith [hp x ⟨hx2, hx4⟩, (abs_le.1 this).1]
    · linarith [(abs_le.1 (hg x hx2)).1, (abs_le.1 (hf x hx2)).1]
  · refine hH.below.mono fun x hx => ⟨hx.1, ?_⟩
    change g x + (f x + H x) < -(min m (ζ / 2) / 4)
    obtain ⟨hx2, hx3, hx4 | hx4 | hx4⟩ := hx
    · rw [← smul_neg] at hx4
      obtain ⟨i1, i2⟩ := hin _ x hx4
      have := h1.2.2 _ i1
      rw [zoom_centre, i2, hscale, div_lt_iff₀ hc] at this
      change g x + f x < -κ * _ at this
      rw [neg_mul, mul_comm, ← hm] at this
      linarith
    · have := h2 x hx2 (hnear q' x hq' hx4)
      linarith [hn x ⟨hx2, hx4⟩, (abs_le.1 this).2]
    · linarith [(abs_le.1 (hg x hx2)).2, (abs_le.1 (hf x hx2)).2]
  · refine patternSet_congr (fun x hx => ?_) h1.1
    rw [zoom_centre, zoom_centre]
    have : H ((1 / 27 : ℝ) • x) = 0 := hH.zero _ fun i => by
      have := hx i
      simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul] at this ⊢
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 27)]
      linarith
    change _ * (g _ + f _) = _ * (g _ + (f _ + H _))
    rw [this, add_zero]

end PlanarASD.OneDisk
