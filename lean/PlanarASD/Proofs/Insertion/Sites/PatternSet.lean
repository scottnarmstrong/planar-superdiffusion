module

public import PlanarASD.Defs.Sites
public import PlanarASD.Statements.Background.Topology.Paths
import PlanarASD.Proofs.Topology.Thresholds

/-! # The set `𝒫_r^κ` (§10.5)

It is open, it depends only on the values on the disk of radius two, and for the functions in `𝒫_r`
the value at `e₁` is positive and the value at `-e₁` is negative. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

private theorem norm_le_of_mem_closedSquare_two {x : Plane} (hx : x ∈ closedSquare 0 2) :
    ‖x‖ ≤ 2 := by
  have h : ∀ i : Fin 2, ‖x i‖ ^ 2 ≤ 1 := by
    intro i
    have h1 : |x i| ≤ 1 := by
      have := hx i
      simpa using this
    rw [Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) h1
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two, Fin.sum_univ_two]
  linarith [h 0, h 1]

theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

/-- The mesh squares of side `r` that meet `[-1/2, 1/2]²` are finitely many. -/
private theorem finite_meeting {r : ℝ} (hr : 0 < r) :
    {k : Fin 2 → ℤ | (meshSquare r k ∩ closedSquare 0 1).Nonempty}.Finite := by
  set K : ℤ := ⌈1 / r⌉ + 1 with hK
  refine Set.Finite.subset (Set.Finite.pi' fun _ : Fin 2 => Set.finite_Icc (-K) K) ?_
  rintro k ⟨x, hx, hx1⟩ i
  have h1 := hx i
  have h2 := hx1 i
  have e : meshCentre r k i = r * ((k i : ℝ) + 1 / 2) := rfl
  rw [e] at h1
  simp only [PiLp.zero_apply, sub_zero] at h2
  rw [abs_le] at h1 h2
  have h3 : |(k i : ℝ)| ≤ 1 / r + 1 := by
    rw [abs_le]
    have hr' : r * (1 / r) = 1 := by field_simp
    constructor
    · refine le_of_mul_le_mul_left ?_ hr
      rw [mul_neg, mul_add, hr', mul_one]
      nlinarith
    · refine le_of_mul_le_mul_left ?_ hr
      rw [mul_add, hr', mul_one]
      nlinarith
  have h4 : |(k i : ℝ)| ≤ (K : ℝ) := by
    refine h3.trans ?_
    rw [hK]; push_cast
    linarith [Int.le_ceil (1 / r)]
  rw [abs_le] at h4
  exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩

private theorem isOpen_access (r w : ℝ) (k : Fin 2 → ℤ) :
    IsOpen {f : C(Plane, ℝ) |
      IsAccessible f (closedSquare 0 2) e₁ (-e₁) w 0 (meshSquare r k)} := by
  have hc : Continuous fun f : C(Plane, ℝ) => (f, w) := by fun_prop
  have hn : Continuous fun f : C(Plane, ℝ) => (-f, w) := by fun_prop
  have h1 := (PathEventsOpen.proof (closedSquare 0 2) (meshSquare r k) {e₁}).preimage hc
  have h2 := (PathEventsOpen.proof (closedSquare 0 2) (meshSquare r k) {-e₁}).preimage hn
  refine (congrArg IsOpen ?_).mp (h1.inter h2)
  ext f
  have e : {y : Plane | w < (-f) y} = {y | f y < 0 - w} := by
    ext y
    change w < -f y ↔ f y < 0 - w
    rw [zero_sub, lt_neg]
  simp only [IsAccessible, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff,
    exists_eq_left, zero_add]
  rw [e]

theorem isOpen_patternSet (c₁ γ α : ℝ) {r : ℝ} (hr : 0 < r) : IsOpen (patternSet c₁ γ α r) := by
  classical
  set K := (finite_meeting hr).toFinset with hK
  set a : ℝ≥0∞ := ENNReal.ofReal (c₁ * r ^ (-(2 - γ - α))) with ha
  set A : (Fin 2 → ℤ) → Set C(Plane, ℝ) := fun k =>
    {f | IsAccessible f (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (meshSquare r k)} with hA
  have e : patternSet c₁ γ α r =
      ⋃ T ∈ K.powerset.filter (fun T => a ≤ (T.card : ℝ≥0∞)), ⋂ k ∈ T, A k := by
    ext f
    simp only [mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hf
      set T := K.filter fun k => f ∈ A k with hT
      have h1 : {k : Fin 2 → ℤ | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
          IsAccessible f (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (meshSquare r k)} =
          (T : Set (Fin 2 → ℤ)) := by
        ext k
        simp [hT, hK, hA]
      change a ≤ _ at hf
      rw [h1, encard_coe_eq_coe_finsetCard] at hf
      exact ⟨T, ⟨Finset.filter_subset _ _, by exact_mod_cast hf⟩,
        fun k hk => (Finset.mem_filter.1 hk).2⟩
    · rintro ⟨T, ⟨hTK, hTa⟩, hf⟩
      change a ≤ _
      refine hTa.trans ?_
      have h1 : (T : Set (Fin 2 → ℤ)) ⊆ {k | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
          IsAccessible f (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (meshSquare r k)} := by
        intro k hk
        exact ⟨by simpa [hK] using hTK hk, hf k hk⟩
      have h2 := encard_le_encard h1
      rw [encard_coe_eq_coe_finsetCard] at h2
      exact_mod_cast h2
  rw [e]
  exact isOpen_biUnion fun T _ => isOpen_biInter_finset fun k _ => isOpen_access _ _ _

theorem isOpen_patternCore (c₁ γ α κ : ℝ) {r : ℝ} (hr : 0 < r) :
    IsOpen (patternCore c₁ γ α κ r) := by
  have h1 : IsOpen {f : C(Plane, ℝ) | ∀ x ∈ Metric.closedBall e₁ κ, κ < f x} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall e₁ κ) (isOpen_Ioi (a := κ))
  have h2 : IsOpen {f : C(Plane, ℝ) | ∀ x ∈ Metric.closedBall (-e₁) κ, f x < -κ} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall (-e₁) κ) (isOpen_Iio (a := -κ))
  exact (isOpen_patternSet c₁ γ α hr).inter (h1.inter h2)

/-- The set `𝒫_r^κ` depends only on the values on the disk of radius two. -/
theorem mem_patternCore_congr {c₁ γ α κ r : ℝ} (hκ : κ < 1) {f g : C(Plane, ℝ)}
    (h : EqOn f g (Metric.closedBall 0 2)) (hf : f ∈ patternCore c₁ γ α κ r) :
    g ∈ patternCore c₁ γ α κ r := by
  have hsq : closedSquare 0 2 ⊆ Metric.closedBall (0 : Plane) 2 := fun x hx =>
    mem_closedBall_zero_iff.2 (norm_le_of_mem_closedSquare_two hx)
  have hb : ∀ e : Plane, ‖e‖ = 1 → Metric.closedBall e κ ⊆ Metric.closedBall 0 2 := by
    intro e he
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right, he]; linarith
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine le_trans h1 (ENat.toENNReal_mono (encard_le_encard ?_))
    intro k hk
    refine ⟨hk.1, ?_⟩
    have e1 : closedSquare 0 2 ∩ {y | (0 : ℝ) + c₁ * r ^ γ < f y} =
        closedSquare 0 2 ∩ {y | (0 : ℝ) + c₁ * r ^ γ < g y} := by
      ext y
      refine and_congr_right fun hy => ?_
      change _ < f y ↔ _ < g y
      rw [h (hsq hy)]
    have e2 : closedSquare 0 2 ∩ {y | f y < (0 : ℝ) - c₁ * r ^ γ} =
        closedSquare 0 2 ∩ {y | g y < (0 : ℝ) - c₁ * r ^ γ} := by
      ext y
      refine and_congr_right fun hy => ?_
      change f y < _ ↔ g y < _
      rw [h (hsq hy)]
    have := hk.2
    unfold IsAccessible at this ⊢
    rwa [e1, e2] at this
  · rw [← h (hb _ norm_e₁ hx)]
    exact h2 x hx
  · rw [← h (hb _ (by rw [norm_neg, norm_e₁]) hx)]
    exact h3 x hx

/-- For `f ∈ 𝒫_r` the values at `±e₁` have the right signs. -/
theorem sign_of_mem_patternSet {c₁ γ α r : ℝ} (hc : 0 < c₁) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ patternSet c₁ γ α r) : 0 < f e₁ ∧ f (-e₁) < 0 := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c₁ * r ^ (-(2 - γ - α))) :=
    ENNReal.ofReal_pos.2 (mul_pos hc (Real.rpow_pos_of_pos hr _))
  have hne := lt_of_lt_of_le hpos hf
  obtain ⟨k, _, ⟨x, _, hp⟩, ⟨x', _, hq⟩⟩ :
      {k : Fin 2 → ℤ | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
        IsAccessible f (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (meshSquare r k)}.Nonempty := by
    refine nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, encard_empty, ENat.toENNReal_zero] at hne
    exact hne.false
  have hw : 0 < c₁ * r ^ γ := mul_pos hc (Real.rpow_pos_of_pos hr _)
  have h1 : (0 : ℝ) + c₁ * r ^ γ < f e₁ := hp.target_mem.2
  have h2 : f (-e₁) < (0 : ℝ) - c₁ * r ^ γ := hq.target_mem.2
  exact ⟨by linarith, by linarith⟩

end PlanarASD.Sites
