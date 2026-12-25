module

public import PlanarASD.Statements.Counting.Dimension
public import PlanarASD.Proofs.Topology.SeparationProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proof of `HeightContours` (proof of Proposition 7.1): a long contour at many heights, from
`SeparatingComponent` in the square `[-1,1]²` and `RegionSpaces`. -/

public section

open Set

namespace PlanarASD

namespace OneSquare

/-- The point `(a, b)` of the plane. -/
noncomputable def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

theorem norm_pt (a b : ℝ) : ‖pt a b‖ = √(a ^ 2 + b ^ 2) := by
  simp [pt, EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_abs]

theorem norm_pt_left (a : ℝ) : ‖pt a 0‖ = |a| := by
  rw [norm_pt, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

theorem pt_mem_square {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : pt a b ∈ closedSquare 0 2 := by
  intro i
  fin_cases i <;> simpa [pt] using by assumption

/-- The square `[-1,1]²` is the rectangle with the corners `(-1,-1)`, `(1,1)`. -/
theorem closedSquare_eq_rect : closedSquare 0 2 = closedRect (pt (-1) (-1)) (pt 1 1) := by
  ext x
  refine forall_congr' fun i => ?_
  rw [PiLp.zero_apply, sub_zero, abs_le]
  fin_cases i <;> norm_num [pt]

/-- The path `0 → (-3/4,0) → {|x| = 3/4} → (3/4,0) → (1,0)` of the proof of Proposition 7.1, as a
set. -/
def detour : Set Plane :=
  (fun t => pt t 0) '' Icc (-(3 / 4)) 0 ∪
    ((fun θ => pt (-(3 / 4) * Real.cos θ) (3 / 4 * Real.sin θ)) '' Icc 0 Real.pi ∪
      (fun t => pt t 0) '' Icc (3 / 4) 1)

theorem continuous_pt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => pt (f t) (g t) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

theorem isPreconnected_detour : IsPreconnected detour := by
  have h1 : IsPreconnected ((fun t => pt t 0) '' Icc (-(3 / 4)) 0) :=
    isPreconnected_Icc.image _ (continuous_pt continuous_id continuous_const).continuousOn
  have h2 : IsPreconnected ((fun θ => pt (-(3 / 4) * Real.cos θ) (3 / 4 * Real.sin θ)) ''
      Icc 0 Real.pi) :=
    isPreconnected_Icc.image _ (continuous_pt (by fun_prop) (by fun_prop)).continuousOn
  have h3 : IsPreconnected ((fun t => pt t 0) '' Icc (3 / 4) 1) :=
    isPreconnected_Icc.image _ (continuous_pt continuous_id continuous_const).continuousOn
  refine h1.union (pt (-(3 / 4)) 0) (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩)
    (Or.inl ⟨0, ⟨le_rfl, Real.pi_nonneg⟩, by simp⟩) ?_
  refine h2.union (pt (3 / 4) 0) ⟨Real.pi, ⟨Real.pi_nonneg, le_rfl⟩, by simp⟩
    (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩) h3

theorem detour_subset : detour ⊆ closedSquare 0 2 := by
  rintro x (⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩)
  · exact pt_mem_square (abs_le.2 ⟨by linarith, by linarith⟩) (by simp)
  · refine pt_mem_square ?_ ?_
    · have := Real.abs_cos_le_one θ
      rw [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
      linarith
    · have := Real.abs_sin_le_one θ
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
      linarith
  · exact pt_mem_square (abs_le.2 ⟨by linarith, by linarith⟩) (by simp)

/-- A point of the detour in the open disk of radius `1/2` is on the negative horizontal axis. -/
theorem detour_left {x : Plane} (hx : x ∈ detour) (h : ‖x‖ < 1 / 2) : ∃ b ≤ 0, x = pt b 0 := by
  rcases hx with ⟨t, ⟨-, h2⟩, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨t, ⟨h1, -⟩, rfl⟩
  · exact ⟨t, h2, rfl⟩
  · exfalso
    have e : (-(3 / 4) * Real.cos θ) ^ 2 + (3 / 4 * Real.sin θ) ^ 2 = (3 / 4) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linear_combination (9 / 16 : ℝ) * this
    rw [norm_pt, e, Real.sqrt_sq (by norm_num)] at h
    norm_num at h
  · rw [norm_pt_left] at h
    have := le_abs_self t
    linarith

end OneSquare

open OneSquare

/-- "A long contour at many heights", proof of Proposition 7.1. -/
theorem HeightContours.proof : HeightContours.Stmt := by
  intro f h1 h2 h hh
  set S : Set Plane := closedSquare 0 2 with hS
  have h0S : pt 0 0 ∈ S := pt_mem_square (by simp) (by simp)
  have h1S : pt 1 0 ∈ S := pt_mem_square (by simp) (by simp)
  have hreg : IsRegion S := by
    rw [hS, closedSquare_eq_rect]
    refine Or.inl ⟨_, _, fun i => ?_, rfl⟩
    fin_cases i <;> norm_num [pt]
  have : LocallyPathConnectedSpace S := (RegionSpaces.proof.1 S hreg).1
  have : SimplyConnectedSpace S := by
    rw [hS, closedSquare_eq_rect]
    refine RegionSpaces.proof.2 _ _ fun i => ?_
    fin_cases i <;> norm_num [pt]
  set E : Set S := {x | f x.1 = h} with hE
  have hEc : IsClosed E := isClosed_eq (f.continuous.comp continuous_subtype_val) continuous_const
  -- on the level set the norm is between `1/4` and `1/2`
  have hlevel : ∀ x ∈ S, f x = h → 1 / 4 < ‖x‖ ∧ ‖x‖ < 1 / 2 := by
    intro x hx hxh
    constructor
    · by_contra! hc
      have := h1 x hc
      linarith [hh.1]
    · by_contra! hc
      have h3 : ‖x‖ ≤ 2 := by
        have a0 := mul_self_le_mul_self (abs_nonneg _) (hx 0)
        have a1 := mul_self_le_mul_self (abs_nonneg _) (hx 1)
        rw [abs_mul_abs_self, PiLp.zero_apply, sub_zero] at a0 a1
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith
      have := h2 x hc h3
      linarith [hh.2]
  have hf0 : f (pt 0 0) < h := by
    have := h1 (pt 0 0) (by rw [norm_pt_left, abs_zero]; norm_num)
    linarith [hh.1]
  have hf1 : h < f (pt 1 0) := by
    have := h2 (pt 1 0) (by rw [norm_pt_left, abs_one]; norm_num)
      (by rw [norm_pt_left, abs_one]; norm_num)
    linarith [hh.2]
  have hsep : Separates univ E {⟨pt 0 0, h0S⟩} {⟨pt 1 0, h1S⟩} := by
    rintro T - hT ⟨a, haT, rfl⟩ ⟨b, hbT, rfl⟩
    have hg : ContinuousOn (fun x : S => f x.1) T :=
      (f.continuous.comp continuous_subtype_val).continuousOn
    obtain ⟨c, hcT, hc⟩ := hT.intermediate_value haT hbT hg ⟨hf0.le, hf1.le⟩
    exact ⟨c, hcT, hc⟩
  obtain ⟨w, hwE, hw⟩ := SeparatingComponent.proof S E hEc ⟨pt 0 0, h0S⟩ ⟨pt 1 0, h1S⟩
    (fun hc => hf0.ne hc) (fun hc => hf1.ne' hc) hsep
  set C := connectedComponentIn E w with hC
  set Γ : Set Plane := Subtype.val '' C with hΓ
  have hCc : IsClosed C := by
    refine isClosed_of_closure_subset ?_
    refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hwE)) ?_
    exact closure_minimal (connectedComponentIn_subset _ _) hEc
  have hScomp : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have e : S = ⋂ i : Fin 2, {x : Plane | |x i - (0 : Plane) i| ≤ 2 / 2} := by
        ext x
        rw [mem_iInter]
        rfl
      rw [e]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
      have a0 := mul_self_le_mul_self (abs_nonneg _) (hx 0)
      have a1 := mul_self_le_mul_self (abs_nonneg _) (hx 1)
      rw [abs_mul_abs_self, PiLp.zero_apply, sub_zero] at a0 a1
      refine ⟨by norm_num, ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScomp
  have hΓc : IsCompact Γ := hCc.isCompact.image continuous_subtype_val
  have hΓh : ∀ x ∈ Γ, x ∈ S ∧ f x = h := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, connectedComponentIn_subset E w hy⟩
  -- the component meets every connected subset of the square from `0` to `(1,0)`
  have hmeet : ∀ T : Set Plane, IsPreconnected T → T ⊆ S → pt 0 0 ∈ T → pt 1 0 ∈ T →
      ∃ x ∈ T, x ∈ Γ := by
    intro T hT hTS hT0 hT1
    have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set S) := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hTS]
    obtain ⟨c, hcT, hcC⟩ := hw _ (subset_univ _) hT'
      ⟨⟨pt 0 0, h0S⟩, hT0, rfl⟩ ⟨⟨pt 1 0, h1S⟩, hT1, rfl⟩
    exact ⟨c.1, hcT, c, hcC, rfl⟩
  -- the segment from `0` to `(1,0)`
  obtain ⟨x, ⟨a, ⟨ha0, ha1⟩, rfl⟩, hxΓ⟩ := hmeet ((fun t => pt t 0) '' Icc 0 1)
    (isPreconnected_Icc.image _ (continuous_pt continuous_id continuous_const).continuousOn)
    (by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact pt_mem_square (abs_le.2 ⟨by linarith, ht1⟩) (by simp))
    (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩) (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
  -- the detour
  obtain ⟨y, hyT, hyΓ⟩ := hmeet detour isPreconnected_detour detour_subset
    (Or.inl ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩)
    (Or.inr (Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩))
  have hxl := hlevel _ (hΓh _ hxΓ).1 (hΓh _ hxΓ).2
  have hyl := hlevel _ (hΓh _ hyΓ).1 (hΓh _ hyΓ).2
  obtain ⟨b, hb0, rfl⟩ := detour_left hyT hyl.2
  refine ⟨Γ, fun z hz => (hΓh z hz).1, hΓc, ?_, fun z hz => (hΓh z hz).2, ?_⟩
  · exact (isConnected_connectedComponentIn_iff.2 hwE).image _
      continuous_subtype_val.continuousOn
  · refine le_trans ?_ (Metric.dist_le_diam_of_mem hΓc.isBounded hxΓ hyΓ)
    have e : pt a 0 - pt b 0 = pt (a - b) 0 := by
      ext i
      fin_cases i <;> simp [pt]
    rw [dist_eq_norm, e, norm_pt_left]
    rw [norm_pt_left, abs_of_nonneg ha0] at hxl
    rw [norm_pt_left, abs_of_nonpos hb0] at hyl
    have := le_abs_self (a - b)
    linarith [hxl.1, hyl.1]

end PlanarASD
