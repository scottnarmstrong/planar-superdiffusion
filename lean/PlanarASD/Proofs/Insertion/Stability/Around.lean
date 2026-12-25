module

public import PlanarASD.Statements.Insertion.Conclusion
import PlanarASD.Proofs.Topology.Continua
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The oscillation of the carried function on a curve around a square

Proof of `OscAround.Stmt` (step `u.osc.EQ`, (10.18), proof of Proposition 3.5).
-/

public section

open MeasureTheory Set Metric

namespace PlanarASD

private theorem isClosed_square (z : Plane) (l : ℝ) : IsClosed (closedSquare z l) := by
  have e : closedSquare z l = ⋂ i, {x : Plane | |x i - z i| ≤ l / 2} := by
    ext x; simp [closedSquare]
  rw [e]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs

private theorem isBounded_square (z : Plane) (l : ℝ) : Bornology.IsBounded (closedSquare z l) := by
  refine (isBounded_closedBall (x := z) (r := |l| + |l|)).subset fun x hx => ?_
  have h0 := (hx 0).trans (show l / 2 ≤ |l| by linarith [le_abs_self l, abs_nonneg l])
  have h1 := (hx 1).trans (show l / 2 ≤ |l| by linarith [le_abs_self l, abs_nonneg l])
  rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [abs_nonneg l]

/-- The boundary of a square is connected. -/
private theorem isPreconnected_frontier_square {z : Plane} {l : ℝ} (hl : 0 < l) :
    IsPreconnected (frontier (closedSquare z l)) := by
  have hcv : Convex ℝ (closedSquare z l) := by
    intro x hx y hy s t hs ht hst i
    have e : (s • x + t • y) i - z i = s * (x i - z i) + t * (y i - z i) := by
      have h : (s • x + t • y) i = s * x i + t * y i := by simp
      rw [h]
      linear_combination (z i) * hst
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    calc s * |x i - z i| + t * |y i - z i| ≤ s * (l / 2) + t * (l / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) hs)
            (mul_le_mul_of_nonneg_left (hy i) ht)
      _ = l / 2 := by rw [← add_mul, hst, one_mul]
  have hne : (interior (closedSquare z l)).Nonempty := by
    refine ⟨z, mem_interior_iff_mem_nhds.2 ?_⟩
    have h : ∀ᶠ x : Plane in nhds z, ∀ i, |x i - z i| ≤ l / 2 := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : Continuous fun x : Plane => |x i - z i| :=
        ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs
      refine (hc.tendsto z).eventually (eventually_le_nhds ?_)
      rw [sub_self, abs_zero]
      positivity
    exact h
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hne
    (isBounded_square z l)
  have h : frontier (closedSquare z l) = e.symm '' sphere 0 1 := by
    rw [← he]
    exact (e.toEquiv.symm_image_image _).symm
  rw [h]
  refine (isPreconnected_sphere ?_ _ _).image _ e.symm.continuous.continuousOn
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast one_lt_two

/-- Step `u.osc.EQ`, (10.18), proof of Proposition 3.5. -/
theorem OscAround.proof : OscAround.Stmt := by
  intro D f U A η d₀ 𝒱 h Γ Γ' _ _ hU hΓ z l w Q hl hw hsq hQ hp hq J b hJ
  set E := frontier (closedSquare z l) with hE
  have hEsq : E ⊆ closedSquare z l := (isClosed_square z l).frontier_subset
  have hEB : E ⊆ D.B := hEsq.trans hsq
  have hEc : IsPreconnected E := isPreconnected_frontier_square hl
  have hEk : IsCompact E := by
    refine isCompact_of_isClosed_isBounded isClosed_frontier
      ((isBounded_square z l).subset hEsq)
  set I := U '' E with hI
  have hIk : IsCompact I := hEk.image_of_continuousOn (hU.mono hEB)
  have hIc : IsPreconnected I := hEc.image _ (hU.mono hEB)
  -- the values of a band are values on the curve
  have hsub : ∀ j ∈ J, bandValues 𝒱 h w j ⊆ I := by
    intro j hj v hv
    obtain ⟨⟨⟨x, hxQ, hxp⟩, ⟨x', hx'Q, hx'q⟩⟩, hnear⟩ := hJ j hj
    have hv𝒱 : v ∈ 𝒱 := hv.1
    have key : ∀ (y r : Plane) (F : Set Plane), y ∈ Q → r ∉ closedSquare z l →
        JoinedIn F y r → ∃ S : Set Plane, IsPreconnected S ∧ S ⊆ F ∧ r ∈ S ∧ (S ∩ E).Nonempty := by
      intro y r F hy hr hj
      set γ := hj.somePath
      refine ⟨range γ, isPreconnected_range γ.continuous, ?_, ⟨1, γ.target⟩, ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact hj.somePath_mem t
      · exact inter_frontier_nonempty (isPreconnected_range γ.continuous)
          ⟨y, ⟨0, γ.source⟩, hQ hy⟩ ⟨r, ⟨1, γ.target⟩, hr⟩
    obtain ⟨S₁, hS₁c, hS₁F, hS₁p, hS₁E⟩ := key x D.p _ hxQ hp hxp
    obtain ⟨S₂, hS₂c, hS₂F, hS₂q, hS₂E⟩ := key x' D.q _ hx'Q hq hx'q
    have h1 : IsPreconnected (E ∪ S₁ ∪ S₂) := by
      obtain ⟨u, huS, huE⟩ := hS₁E
      obtain ⟨u', hu'S, hu'E⟩ := hS₂E
      exact (hEc.union u huE huS hS₁c).union u' (Or.inl hu'E) hu'S hS₂c
    obtain ⟨y, hyS, hyΓ⟩ := hΓ.separates v hv𝒱 (E ∪ S₁ ∪ S₂)
      (union_subset (union_subset hEB (hS₁F.trans inter_subset_left))
        (hS₂F.trans inter_subset_left)) h1 ⟨D.p, Or.inl (Or.inr hS₁p), rfl⟩
      ⟨D.q, Or.inr hS₂q, rfl⟩
    have hyv := hΓ.values v hv𝒱 y hyΓ
    have hfy : |f y - b j| ≤ w := hyv.1 ▸ hnear v hv
    rw [abs_le] at hfy
    rcases hyS with (hyE | hyS) | hyS
    · exact ⟨y, hyE, hyv.2⟩
    · have h2 : b j + w < f y := (hS₁F hyS).2
      linarith [hfy.2]
    · have h2 : f y < b j - w := (hS₂F hyS).2
      linarith [hfy.1]
  have hbdd : ∀ j ∈ J, Bornology.IsBounded (bandValues 𝒱 h w j) := fun j hj =>
    hIk.isBounded.subset (hsub j hj)
  set V := bandValues 𝒱 h w with hV
  set G : ℤ → Set ℝ := fun j => Ioo (sInf (V j)) (sSup (V j)) with hG
  have hGI : ∀ j ∈ J, G j ⊆ I := by
    intro j hj x hx
    have hne : (V j).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp only [hG, h, Real.sInf_empty, Real.sSup_empty, Ioo_self] at hx
      exact hx
    have hcl : closure (V j) ⊆ I := closure_minimal (hsub j hj) hIk.isClosed
    have h1 : sInf (V j) ∈ I := hcl (csInf_mem_closure hne (hbdd j hj).bddBelow)
    have h2 : sSup (V j) ∈ I := hcl (csSup_mem_closure hne (hbdd j hj).bddAbove)
    exact hIc.Icc_subset h1 h2 (Ioo_subset_Icc_self hx)
  have hdisj : (J : Set ℤ).PairwiseDisjoint G := by
    have key : ∀ j k : ℤ, j < k → Disjoint (G j) (G k) := by
      intro j k hjk
      rcases (V j).eq_empty_or_nonempty with h1 | h1
      · simp [hG, h1]
      rcases (V k).eq_empty_or_nonempty with h2 | h2
      · simp [hG, h2]
      have hlt : ∀ v ∈ V j, ∀ v' ∈ V k, h v < h v' := by
        intro v hv v' hv'
        have h3 : h v < (j + 1) * (w / 2) := hv.2.2
        have h4 : k * (w / 2) ≤ h v' := hv'.2.1
        have h5 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hjk
        exact h3.trans_le ((mul_le_mul_of_nonneg_right h5 (by positivity)).trans h4)
      rcases hΓ.mono with hm | hm
      · have h3 : sSup (V j) ≤ sInf (V k) := csSup_le h1 fun v hv => le_csInf h2 fun v' hv' =>
          ((hm.lt_iff_lt hv.1 hv'.1).1 (hlt v hv v' hv')).le
        exact disjoint_left.2 fun x hx hx' => lt_irrefl x (hx.2.trans_le h3 |>.trans hx'.1)
      · have h3 : sSup (V k) ≤ sInf (V j) := csSup_le h2 fun v' hv' => le_csInf h1 fun v hv =>
          ((hm.lt_iff_gt hv.1 hv'.1).1 (hlt v hv v' hv')).le
        exact disjoint_left.2 fun x hx hx' => lt_irrefl x (hx'.2.trans_le h3 |>.trans hx.1)
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · exact (key k j h).symm
  have hdiam : ∀ j ∈ J, volume (G j) = ENNReal.ofReal (diam (V j)) := fun j hj => by
    rw [hG, Real.volume_Ioo, Real.diam_eq (hbdd j hj)]
  have hsum : ∑ j ∈ J, diam (V j) ≤ diam I := by
    have h1 : ∑ j ∈ J, volume (G j) ≤ ediam I := by
      rw [← measure_biUnion_finset hdisj fun j _ => measurableSet_Ioo]
      exact (measure_mono (iUnion₂_subset hGI)).trans (Real.volume_le_diam I)
    rw [Finset.sum_congr rfl hdiam, ← ENNReal.ofReal_sum_of_nonneg fun j _ => diam_nonneg] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hIk.isBounded.ediam_ne_top).1 h1
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => diam_nonneg).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => diam_nonneg) hsum 2

end PlanarASD
