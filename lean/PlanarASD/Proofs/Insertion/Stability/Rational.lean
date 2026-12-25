module

public import PlanarASD.Statements.Insertion.Conclusion
public import PlanarASD.Statements.Section3.Contours
import PlanarASD.Proofs.Topology.ContourDistance

/-!
# A rational rectangle on which the carried function separates two sides

Proof of `RationalRectangle.Stmt` (step `u.rational`, proof of Proposition 3.5) from
`CarriedConstant.Stmt` (step `u.carried`, §3.1), which is proved in
`Proofs/Contours/Selection/Carried.lean`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

private theorem isClosed_rect (a b : Plane) : IsClosed (closedRect a b) := by
  have e : closedRect a b = ⋂ i, {x : Plane | a i ≤ x i} ∩ {x | x i ≤ b i} := by
    ext x; simp [closedRect]
  rw [e]
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => PiLp.continuous_apply 2 _ i
  exact isClosed_iInter fun i => (isClosed_le continuous_const (hc i)).inter
    (isClosed_le (hc i) continuous_const)

/-- A nonconstant continuous function on a closed rectangle is nonconstant in the interior. -/
private theorem exists_ne_interior {a b : Plane} (hab : ∀ i, a i < b i) {U : Plane → ℝ}
    (hU : ContinuousOn U (closedRect a b))
    (hne : ∃ x ∈ closedRect a b, ∃ y ∈ closedRect a b, U x ≠ U y) :
    ∃ x y : Plane, (∀ i, a i < x i ∧ x i < b i) ∧ (∀ i, a i < y i ∧ y i < b i) ∧ U x ≠ U y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  set c : Plane := WithLp.toLp 2 fun i => (a i + b i) / 2 with hc
  have hci : ∀ i, c i = (a i + b i) / 2 := fun _ => rfl
  set γ : Plane → ℝ → Plane := fun z t => z + t • (c - z) with hγ
  have hin : ∀ z ∈ closedRect a b, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i, a i < γ z t i ∧ γ z t i < b i := by
    intro z hz t ht i
    have h := hz i
    have e : γ z t i = (1 - t) * z i + t * ((a i + b i) / 2) := by
      simp only [hγ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hci]
      ring
    have h1 := hab i
    have h2 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [e]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h.1 h2, ht.1, mul_pos ht.1 (sub_pos.2 h1)]
    · nlinarith [mul_le_mul_of_nonneg_left h.2 h2, ht.1, mul_pos ht.1 (sub_pos.2 h1)]
  have hlim : ∀ z ∈ closedRect a b, Tendsto (fun t => U (γ z t)) (𝓝[Ioc 0 1] 0) (𝓝 (U z)) := by
    intro z hz
    have h1 : Tendsto (γ z) (𝓝[Ioc 0 1] 0) (𝓝[closedRect a b] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous (γ z) := by simp only [hγ]; fun_prop
        have h3 := h2.tendsto 0
        have e : γ z 0 = z := by simp [hγ]
        rw [e] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun i => ⟨(hin z hz t ht i).1.le, (hin z hz t ht i).2.le⟩
    exact (hU z hz).tendsto.comp h1
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]; infer_instance
  have h := ((hlim x hx).sub (hlim y hy)).eventually_ne (sub_ne_zero.2 hxy)
  obtain ⟨t, ht, htm⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨γ x t, γ y t, hin x hx t htm, hin y hy t htm, sub_ne_zero.1 ht⟩

/-- A horizontal or vertical segment in the interior with different values at its end points,
proof of Proposition 3.5. -/
private theorem exists_segment {a b : Plane} (hab : ∀ i, a i < b i) {U : Plane → ℝ}
    (hU : ContinuousOn U (closedRect a b))
    (hne : ∃ x ∈ closedRect a b, ∃ y ∈ closedRect a b, U x ≠ U y) :
    ∃ (i : Fin 2) (P Q : Plane), (∀ k, a k < P k ∧ P k < b k) ∧ (∀ k, a k < Q k ∧ Q k < b k) ∧
      (∀ k, k ≠ i → P k = Q k) ∧ P i < Q i ∧ U P ≠ U Q := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_ne_interior hab hU hne
  have key : ∀ (i : Fin 2) (x y : Plane), (∀ k, a k < x k ∧ x k < b k) →
      (∀ k, a k < y k ∧ y k < b k) → (∀ k, k ≠ i → x k = y k) → U x ≠ U y →
      ∃ (i : Fin 2) (P Q : Plane), (∀ k, a k < P k ∧ P k < b k) ∧
        (∀ k, a k < Q k ∧ Q k < b k) ∧ (∀ k, k ≠ i → P k = Q k) ∧ P i < Q i ∧ U P ≠ U Q := by
    intro i x y hx hy h hxy
    rcases lt_trichotomy (x i) (y i) with hlt | heq | hgt
    · exact ⟨i, x, y, hx, hy, h, hlt, hxy⟩
    · refine absurd (congrArg U (?_ : x = y)) hxy
      ext k
      by_cases hk : k = i
      · rw [hk, heq]
      · exact h k hk
    · exact ⟨i, y, x, hy, hx, fun k hk => (h k hk).symm, hgt, hxy.symm⟩
  set z : Plane := WithLp.toLp 2 ![y 0, x 1] with hz
  have hz0 : z 0 = y 0 := rfl
  have hz1 : z 1 = x 1 := rfl
  have hzin : ∀ k, a k < z k ∧ z k < b k := by
    intro k
    fin_cases k
    · exact hy 0
    · exact hx 1
  by_cases h : U x = U z
  · refine key 1 z y hzin hy (fun k hk => ?_) (h ▸ hxy)
    fin_cases k
    · exact hz0
    · exact absurd rfl hk
  · refine key 0 x z hx hzin (fun k hk => ?_) h
    fin_cases k
    · exact absurd rfl hk
    · exact hz1.symm

/-- Step `u.rational`, proof of Proposition 3.5. -/
theorem RationalRectangle.proof_of (hCC : CarriedConstant.Stmt) : RationalRectangle.Stmt := by
  intro f s ⟨a, b, U, ⟨hab, ⟨η, C, hη, hbound⟩, hne⟩, hHs⟩
  have hUc : ContinuousOn U (closedRect a b) :=
    (hCC f a b U hab ⟨η, C, hη, hbound⟩).1
  obtain ⟨i, P, Q, hP, hQ, hPQ, hlt, hUPQ⟩ := exists_segment hab hUc hne
  -- the sign of `U`
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * U P < σ * U Q := by
    rcases lt_or_gt_of_ne hUPQ with h | h
    · exact ⟨1, abs_one, by rwa [one_mul, one_mul]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by linarith⟩
  set V : Plane → ℝ := fun x => σ * U x with hV
  have hVc : ContinuousOn V (closedRect a b) := continuousOn_const.mul hUc
  have hVabs : ∀ x y, |V x - V y| = |U x - U y| := fun x y => by
    rw [hV]
    simp only
    rw [← mul_sub, abs_mul, hσ, one_mul]
  set m := (V P + V Q) / 2 with hm
  have hint : ∀ R : Plane, (∀ k, a k < R k ∧ R k < b k) →
      R ∈ closedRect a b ∧ closedRect a b ∈ 𝓝 R := by
    intro R hR
    refine ⟨fun k => ⟨(hR k).1.le, (hR k).2.le⟩, ?_⟩
    have h : ∀ᶠ x : Plane in 𝓝 R, ∀ k, a k < x k ∧ x k < b k := by
      refine eventually_all.2 fun k => ?_
      have hc : Continuous fun x : Plane => x k := PiLp.continuous_apply 2 _ k
      exact (hc.tendsto R).eventually (Ioo_mem_nhds (hR k).1 (hR k).2)
    exact h.mono fun x hx k => ⟨(hx k).1.le, (hx k).2.le⟩
  -- the neighbourhoods of the end points
  have h1 : ∀ᶠ x in 𝓝 P, V x < m ∧ x ∈ closedRect a b := by
    have h := (hVc.continuousAt (hint P hP).2).tendsto
    exact (h.eventually_lt_const (by rw [hm, hV]; simp only; linarith)).and (hint P hP).2
  have h2 : ∀ᶠ x in 𝓝 Q, m < V x ∧ x ∈ closedRect a b := by
    have h := (hVc.continuousAt (hint Q hQ).2).tendsto
    exact (h.eventually_const_lt (by rw [hm, hV]; simp only; linarith)).and (hint Q hQ).2
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 h2
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, a k < P k - δ ∧ Q k + δ < b k := by
    refine eventually_all.2 fun k => ?_
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), a k < P k - δ :=
      ((continuous_const.sub continuous_id).tendsto (0 : ℝ)).eventually_const_lt
        (by simpa using (hP k).1)
    have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), Q k + δ < b k :=
      ((continuous_const.add continuous_id).tendsto (0 : ℝ)).eventually_lt_const
        (by simpa using (hQ k).2)
    exact e1.and e2
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < δ₁ ∧ 2 * δ < δ₂ := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
    exact (h.eventually_lt_const hδ₁).and (h.eventually_lt_const hδ₂)
  obtain ⟨δ, ⟨hδr, hδs⟩, hδ⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
  change 0 < δ at hδ
  have hPQle : ∀ k, P k ≤ Q k := fun k => by
    by_cases hk : k = i
    · rw [hk]; exact hlt.le
    · exact (hPQ k hk).le
  have hlo : ∀ k, ∃ t : ℚ, P k - δ < t ∧ (t : ℝ) < P k := fun k =>
    exists_rat_btwn (by linarith)
  have hhi : ∀ k, ∃ t : ℚ, Q k < t ∧ (t : ℝ) < Q k + δ := fun k =>
    exists_rat_btwn (by linarith)
  choose ql hql using hlo
  choose qh hqh using hhi
  set a' : Plane := WithLp.toLp 2 fun k => (ql k : ℝ) with ha'
  set b' : Plane := WithLp.toLp 2 fun k => (qh k : ℝ) with hb'
  have ha'k : ∀ k, a' k = ql k := fun _ => rfl
  have hb'k : ∀ k, b' k = qh k := fun _ => rfl
  have hab' : ∀ k, a' k < b' k := fun k => by
    rw [ha'k, hb'k]
    linarith [(hql k).2, (hqh k).1, hPQle k]
  have hsub : closedRect a' b' ⊆ closedRect a b := by
    intro x hx k
    have h := hx k
    rw [ha'k, hb'k] at h
    exact ⟨by linarith [(hql k).1, (hδr k).1, h.1], by linarith [(hqh k).2, (hδr k).2, h.2]⟩
  have hnear : ∀ x R : Plane, (∀ k, |x k - R k| < δ) → dist x R < 2 * δ := by
    intro x R h
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      Real.sqrt_lt' (by positivity)]
    have h0 := pow_lt_pow_left₀ (h 0) (abs_nonneg _) two_ne_zero
    have h1 := pow_lt_pow_left₀ (h 1) (abs_nonneg _) two_ne_zero
    nlinarith [mul_pos hδ hδ]
  have hcd0 : ∀ x ∈ closedRect a' b', ∀ y ∈ closedRect a' b',
      0 ≤ contourDist f (closedRect a b) x y := fun x hx y hy =>
    (abs_nonneg _).trans ((ContourDistance.proof a b f (fun k => (hab k).le)
      f.continuous.continuousOn).2.1 x (hsub hx) y (hsub hy)).2.1
  refine ⟨a', b', V, max C 1, η, i, fun k => ⟨⟨ql k, rfl⟩, ⟨qh k, rfl⟩, hab' k⟩,
    lt_of_lt_of_le one_pos (le_max_right _ _), hη, fun x hx y hy => ?_, hVc.mono hsub,
    ?_, fun x hx y hy hxi hyi => ?_⟩
  · have hmono := (ContourDistance.proof a b f (fun k => (hab k).le)
      f.continuous.continuousOn).2.2 a' b' hsub x hx y hy
    rw [hVabs]
    refine (hbound x (hsub hx) y (hsub hy)).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (hcd0 x hx y hy) hmono hη.le)
      (Real.rpow_nonneg (hcd0 x hx y hy) _) (le_trans zero_le_one (le_max_right _ _)))
  · refine ⟨(hVc.mono hsub).aestronglyMeasurable (isClosed_rect a' b').measurableSet, ?_⟩
    refine lt_of_le_of_lt ?_ hHs.2
    unfold hsNormSq hsSeminormSq
    have e1 : ∀ x, |V x| = |U x| := fun x => by rw [hV]; simp only; rw [abs_mul, hσ, one_mul]
    simp only [e1, hVabs]
    exact add_le_add (lintegral_mono_set hsub)
      ((lintegral_mono_set hsub).trans (lintegral_mono fun x => lintegral_mono_set hsub))
  · have hx1 : V x < m := by
      refine (h1 ((hnear x P fun k => ?_).trans hδs.1)).1
      have h := hx k
      rw [ha'k, hb'k] at h
      rw [abs_lt]
      by_cases hk : k = i
      · subst hk
        rw [hxi, ha'k]
        constructor <;> linarith [(hql k).1, (hql k).2]
      · constructor
        · linarith [(hql k).1, h.1]
        · linarith [(hqh k).2, h.2, hPQ k hk]
    have hy1 : m < V y := by
      refine (h2 ((hnear y Q fun k => ?_).trans hδs.2)).1
      have h := hy k
      rw [ha'k, hb'k] at h
      rw [abs_lt]
      by_cases hk : k = i
      · subst hk
        rw [hyi, hb'k]
        constructor <;> linarith [(hqh k).1, (hqh k).2]
      · constructor
        · linarith [(hql k).1, h.1, hPQ k hk]
        · linarith [(hqh k).2, h.2]
    exact hx1.trans hy1

end PlanarASD
