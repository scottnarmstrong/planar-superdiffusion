module

public import PlanarASD.Statements.Counting.Several
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Field.Stream
import PlanarASD.Proofs.Counting.Several.Bumps
import PlanarASD.Proofs.Counting.Several.Compare
import PlanarASD.Proofs.Counting.Several.Regions
import PlanarASD.Proofs.Counting.Several.Tools
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The heights at the centres agree (`GroupsAgree.Stmt`), (7.11), proof of Lemma 7.4

`IndependentCoordinates` gives one independent normal variable for each group with at least two
elements. Its function is constant on the disks and annuli which define the crossings, so that the
variable enters the difference of the two heights of its group only. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

namespace Several

variable {m : ℕ} {γ ρ K b r lam : ℝ} {k : Fin m → Fin 2 → ℤ} {𝒰 : Finset (Finset (Fin m))}
  {d D : Finset (Fin m) → ℝ} {L R : Finset (Fin m) → Finset (Fin m)}
  {s t : Finset (Fin m) → ℝ} {U V : Finset (Fin m)}

private theorem crosses_congr {A B : Set Plane} {r R : ℝ}
    (h : ∀ x : Plane, r ≤ ‖x‖ → ‖x‖ ≤ R → (x ∈ A ↔ x ∈ B)) :
    CrossesAnnulus A r R ↔ CrossesAnnulus B r R := by
  refine exists_congr fun c => and_congr_right' (and_congr_right' (forall_congr' fun t => ?_))
  exact and_congr_right fun h1 => and_congr_right fun h2 => h _ h1 h2

/-- The function `d_V^γ χ_V` of the proof of Lemma 7.4, up to a factor. -/
private noncomputable abbrev F (γ lam r : ℝ) (k : Fin m → Fin 2 → ℤ) (d : Finset (Fin m) → ℝ)
    (R : Finset (Fin m) → Finset (Fin m)) (V : Finset (Fin m)) : Plane → ℝ :=
  bumpSum γ lam (d V) (R V) fun i => meshCentre r (k i)

private theorem F_zero (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hV : V ∈ 𝒰) {x : Plane}
    (hx : ∀ q ∈ R V, d V / 3 ≤ ‖x - meshCentre r (k q)‖) : F γ lam r k d R V x = 0 :=
  bumpSum_zero (h.d_pos hV) hx

private theorem F_one (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hV : V ∈ 𝒰) {x : Plane}
    {q : Fin m} (hq : q ∈ R V) (hx : ‖x - meshCentre r (k q)‖ ≤ d V / 10) :
    F γ lam r k d R V x = d V ^ γ * lam :=
  bumpSum_one (h.d_pos hV) ⟨q, hq, hx⟩

/-- A centre outside `R V` is far from all centres in `R V`. -/
private theorem far_right (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hV : V ∈ 𝒰)
    (h2 : 2 ≤ V.card) {p q : Fin m} (hq : q ∈ R V) (hp : p ∉ R V) :
    d V ≤ ‖meshCentre r (k p) - meshCentre r (k q)‖ := by
  have hR := (parts_ssubset h.grouping hV h2).2.1
  have e := (h.grouping.outer_split V hV h2).2
  rw [norm_sub_rev, ← e]
  exact h.grouping.outer_le_dist _ hR q hq p hp

/-- The value of the function at a centre. -/
private theorem F_centre (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hV : V ∈ 𝒰)
    (h2 : 2 ≤ V.card) (p : Fin m) :
    F γ lam r k d R V (meshCentre r (k p)) = if p ∈ R V then d V ^ γ * lam else 0 := by
  have dV := h.d_pos hV
  split_ifs with hp
  · refine F_one h hV hp ?_
    rw [sub_self, norm_zero]
    positivity
  · refine F_zero h hV fun q hq => ?_
    exact le_trans (by linarith) (far_right h hV h2 hq hp)

private theorem large (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hK : 20 * (m : ℝ) ≤ K)
    (hV : V ∈ 𝒰) (h2 : 2 ≤ V.card) : 20 * r ≤ d V := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  have dV := h.d_pos hV
  have r0 := h.r_pos
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (by have := i.isLt; omega)
  have h1 := (h.sep i j hij).trans (h.grouping.dist_le_inner V hV i hi j hj)
  have h3 : 20 * (m : ℝ) * r ≤ m * d V := by
    refine (mul_le_mul_of_nonneg_right hK r0.le).trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) dV.le
  refine le_of_mul_le_mul_left ?_ m0
  calc (m : ℝ) * (20 * r) = 20 * m * r := by ring
    _ ≤ m * d V := h3

/-- The functions are constant on the disks around the centres. -/
private theorem F_disk (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hK : 20 * (m : ℝ) ≤ K)
    (hV : V ∈ 𝒰) (h2 : 2 ≤ V.card) (p : Fin m) {x : Plane}
    (hx : ‖x - meshCentre r (k p)‖ ≤ 2 * r) :
    F γ lam r k d R V x = F γ lam r k d R V (meshCentre r (k p)) := by
  have dV := h.d_pos hV
  have big := large h hK hV h2
  rw [F_centre h hV h2]
  split_ifs with hp
  · exact F_one h hV hp (hx.trans (by linarith))
  · refine F_zero h hV fun q hq => ?_
    have h1 := far_right h hV h2 hq hp
    have h3 := norm_sub_le_norm_sub_add_norm_sub (meshCentre r (k p)) x (meshCentre r (k q))
    rw [norm_sub_rev (meshCentre r (k p)) x] at h3
    linarith

/-- The smallest index of a set that contains `V` is not in `R V`. -/
private theorem min_not_right (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hV : V ∈ 𝒰)
    (h2 : 2 ≤ V.card) {W : Finset (Fin m)} (hVW : V ⊆ W) {p : Fin m} (hp : ∀ j ∈ W, p ≤ j) :
    p ∉ R V := by
  intro hpR
  have pV : p ∈ V := (parts_ssubset h.grouping hV h2).2.2.subset hpR
  obtain ⟨-, -, dis, hu, i, hi, hmin⟩ := h.grouping.split V hV h2
  have iV : i ∈ V := hu ▸ Finset.mem_union_left _ hi
  have : p = i := le_antisymm (hp i (hVW iV)) (hmin p pV)
  exact Finset.disjoint_left.1 dis (this ▸ hi) hpR

/-- A group inside a group with two parts lies inside one of them. -/
private theorem sub_part (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hU : U ∈ 𝒰) (hV : V ∈ 𝒰)
    (h2 : 2 ≤ V.card) (hUV : U ⊂ V) : U ⊆ L V ∨ U ⊆ R V := by
  obtain ⟨hL, hR, -, hu, -⟩ := h.grouping.split V hV h2
  have UV : U ⊆ L V ∪ R V := hUV.subset.trans hu.symm.le
  have no : ¬(L V ⊆ U ∧ R V ⊆ U) := fun ⟨h1, h3⟩ =>
    hUV.not_subset (hu ▸ Finset.union_subset h1 h3)
  rcases h.grouping.nested U hU _ hL with hdL | hsL | hsL
  · exact Or.inr (hdL.left_le_of_le_sup_left UV)
  · exact Or.inl hsL
  rcases h.grouping.nested U hU _ hR with hdR | hsR | hsR
  · exact Or.inl (hdR.left_le_of_le_sup_right UV)
  · exact Or.inr hsR
  · exact absurd ⟨hsL, hsR⟩ no

/-- The functions are constant on the annuli of the groups. -/
private theorem F_annulus (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hK : 20 * (m : ℝ) ≤ K)
    (hV : V ∈ 𝒰) (h2 : 2 ≤ V.card) (hU : U ∈ 𝒰) {x : Plane}
    (hs : s U ≤ ‖x - centre r k U‖) (ht : ‖x - centre r k U‖ ≤ t U) :
    F γ lam r k d R V x = F γ lam r k d R V (centre r k U) := by
  have dV := h.d_pos hV
  have dU := h.d_pos hU
  have K0 := h.K_pos
  obtain ⟨p, hp, pmin, ep⟩ := h.centre_eq hU
  have m1 : (1 : ℝ) ≤ m := by
    have := p.isLt
    exact_mod_cast (by omega : 1 ≤ m)
  have K20 : 20 ≤ K := h.big
  rw [ep] at hs ht ⊢
  rw [F_centre h hV h2]
  by_cases hVU : V ⊆ U
  · rw [ite_eq_right (min_not_right h hV h2 hVU pmin)]
    have dVU : d V ≤ d U := by
      rcases eq_or_ne V U with e | e
      · rw [e]
      have ss : V ⊂ U := lt_of_le_of_ne hVU e
      have ne : V ≠ Finset.univ := fun e' => ss.not_subset (e' ▸ Finset.subset_univ _)
      exact (h.grouping.inner_le_outer V hV ne).trans (outer_le_inner h.grouping hU hV ss)
    refine F_zero h hV fun q hq => ?_
    have qU : q ∈ U := hVU ((parts_ssubset h.grouping hV h2).2.2.subset hq)
    have h1 := h.grouping.dist_le_inner U hU q qU p hp
    have h3 := (h.K_d_le_s hU).trans hs
    have h4 := norm_sub_le_norm_sub_add_norm_sub x (meshCentre r (k q)) (meshCentre r (k p))
    have h5 : (m : ℝ) * d U ≤ K * d U :=
      mul_le_mul_of_nonneg_right (by linarith) dU.le
    linarith
  rcases h.grouping.nested V hV U hU with hd | hsub | hsub
  · have pV : p ∉ V := Finset.disjoint_right.1 hd hp
    rw [ite_eq_right fun hpR => pV ((parts_ssubset h.grouping hV h2).2.2.subset hpR)]
    refine F_zero h hV fun q hq => ?_
    have qV : q ∈ V := (parts_ssubset h.grouping hV h2).2.2.subset hq
    have qU : q ∉ U := Finset.disjoint_left.1 hd qV
    have neU : U ≠ Finset.univ := fun e => qU (e ▸ Finset.mem_univ _)
    have neV : V ≠ Finset.univ := fun e => pV (e ▸ Finset.mem_univ _)
    set δ := ‖meshCentre r (k q) - meshCentre r (k p)‖ with hδ
    have δ0 : 0 ≤ δ := norm_nonneg _
    have DU : D U ≤ δ := by
      have := (h.far_centre hU qU).2.2
      rwa [ep] at this
    have DV : d V ≤ δ := by
      refine (h.grouping.inner_le_outer V hV neV).trans ?_
      exact h.grouping.outer_le_dist V hV q qV p pV
    have h1 : t U ≤ δ / K :=
      (h.t_le hU neU).trans (div_le_div_of_nonneg_right DU K0.le)
    have h3 : δ / K ≤ δ / 20 := div_le_div_of_nonneg_left δ0 (by norm_num) K20
    have h4 := norm_sub_le_norm_sub_add_norm_sub (meshCentre r (k q)) x (meshCentre r (k p))
    rw [norm_sub_rev (meshCentre r (k q)) x, ← hδ] at h4
    linarith
  · exact absurd hsub hVU
  have ss : U ⊂ V := ⟨hsub, hVU⟩
  have neU : U ≠ Finset.univ := fun e => ss.not_subset (e ▸ Finset.subset_univ _)
  have h1 : t U ≤ d V / 20 := by
    refine (h.t_le hU neU).trans ?_
    refine (div_le_div_of_nonneg_right (outer_le_inner h.grouping hV hU ss) K0.le).trans ?_
    exact div_le_div_of_nonneg_left dV.le (by norm_num) K20
  rcases sub_part h hU hV h2 ss with hL | hR
  · have dis := (h.grouping.split V hV h2).2.2.1
    have pR : p ∉ R V := Finset.disjoint_left.1 dis (hL hp)
    rw [ite_eq_right pR]
    refine F_zero h hV fun q hq => ?_
    have h3 := far_right h hV h2 hq pR
    have h4 := norm_sub_le_norm_sub_add_norm_sub (meshCentre r (k p)) x (meshCentre r (k q))
    rw [norm_sub_rev (meshCentre r (k p)) x] at h4
    linarith
  · rw [ite_eq_left (hR hp)]
    exact F_one h hV (hR hp) (ht.trans (h1.trans (by linarith)))

/-- The difference of the two heights of `U` is shifted by the function of `U` only. -/
private theorem F_heights (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hU : U ∈ 𝒰)
    (hU2 : 2 ≤ U.card) (hV : V ∈ 𝒰) (h2 : 2 ≤ V.card) {i j : Fin m} (hi : i ∈ L U)
    (imin : ∀ i' ∈ L U, i ≤ i') (hj : j ∈ R U) (jmin : ∀ j' ∈ R U, j ≤ j') :
    F γ lam r k d R V (meshCentre r (k j)) - F γ lam r k d R V (meshCentre r (k i)) =
      if V = U then d U ^ γ * lam else 0 := by
  obtain ⟨-, -, dis, hu, -⟩ := h.grouping.split U hU hU2
  have RV : R V ⊆ V := (parts_ssubset h.grouping hV h2).2.2.subset
  rw [F_centre h hV h2, F_centre h hV h2]
  by_cases e : V = U
  · rw [e, ite_eq_left hj, ite_eq_right (Finset.disjoint_left.1 dis hi), ite_eq_left rfl,
      sub_zero]
  have same : j ∈ R V ↔ i ∈ R V := by
    have iU : i ∈ U := hu ▸ Finset.mem_union_left _ hi
    have jU : j ∈ U := hu ▸ Finset.mem_union_right _ hj
    rcases h.grouping.nested V hV U hU with hd | hsub | hsub
    · exact iff_of_false (fun hR => Finset.disjoint_left.1 hd (RV hR) jU)
        fun hR => Finset.disjoint_left.1 hd (RV hR) iU
    · rcases sub_part h hV hU hU2 (lt_of_le_of_ne hsub e) with hsL | hsR
      · exact iff_of_false (fun hR => Finset.disjoint_right.1 dis hj (hsL (RV hR)))
          (min_not_right h hV h2 hsL imin)
      · exact iff_of_false (min_not_right h hV h2 hsR jmin)
          fun hR => Finset.disjoint_left.1 dis hi (hsR (RV hR))
    · rcases sub_part h hU hV h2 (lt_of_le_of_ne hsub fun h => e h.symm) with hsL | hsR
      · have dis' := (h.grouping.split V hV h2).2.2.1
        exact iff_of_false (Finset.disjoint_left.1 dis' (hsL jU))
          (Finset.disjoint_left.1 dis' (hsL iU))
      · exact iff_of_true (hsR jU) (hsR iU)
  rw [ite_eq_right e]
  simp only [same, sub_self]

/-- An increment which is constant wherever the functions of the groups are constant does not
change the event of the crossings. -/
private theorem cross_invariant (h : Geometry γ ρ K b r k 𝒰 d D L R s t)
    (hK : 20 * (m : ℝ) ≤ K) (H : C(Plane, ℝ))
    (const : ∀ x y, (∀ V ∈ 𝒰, 2 ≤ V.card → F γ lam r k d R V x = F γ lam r k d R V y) →
      H x = H y) (a : Fin m) (f : C(Plane, ℝ)) :
    f + H ∈ groupCross γ r b k 𝒰 s t a ↔ f ∈ groupCross γ r b k 𝒰 s t a := by
  have rough : roughness γ (f + H : C(Plane, ℝ)) r (k a) = roughness γ f r (k a) := by
    refine dependsOnInc_roughness γ r (k a) _ _ fun x hx => ?_
    have : H x = H (meshCentre r (k a)) := by
      refine const _ _ fun V hV h2 => ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      exact F_disk h hK hV h2 a hx
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, this]
    ring
  have cross : ∀ U ∈ 𝒰, ∀ i ∈ U, (∀ j ∈ U, i ≤ j) → ∀ q : ℝ,
      (f + H ∈ crossingAt (meshCentre r (k i)) (s U) (t U) q ↔
        f ∈ crossingAt (meshCentre r (k i)) (s U) (t U) q) := by
    intro U hU i hi imin q
    obtain ⟨p, hp, pmin, ep⟩ := h.centre_eq hU
    have : p = i := le_antisymm (pmin i hi) (imin p hp)
    rw [this] at ep
    rw [← ep]
    have eq : ∀ x : Plane, s U ≤ ‖x‖ → ‖x‖ ≤ t U →
        (f + H) (centre r k U + x) - (f + H) (centre r k U) =
          f (centre r k U + x) - f (centre r k U) := by
      intro x h1 h2
      have : H (centre r k U + x) = H (centre r k U) := by
        refine const _ _ fun V hV h2' => ?_
        refine F_annulus h hK hV h2' hU ?_ ?_ <;> rwa [add_sub_cancel_left]
      rw [ContinuousMap.add_apply, ContinuousMap.add_apply, this]
      ring
    refine and_congr (crosses_congr fun x h1 h2 => ?_) (crosses_congr fun x h1 h2 => ?_) <;>
    · simp only [mem_ofPred_eq]
      rw [eq x h1 h2]
  refine and_congr (by rw [rough]) ?_
  exact forall₂_congr fun U hU => forall₂_congr fun i hi => forall_congr' fun imin =>
    forall_congr' fun _ => cross U hU i hi imin _

private theorem measurable_cross (γ r b : ℝ) (k : Fin m → Fin 2 → ℤ)
    (𝒰 : Finset (Finset (Fin m))) (s t : Finset (Fin m) → ℝ) (a : Fin m) :
    MeasurableSet (groupCross γ r b k 𝒰 s t a) := by
  have e : groupCross γ r b k 𝒰 s t a =
      {f : C(Plane, ℝ) | b ≤ roughness γ f r (k a)} ∩ ⋂ U ∈ 𝒰, ⋂ i ∈ U,
        ⋂ (_ : ∀ j ∈ U, i ≤ j), ⋂ (_ : s U < t U),
          crossingAt (meshCentre r (k i)) (s U) (t U) (-(12 * b * r ^ γ)) := by
    ext f
    simp only [groupCross, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (measurableSet_le measurable_const (measurable_roughness γ r (k a))).inter ?_
  exact MeasurableSet.biInter (to_countable _) fun U _ => MeasurableSet.biInter (to_countable _)
    fun i _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (isOpen_crossingAt _ _ _ _).measurableSet

private theorem measurable_heights (γ r b : ℝ) (k : Fin m → Fin 2 → ℤ)
    (𝒰 : Finset (Finset (Fin m))) (L R : Finset (Fin m) → Finset (Fin m)) :
    MeasurableSet (groupHeights γ r b k 𝒰 L R) := by
  have e : groupHeights γ r b k 𝒰 L R =
      ⋂ U ∈ 𝒰, ⋂ (_ : 2 ≤ U.card), ⋂ i ∈ L U, ⋂ (_ : ∀ i' ∈ L U, i ≤ i'),
        ⋂ j ∈ R U, ⋂ (_ : ∀ j' ∈ R U, j ≤ j'),
          {f : C(Plane, ℝ) | |f (meshCentre r (k j)) - f (meshCentre r (k i))| ≤
            12 * b * r ^ γ} := by
    ext f
    simp only [groupHeights, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine (isClosed_biInter fun U _ => isClosed_iInter fun _ => isClosed_biInter fun i _ =>
    isClosed_iInter fun _ => isClosed_biInter fun j _ => isClosed_iInter fun _ => ?_).measurableSet
  exact isClosed_le (((continuous_eval_const _).sub (continuous_eval_const _)).abs)
    continuous_const

/-- The standard normal law gives an interval at most its length. -/
private theorem gauss_interval (u l : ℝ) : gaussianReal 0 1 (Icc u (u + l)) ≤ ENNReal.ofReal l := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have le1 : ∀ x, gaussianPDF 0 1 x ≤ 1 := fun x => by
    rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
    have h1 : (1 : ℝ) ≤ √(2 * Real.pi * (1 : NNReal)) := by
      rw [Real.one_le_sqrt, NNReal.coe_one, mul_one]
      linarith [Real.two_le_pi]
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * (1 : NNReal))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
      positivity
    exact (mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) h2).trans
      (inv_le_one_of_one_le₀ h1)
  refine (lintegral_mono le1).trans_eq ?_
  rw [setLIntegral_one, Real.volume_Icc, add_sub_cancel_left]

/-- If an event does not see the shift, and another one confines every coordinate of the shift to
an interval, then the probability of both is at most the product. -/
private theorem shift_bound {n : ℕ} (ν : Measure C(Plane, ℝ)) [IsProbabilityMeasure ν]
    (H : (Fin n → ℝ) → C(Plane, ℝ)) (Hc : Continuous H) (E S : Set C(Plane, ℝ))
    (Em : MeasurableSet E) (Sm : MeasurableSet S) (inv : ∀ f g, f + H g ∈ E ↔ f ∈ E)
    (ℓ : Fin n → ℝ) (ℓ0 : ∀ j, 0 ≤ ℓ j)
    (box : ∀ f j, ∃ α : ℝ, ∀ g, f + H g ∈ S → g j ∈ Icc α (α + ℓ j)) :
    ((ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map fun q => q.1 + H q.2) (E ∩ S) ≤
      ((ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map fun q => q.1 + H q.2) E *
        ENNReal.ofReal (∏ j, ℓ j) := by
  set π := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set T : C(Plane, ℝ) × (Fin n → ℝ) → C(Plane, ℝ) := fun q => q.1 + H q.2 with hT
  have Tm : Measurable T := by
    have : Continuous T := continuous_fst.add (Hc.comp continuous_snd)
    exact this.measurable
  have PE : (ν.prod π).map T E = ν E := by
    rw [Measure.map_apply Tm Em]
    have : T ⁻¹' E = E ×ˢ univ := by
      ext q
      simp only [mem_preimage, mem_prod, mem_univ, and_true]
      exact inv q.1 q.2
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  rw [PE, Measure.map_apply Tm (Em.inter Sm), Measure.prod_apply (Tm (Em.inter Sm))]
  set B : ℝ≥0∞ := ENNReal.ofReal (∏ j, ℓ j) with hB
  have slice : ∀ f, π (Prod.mk f ⁻¹' (T ⁻¹' (E ∩ S))) ≤ E.indicator (fun _ => B) f := by
    intro f
    by_cases hf : f ∈ E
    swap
    · have : Prod.mk f ⁻¹' (T ⁻¹' (E ∩ S)) = ∅ :=
        eq_empty_of_forall_notMem fun g hg => hf ((inv f g).1 hg.1)
      rw [this, measure_empty]
      exact zero_le
    rw [indicator_of_mem hf]
    choose α hα using box f
    have sub : Prod.mk f ⁻¹' (T ⁻¹' (E ∩ S)) ⊆ univ.pi fun j => Icc (α j) (α j + ℓ j) :=
      fun g hg j _ => hα j g hg.2
    refine (measure_mono sub).trans ?_
    rw [Measure.pi_pi]
    refine (Finset.prod_le_prod₀ (fun _ _ => zero_le)
      fun j _ => gauss_interval (α j) (ℓ j)).trans_eq ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => ℓ0 j]
  refine (lintegral_mono slice).trans_eq ?_
  rw [lintegral_indicator_const Em, mul_comm]

/-- The interval for one coordinate: the difference of the two heights of its group. -/
private theorem heights_box (h : Geometry γ ρ K b r k 𝒰 d D L R s t) {n : ℕ}
    (e : Fin n → Finset (Fin m)) (inj : Function.Injective e)
    (mem : ∀ j, e j ∈ 𝒰 ∧ 2 ≤ (e j).card) {cN : ℝ} (cN0 : 0 < cN) (lam0 : 0 < lam)
    (H : C(Plane, ℝ)) (g : Fin n → ℝ)
    (Hsub : ∀ x y, H x - H y =
      cN * ∑ j, g j * (F γ lam r k d R (e j) x - F γ lam r k d R (e j) y))
    (f : C(Plane, ℝ)) (j : Fin n) {p q : Fin m} (hp : p ∈ L (e j))
    (pmin : ∀ i ∈ L (e j), p ≤ i) (hq : q ∈ R (e j)) (qmin : ∀ i ∈ R (e j), q ≤ i)
    (hS : f + H ∈ groupHeights γ r b k 𝒰 L R) :
    g j ∈ Icc ((-(12 * b * r ^ γ) - (f (meshCentre r (k q)) - f (meshCentre r (k p)))) /
        (cN * (d (e j) ^ γ * lam)))
      ((-(12 * b * r ^ γ) - (f (meshCentre r (k q)) - f (meshCentre r (k p)))) /
        (cN * (d (e j) ^ γ * lam)) + 24 / (cN * lam) * b * (r / d (e j)) ^ γ) := by
  obtain ⟨hU, hU2⟩ := mem j
  have dU := h.d_pos hU
  have r0 := h.r_pos
  have dg : 0 < d (e j) ^ γ := Real.rpow_pos_of_pos dU _
  set A : ℝ := cN * (d (e j) ^ γ * lam) with hA
  have A0 : 0 < A := by positivity
  set δ := f (meshCentre r (k q)) - f (meshCentre r (k p)) with hδ
  have h1 := hS _ hU hU2 p hp pmin q hq qmin
  have h3 : H (meshCentre r (k q)) - H (meshCentre r (k p)) = g j * A := by
    rw [Hsub, Finset.sum_eq_single j]
    · rw [F_heights (lam := lam) h hU hU2 hU hU2 hp pmin hq qmin, ite_eq_left rfl, hA]
      ring
    · intro i _ hij
      rw [F_heights (lam := lam) h hU hU2 (mem i).1 (mem i).2 hp pmin hq qmin,
        ite_eq_right (fun c => hij (inj c)), mul_zero]
    · exact fun c => absurd (Finset.mem_univ j) c
  have h2 : (f + H) (meshCentre r (k q)) - (f + H) (meshCentre r (k p)) = δ + g j * A := by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, ← h3, hδ]
    ring
  rw [h2, abs_le] at h1
  have h4 : 24 / (cN * lam) * b * (r / d (e j)) ^ γ * A = 24 * b * r ^ γ := by
    rw [Real.div_rpow r0.le dU.le, hA]
    field_simp
  constructor
  · rw [div_le_iff₀ A0]
    linarith
  · rw [div_add' _ _ _ A0.ne', le_div_iff₀ A0]
    linarith

end Several

open Several

/-- (7.11), proof of Lemma 7.4: the probability that all crossings occur and the heights at the
centres agree. -/
theorem GroupsAgree.proof : GroupsAgree.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ m hm ρ hρ
  set b₀ : ℝ := min γ (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min hγ.1 (sub_pos.2 hγ.2)
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨c, c0, hcoord⟩ := IndependentCoordinates.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨lam, l0, hlam⟩ := exists_factor SobolevTools.proof m
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set N : ℕ := 2 ^ m with hN
  have N1 : 1 ≤ N := Nat.one_le_two_pow
  set cN : ℝ := c / √N with hcN
  have cN0 : 0 < cN := div_pos c0 (Real.sqrt_pos.2 (Nat.cast_pos.2 N1))
  refine ⟨20 * m, by linarith, fun K hK => ⟨24 / (cN * lam), by positivity, ?_⟩⟩
  intro Ω _ P _ ψ hψ r hr k sep 𝒰 d D L R hG b hb s t hR a
  have r0 : 0 < r := by
    obtain ⟨n, rfl⟩ := hr
    positivity
  have geo : Geometry γ ρ K b r k 𝒰 d D L R s t :=
    ⟨hG, hR, r0, hb, hγ.1, by linarith, by linarith, fun i j hij => (sep i j hij).1⟩
  have b0 : 0 < b := lt_of_lt_of_le one_pos hb
  set 𝒰₂ := 𝒰.filter fun U => 2 ≤ U.card with h𝒰₂
  set n := 𝒰₂.card with hn
  set e : Fin n ≃ 𝒰₂ := 𝒰₂.equivFin.symm with he
  have mem : ∀ j, (e j).1 ∈ 𝒰 ∧ 2 ≤ (e j).1.card := fun j => Finset.mem_filter.1 (e j).2
  set G : Fin n → C(Plane, ℝ) := fun j =>
    ⟨F γ lam r k d R (e j).1, (bumpSum_smooth _ _ _ _ _).continuous⟩ with hGdef
  have card : n ≤ N := by
    refine (Finset.card_le_univ 𝒰₂).trans_eq ?_
    rw [Fintype.card_finset, Fintype.card_fin]
  have few : ∀ z, {j | z ∈ tsupport (G j)}.ncard ≤ N := fun z => by
    refine le_trans ?_ card
    refine (Set.ncard_le_ncard (subset_univ _) finite_univ).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨ν, hν, -, law⟩ := hcoord γ hγb n N G N1 (fun j => bumpSum_smooth _ _ _ _ _)
    (fun j => bumpSum_compact _ _ (geo.d_pos (mem j).1) _ _)
    (fun j => hlam γ hγ _ (geo.d_pos (mem j).1) _ _) few
  have hlaw := law Ω P ψ hψ
  have ψm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  set H : (Fin n → ℝ) → C(Plane, ℝ) := fun g =>
    cN • ∑ j, g j • (G j - ContinuousMap.const _ (G j 0)) with hH
  have Hc : Continuous H := by
    rw [hH]
    fun_prop
  have Hap : ∀ g x, H g x = cN * ∑ j, g j * (G j x - G j 0) := fun g x => by
    simp only [hH, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.sub_apply, ContinuousMap.const_apply, smul_eq_mul]
  have Hsub : ∀ g x y, H g x - H g y = cN * ∑ j, g j * (F γ lam r k d R (e j).1 x -
      F γ lam r k d R (e j).1 y) := fun g x y => by
    rw [Hap, Hap, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change g j * (F γ lam r k d R (e j).1 x - G j 0) -
      g j * (F γ lam r k d R (e j).1 y - G j 0) = _
    ring
  have inv : ∀ f g, f + H g ∈ groupCross γ r b k 𝒰 s t a ↔
      f ∈ groupCross γ r b k 𝒰 s t a := fun f g => by
    refine cross_invariant (lam := lam) geo hK (H g) (fun x y hxy => ?_) a f
    refine sub_eq_zero.1 ?_
    rw [Hsub]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [hxy _ (mem j).1 (mem j).2, sub_self, mul_zero]
  have Em := measurable_cross γ r b k 𝒰 s t a
  have Hm := measurable_heights γ r b k 𝒰 L R
  set C : ℝ := 24 / (cN * lam) with hC
  have C0 : 0 < C := by positivity
  set ℓ : Fin n → ℝ := fun j => C * b * (r / d (e j).1) ^ γ with hℓ
  have ℓ0 : ∀ j, 0 ≤ ℓ j := fun j => by
    have := geo.d_pos (mem j).1
    exact mul_nonneg (mul_nonneg C0.le b0.le) (Real.rpow_nonneg (div_nonneg r0.le this.le) _)
  have box : ∀ f j, ∃ α : ℝ, ∀ g, f + H g ∈ groupHeights γ r b k 𝒰 L R →
      g j ∈ Icc α (α + ℓ j) := by
    intro f j
    obtain ⟨hU, hU2⟩ := mem j
    obtain ⟨hL, hRm, -, -, -⟩ := hG.split _ hU hU2
    obtain ⟨p, hp, pmin, -⟩ := geo.centre_eq hL
    obtain ⟨q, hq, qmin, -⟩ := geo.centre_eq hRm
    exact ⟨_, fun g hg => heights_box (lam := lam) geo (fun j => (e j).1)
      (fun i j h => e.injective (Subtype.ext h)) mem cN0 l0 (H g) g (Hsub g) f j hp pmin hq qmin hg⟩
  have prod : ∏ j, ℓ j = ∏ U ∈ 𝒰₂, C * b * (r / d U) ^ γ := by
    rw [← Finset.prod_coe_sort 𝒰₂]
    exact e.prod_comp fun U : 𝒰₂ => C * b * (r / d U.1) ^ γ
  have meas : ∀ S : Set C(Plane, ℝ), MeasurableSet S → P {ω | ψ ω ∈ S} =
      ((ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map fun q => q.1 + H q.2) S := by
    intro S Sm
    change P (ψ ⁻¹' S) = _
    rw [← Measure.map_apply ψm Sm, hlaw]
  have main := shift_bound ν H Hc _ _ Em Hm inv ℓ ℓ0 box
  rw [prod, ← meas _ Em, ← meas _ (Em.inter Hm)] at main
  exact main

end PlanarASD
