module

public import PlanarASD.Defs.Groups

/-! Facts on the groups of the proof of Lemma 7.4 (`ManySquares.Stmt`): the numbers `d_U` are
monotone in the group, and the products (7.7) over all groups. -/

public section

open Set

namespace PlanarASD.Several

variable {m : ℕ} {z : Fin m → Plane} {r : ℝ} {𝒰 : Finset (Finset (Fin m))}
  {d D : Finset (Fin m) → ℝ} {L R : Finset (Fin m) → Finset (Fin m)}

/-- The two parts of a group are groups and are smaller than the group. -/
theorem parts_ssubset (h : IsTreeGrouping z r 𝒰 d D L R) {U : Finset (Fin m)} (hU : U ∈ 𝒰)
    (h2 : 2 ≤ U.card) : (L U ∈ 𝒰 ∧ L U ⊂ U) ∧ (R U ∈ 𝒰 ∧ R U ⊂ U) := by
  obtain ⟨hL, hR, dis, hu, -⟩ := h.split U hU h2
  have sL : L U ⊆ U := Finset.subset_union_left.trans hu.le
  have sR : R U ⊆ U := Finset.subset_union_right.trans hu.le
  obtain ⟨i, hi⟩ := h.nonempty _ hL
  obtain ⟨j, hj⟩ := h.nonempty _ hR
  refine ⟨⟨hL, sL, fun e => ?_⟩, hR, sR, fun e => ?_⟩
  · exact Finset.disjoint_left.1 dis (e (sR hj)) hj
  · exact Finset.disjoint_left.1 dis hi (e (sL hi))

/-- A smaller group is united with another one before the larger group is formed. -/
theorem outer_le_inner (h : IsTreeGrouping z r 𝒰 d D L R) {U V : Finset (Fin m)} (hU : U ∈ 𝒰)
    (hV : V ∈ 𝒰) (hVU : V ⊂ U) : D V ≤ d U := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    have Vne := h.nonempty V hV
    have h2 : 2 ≤ U.card := by
      have := Finset.card_lt_card hVU
      have := Vne.card_pos
      omega
    obtain ⟨⟨hL, sL⟩, hR, sR⟩ := parts_ssubset h hU h2
    obtain ⟨-, -, -, hu, -⟩ := h.split U hU h2
    obtain ⟨oL, oR⟩ := h.outer_split U hU h2
    -- `V` lies in one of the two parts
    have key : V ⊆ L U ∨ V ⊆ R U := by
      by_contra hc
      rw [not_or] at hc
      have inc : ∀ W ∈ 𝒰, ¬V ⊆ W → ¬Disjoint V W → W ⊆ V := fun W hW h1 h3 =>
        ((h.nested V hV W hW).resolve_left h3).resolve_left h1
      have meet : ∀ W W' : Finset (Fin m), W ∪ W' = U → ¬V ⊆ W' → ¬Disjoint V W := by
        intro W W' e h1 dis
        refine h1 fun x hx => ?_
        have := hVU.subset hx
        rw [← e, Finset.mem_union] at this
        exact this.resolve_left (Finset.disjoint_left.1 dis hx)
      have a := inc _ hL hc.1 (meet _ _ hu hc.2)
      have b := inc _ hR hc.2 (meet _ _ ((Finset.union_comm _ _).trans hu) hc.1)
      exact hVU.not_subset (hu.symm.le.trans (Finset.union_subset a b))
    have step : ∀ W ∈ 𝒰, W ⊂ U → D W = d U → V ⊆ W → D V ≤ d U := by
      intro W hW sW oW hVW
      rcases eq_or_ssubset_of_subset hVW with rfl | hlt
      · exact oW.le
      have hne : W ≠ Finset.univ := fun e =>
        sW.not_subset (e ▸ Finset.subset_univ _)
      exact (ih W sW hW hlt).trans ((h.inner_le_outer W hW hne).trans oW.le)
    rcases key with k | k
    exacts [step _ hL sL oL k, step _ hR sR oR k]

/-- With `K r ≤ |z_i - z_j|` and `m ≤ K` every number `d_U` is at least `r`. -/
theorem le_inner (h : IsTreeGrouping z r 𝒰 d D L R) (hr : 0 < r) {K : ℝ} (hK : (m : ℝ) ≤ K)
    (sep : ∀ i j, i ≠ j → K * r ≤ ‖z i - z j‖) {U : Finset (Fin m)} (hU : U ∈ 𝒰) : r ≤ d U := by
  rcases Nat.lt_or_ge U.card 2 with h1 | h2
  · have : U.card = 1 := by
      have := (h.nonempty U hU).card_pos
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 this
    exact (h.inner_singleton i).ge
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  have h3 := (sep i j hij).trans (h.dist_le_inner U hU i hi j hj)
  have m2 : (2 : ℝ) ≤ m := by
    exact_mod_cast h2.trans ((Finset.card_le_univ U).trans_eq (Fintype.card_fin m))
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have h4 : (m - 1) * r ≤ (m - 1) * d U :=
    (mul_le_mul_of_nonneg_right (by linarith) hr.le).trans h3
  exact le_of_mul_le_mul_left h4 m1

theorem outer_pos (h : IsTreeGrouping z r 𝒰 d D L R) (hr : 0 < r) (hd : ∀ U ∈ 𝒰, r ≤ d U)
    {U : Finset (Fin m)} (hU : U ∈ 𝒰) : 0 < D U := by
  by_cases e : U = Finset.univ
  · rw [e, h.outer_univ]
    exact one_pos
  exact hr.trans_le ((hd U hU).trans (h.inner_le_outer U hU e))

/-- The product of the numbers `d_U` over all groups. -/
theorem prod_inner (h : IsTreeGrouping z r 𝒰 d D L R) :
    ∏ U ∈ 𝒰, d U = r ^ m * ∏ U ∈ 𝒰 with 2 ≤ U.card, d U := by
  have e : (𝒰.filter fun U => ¬2 ≤ U.card) = Finset.univ.image fun i => {i} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hU, h2⟩
      have : U.card = 1 := by
        have := (h.nonempty U hU).card_pos
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 this
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨h.singleton_mem i, by simp⟩
  have s : ∏ U ∈ 𝒰 with ¬2 ≤ U.card, d U = r ^ m := by
    rw [e, Finset.prod_image fun a _ b _ hab => Finset.singleton_injective hab]
    simp only [h.inner_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_filter_mul_prod_filter_not 𝒰 (fun U => 2 ≤ U.card), s, mul_comm]

/-- The product of the numbers `d_Û` over all groups: every group with two parts occurs twice. -/
theorem prod_outer (h : IsTreeGrouping z r 𝒰 d D L R) :
    ∏ U ∈ 𝒰, D U = ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ 2 := by
  set N := 𝒰.filter fun U => 2 ≤ U.card with hN
  have memN : ∀ V, V ∈ N ↔ V ∈ 𝒰 ∧ 2 ≤ V.card := fun V => Finset.mem_filter
  have e : (N.biUnion fun V => {L V, R V}) = 𝒰.erase Finset.univ := by
    ext U
    simp only [Finset.mem_biUnion, memN, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    constructor
    · rintro ⟨V, ⟨hV, h2⟩, hUV⟩
      obtain ⟨⟨hL, sL⟩, hR, sR⟩ := parts_ssubset h hV h2
      have key : ∀ W, W ⊂ V → W ≠ Finset.univ := fun W sW eW =>
        sW.not_subset (eW ▸ Finset.subset_univ _)
      rcases hUV with rfl | rfl
      exacts [⟨key _ sL, hL⟩, ⟨key _ sR, hR⟩]
    · rintro ⟨hne, hU⟩
      obtain ⟨V, ⟨hV, h2, hUV⟩, -⟩ := h.parent U hU hne
      exact ⟨V, ⟨hV, h2⟩, hUV⟩
  have dis : (N : Set (Finset (Fin m))).PairwiseDisjoint fun V => ({L V, R V} : Finset _) := by
    intro V hV W hW hne
    refine Finset.disjoint_left.2 fun U h1 h2 => hne ?_
    obtain ⟨hV, v2⟩ := (memN V).1 hV
    obtain ⟨hW, w2⟩ := (memN W).1 hW
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have child : ∀ V ∈ 𝒰, 2 ≤ V.card → U = L V ∨ U = R V → U ∈ 𝒰 ∧ U ≠ Finset.univ := by
      intro V hV v2 hUV
      obtain ⟨⟨hL, sL⟩, hR, sR⟩ := parts_ssubset h hV v2
      have key : ∀ W, W ⊂ V → W ≠ Finset.univ := fun W sW eW =>
        sW.not_subset (eW ▸ Finset.subset_univ _)
      rcases hUV with rfl | rfl
      exacts [⟨hL, key _ sL⟩, ⟨hR, key _ sR⟩]
    obtain ⟨hU, ne⟩ := child V hV v2 h1
    obtain ⟨X, -, uniq⟩ := h.parent U hU ne
    exact (uniq V ⟨hV, v2, h1⟩).trans (uniq W ⟨hW, w2, h2⟩).symm
  have pair : ∀ V ∈ N, ∏ U ∈ ({L V, R V} : Finset _), D U = d V ^ 2 := by
    intro V hV
    obtain ⟨hV, v2⟩ := (memN V).1 hV
    obtain ⟨hL, -, dLR, -⟩ := h.split V hV v2
    have ne : L V ≠ R V := fun e => by
      obtain ⟨i, hi⟩ := h.nonempty _ hL
      exact Finset.disjoint_left.1 dLR hi (e ▸ hi)
    obtain ⟨oL, oR⟩ := h.outer_split V hV v2
    rw [Finset.prod_pair ne, oL, oR, sq]
  rw [← Finset.mul_prod_erase 𝒰 D h.univ_mem, h.outer_univ, one_mul, ← e,
    Finset.prod_biUnion dis]
  exact Finset.prod_congr rfl pair

end PlanarASD.Several
