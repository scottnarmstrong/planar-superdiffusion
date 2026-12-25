module

public import PlanarASD.Statements.Counting.Several
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! The groups of the centres (`Groups.Stmt`), proof of Lemma 7.4. Two groups of minimal distance
are united until one group is left. The induction carries the groups that occur, the groups that are
present, and the forest of the edges. -/

public section

open Set

namespace PlanarASD

namespace Several

variable {m : ℕ}

/-- `i` and `j` belong to the same present group. -/
private def SameBlock (π : Finset (Finset (Fin m))) (i j : Fin m) : Prop := ∃ B ∈ π, i ∈ B ∧ j ∈ B

/-- The state of the procedure: the present groups `π`, all groups `H` that have occurred, their
numbers, and the forest of the edges. -/
private structure State (z : Fin m → Plane) (r : ℝ) (π H : Finset (Finset (Fin m)))
    (d : Finset (Fin m) → ℝ) (L R : Finset (Fin m) → Finset (Fin m))
    (τ : SimpleGraph (Fin m)) : Prop where
  sub : π ⊆ H
  nonempty : ∀ U ∈ H, U.Nonempty
  disj : ∀ U ∈ π, ∀ V ∈ π, U ≠ V → Disjoint U V
  cover : ∀ i, ∃ B ∈ π, i ∈ B
  singleton_mem : ∀ i, {i} ∈ H
  inBlock : ∀ U ∈ H, ∃ B ∈ π, U ⊆ B
  nested : ∀ U ∈ H, ∀ V ∈ H, Disjoint U V ∨ U ⊆ V ∨ V ⊆ U
  split : ∀ U ∈ H, 2 ≤ U.card → L U ∈ H ∧ R U ∈ H ∧ Disjoint (L U) (R U) ∧ L U ∪ R U = U ∧
    ∃ i ∈ L U, ∀ j ∈ U, i ≤ j
  parent : ∀ U ∈ H, U ∉ π → ∃! V, V ∈ H ∧ 2 ≤ V.card ∧ (U = L V ∨ U = R V)
  noParent : ∀ U ∈ π, ∀ V ∈ H, 2 ≤ V.card → U ≠ L V ∧ U ≠ R V
  inner : ∀ i, d {i} = r
  ge : ∀ U ∈ H, r ≤ d U
  mono : ∀ V ∈ H, 2 ≤ V.card → d (L V) ≤ d V ∧ d (R V) ≤ d V
  outerBlock : ∀ B ∈ π, ∀ i ∈ B, ∀ j ∉ B, ∀ V ∈ H, d V ≤ ‖z i - z j‖
  outerChild : ∀ V ∈ H, 2 ≤ V.card → ∀ U, U = L V ∨ U = R V → ∀ i ∈ U, ∀ j ∉ U, d V ≤ ‖z i - z j‖
  diam : ∀ U ∈ H, ∀ i ∈ U, ∀ j ∈ U, ‖z i - z j‖ ≤ ((U.card : ℝ) - 1) * d U
  acyclic : τ.IsAcyclic
  reach : ∀ i j, τ.Reachable i j ↔ SameBlock π i j
  weight : ∀ w : ℝ → ℝ, ∏ U ∈ H with 2 ≤ U.card, w (d U) =
    treeWeight τ fun i j => w ‖z i - z j‖

variable {z : Fin m → Plane} {r : ℝ} {π H : Finset (Finset (Fin m))} {d : Finset (Fin m) → ℝ}
  {L R : Finset (Fin m) → Finset (Fin m)} {τ : SimpleGraph (Fin m)}

private theorem block_eq (h : State z r π H d L R τ) {B B' : Finset (Fin m)} (hB : B ∈ π)
    (hB' : B' ∈ π) {i : Fin m} (hi : i ∈ B) (hi' : i ∈ B') : B = B' := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.disj B hB B' hB' hne) hi hi'

/-- `treeWeight` as a product over any finite set that lists the edges. -/
private theorem treeWeight_eq (τ : SimpleGraph (Fin m)) (w : Fin m → Fin m → ℝ)
    (s : Finset (Fin m × Fin m)) (hs : ∀ e, e ∈ s ↔ e.1 < e.2 ∧ τ.Adj e.1 e.2) :
    treeWeight τ w = ∏ e ∈ s, w e.1 e.2 := by
  classical
  unfold treeWeight
  refine Finset.prod_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, hs]
  simp

private theorem initial (z : Fin m → Plane) (r : ℝ)
    (hsep : ∀ i j, i ≠ j → r ≤ ‖z i - z j‖) :
    State z r (Finset.univ.image fun i => {i}) (Finset.univ.image fun i => {i}) (fun _ => r)
      (fun _ => ∅) (fun _ => ∅) ⊥ := by
  have mem : ∀ U : Finset (Fin m), U ∈ Finset.univ.image (fun i => ({i} : Finset (Fin m))) ↔
      ∃ i, U = {i} := fun U => by simp [eq_comm]
  have card : ∀ U ∈ Finset.univ.image (fun i => ({i} : Finset (Fin m))), ¬ 2 ≤ U.card := by
    intro U hU
    obtain ⟨i, rfl⟩ := (mem U).1 hU
    simp
  refine
    { sub := Finset.Subset.refl _
      nonempty := fun U hU => ?_
      disj := fun U hU V hV hne => ?_
      cover := fun i => ⟨{i}, (mem _).2 ⟨i, rfl⟩, Finset.mem_singleton_self i⟩
      singleton_mem := fun i => (mem _).2 ⟨i, rfl⟩
      inBlock := fun U hU => ⟨U, hU, Finset.Subset.refl _⟩
      nested := fun U hU V hV => ?_
      split := fun U hU h2 => absurd h2 (card U hU)
      parent := fun U hU hU' => absurd hU hU'
      noParent := fun _ _ V hV h2 => absurd h2 (card V hV)
      inner := fun _ => rfl
      ge := fun _ _ => le_rfl
      mono := fun V hV h2 => absurd h2 (card V hV)
      outerBlock := fun B hB i hi j hj V _ => ?_
      outerChild := fun V hV h2 => absurd h2 (card V hV)
      diam := fun U hU i hi j hj => ?_
      acyclic := SimpleGraph.isAcyclic_bot
      reach := fun i j => ?_
      weight := fun w => ?_ }
  · obtain ⟨i, rfl⟩ := (mem U).1 hU
    exact Finset.singleton_nonempty i
  · obtain ⟨i, rfl⟩ := (mem U).1 hU
    obtain ⟨j, rfl⟩ := (mem V).1 hV
    exact Finset.disjoint_singleton.2 fun e => hne (e ▸ rfl)
  · obtain ⟨i, rfl⟩ := (mem U).1 hU
    obtain ⟨j, rfl⟩ := (mem V).1 hV
    by_cases e : i = j
    · exact Or.inr (Or.inl (e ▸ Finset.Subset.refl _))
    · exact Or.inl (Finset.disjoint_singleton.2 e)
  · obtain ⟨k, rfl⟩ := (mem B).1 hB
    refine hsep i j fun e => hj ?_
    rwa [← e]
  · obtain ⟨k, rfl⟩ := (mem U).1 hU
    rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj]
    simp
  · rw [SimpleGraph.reachable_bot]
    constructor
    · rintro rfl
      exact ⟨{i}, (mem _).2 ⟨i, rfl⟩, Finset.mem_singleton_self i, Finset.mem_singleton_self i⟩
    · rintro ⟨B, hB, hi, hj⟩
      obtain ⟨k, rfl⟩ := (mem B).1 hB
      rw [Finset.mem_singleton.1 hi, Finset.mem_singleton.1 hj]
  · rw [Finset.filter_false_of_mem card, Finset.prod_empty,
      treeWeight_eq ⊥ _ ∅ (fun e => by simp), Finset.prod_empty]

/-- One step: two present groups of minimal distance are united. -/
private theorem step (hsep : ∀ i j, i ≠ j → r ≤ ‖z i - z j‖) (h : State z r π H d L R τ)
    (hπ : 2 ≤ π.card) : ∃ (π' H' : Finset (Finset (Fin m))) (d' : Finset (Fin m) → ℝ)
      (L' R' : Finset (Fin m) → Finset (Fin m)) (τ' : SimpleGraph (Fin m)),
      State z r π' H' d' L' R' τ' ∧ π'.card < π.card := by
  classical
  -- the two nearest groups
  set S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => ¬SameBlock π p.1 p.2 with hS
  have Sne : S.Nonempty := by
    obtain ⟨B, hB, B', hB', hne⟩ := Finset.one_lt_card.1 hπ
    obtain ⟨i, hi⟩ := h.nonempty B (h.sub hB)
    obtain ⟨j, hj⟩ := h.nonempty B' (h.sub hB')
    refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rintro ⟨C, hC, hiC, hjC⟩
    exact hne ((block_eq h hB hC hi hiC).trans (block_eq h hC hB' hjC hj))
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := S.exists_min_image (fun p => ‖z p.1 - z p.2‖) Sne
  have nsame : ¬SameBlock π a b := (Finset.mem_filter.1 hab).2
  obtain ⟨A, hA, haA⟩ := h.cover a
  obtain ⟨B, hB, hbB⟩ := h.cover b
  have hAB : A ≠ B := fun e => nsame ⟨A, hA, haA, e ▸ hbB⟩
  have dAB : Disjoint A B := h.disj A hA B hB hAB
  set t := ‖z a - z b‖ with ht
  have tmin : ∀ i j, ¬SameBlock π i j → t ≤ ‖z i - z j‖ := fun i j hij =>
    hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  have td : ∀ V ∈ H, d V ≤ t := fun V hV =>
    h.outerBlock A hA a haA b (Finset.disjoint_right.1 dAB hbB) V hV
  have hrt : r ≤ t := hsep a b fun e => nsame ⟨A, hA, haA, e ▸ haA⟩
  set C := A ∪ B with hC
  have Cne : C.Nonempty := ⟨a, Finset.mem_union_left _ haA⟩
  have Ccard : C.card = A.card + B.card := Finset.card_union_of_disjoint dAB
  have Apos : 1 ≤ A.card := Finset.card_pos.2 ⟨a, haA⟩
  have Bpos : 1 ≤ B.card := Finset.card_pos.2 ⟨b, hbB⟩
  have C2 : 2 ≤ C.card := by omega
  have CH : C ∉ H := by
    intro hCH
    obtain ⟨W, hW, hCW⟩ := h.inBlock C hCH
    have e1 := block_eq h hA hW haA (hCW (Finset.mem_union_left _ haA))
    have e2 := block_eq h hB hW hbB (hCW (Finset.mem_union_right _ hbB))
    exact hAB (e1.trans e2.symm)
  have neC : ∀ V ∈ H, V ≠ C := fun V hV e => CH (e ▸ hV)
  -- the two parts in the order of their smallest indices
  obtain ⟨A₁, A₂, h1, h2, h12, hu, hmin1⟩ : ∃ A₁ A₂ : Finset (Fin m), A₁ ∈ π ∧ A₂ ∈ π ∧
      Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = C ∧ ∃ i ∈ A₁, ∀ j ∈ C, i ≤ j := by
    have i0 := C.min'_mem Cne
    have le : ∀ j ∈ C, C.min' Cne ≤ j := fun j hj => C.min'_le j hj
    rcases Finset.mem_union.1 i0 with h0 | h0
    · exact ⟨A, B, hA, hB, dAB, rfl, _, h0, le⟩
    · exact ⟨B, A, hB, hA, dAB.symm, Finset.union_comm _ _, _, h0, le⟩
  have parts : ∀ U, U = A₁ ∨ U = A₂ → U = A ∨ U = B := by
    intro U hU
    have key : ∀ W ∈ π, W ⊆ C → W = A ∨ W = B := by
      intro W hW hWC
      obtain ⟨i, hi⟩ := h.nonempty W (h.sub hW)
      rcases Finset.mem_union.1 (hWC hi) with h' | h'
      · exact Or.inl (block_eq h hW hA hi h')
      · exact Or.inr (block_eq h hW hB hi h')
    rcases hU with rfl | rfl
    · exact key _ h1 (hu ▸ Finset.subset_union_left)
    · exact key _ h2 (hu ▸ Finset.subset_union_right)
  have parts' : ∀ U, U = A ∨ U = B → U = A₁ ∨ U = A₂ := by
    intro U hU
    have key : ∀ W ∈ π, ∀ i ∈ W, i ∈ C → W = A₁ ∨ W = A₂ := by
      intro W hW i hi hiC
      rw [← hu] at hiC
      rcases Finset.mem_union.1 hiC with h' | h'
      · exact Or.inl (block_eq h hW h1 hi h')
      · exact Or.inr (block_eq h hW h2 hi h')
    rcases hU with rfl | rfl
    · exact key _ hA a haA (Finset.mem_union_left _ haA)
    · exact key _ hB b hbB (Finset.mem_union_right _ hbB)
  set π' := insert C ((π.erase A).erase B) with hπ'
  set H' := insert C H with hH'
  set d' := Function.update d C t with hd'
  set L' := Function.update L C A₁ with hL'
  set R' := Function.update R C A₂ with hR'
  set τ' := τ ⊔ SimpleGraph.edge a b with hτ'
  have mπ : ∀ U, U ∈ π' ↔ U = C ∨ (U ∈ π ∧ U ≠ A ∧ U ≠ B) := fun U => by
    simp only [hπ', Finset.mem_insert, Finset.mem_erase]
    tauto
  have dold : ∀ V ∈ H, d' V = d V := fun V hV => Function.update_of_ne (neC V hV) _ _
  have Lold : ∀ V ∈ H, L' V = L V := fun V hV => Function.update_of_ne (neC V hV) _ _
  have Rold : ∀ V ∈ H, R' V = R V := fun V hV => Function.update_of_ne (neC V hV) _ _
  have dC : d' C = t := Function.update_self _ _ _
  have LC : L' C = A₁ := Function.update_self _ _ _
  have RC : R' C = A₂ := Function.update_self _ _ _
  have CH' : ∀ U, U ∈ H' ↔ U = C ∨ U ∈ H := fun U => Finset.mem_insert
  have sameC : ∀ i ∈ C, ∀ j ∉ C, ¬SameBlock π i j := by
    rintro i hi j hj ⟨W, hW, hiW, hjW⟩
    rcases Finset.mem_union.1 hi with h' | h'
    · obtain rfl := block_eq h hW hA hiW h'
      exact hj (Finset.mem_union_left _ hjW)
    · obtain rfl := block_eq h hW hB hiW h'
      exact hj (Finset.mem_union_right _ hjW)
  -- the children of old groups are old
  have chold : ∀ V ∈ H, 2 ≤ V.card → ∀ U, U = L V ∨ U = R V → U ∈ H := by
    rintro V hV h2V U (rfl | rfl)
    · exact (h.split V hV h2V).1
    · exact (h.split V hV h2V).2.1
  have sameπ : ∀ i j, SameBlock π i j → SameBlock π' i j := by
    rintro i j ⟨W, hW, hiW, hjW⟩
    by_cases e : W = A ∨ W = B
    · have sub : W ⊆ C := by
        rcases e with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      exact ⟨C, (mπ C).2 (Or.inl rfl), sub hiW, sub hjW⟩
    · rw [not_or] at e
      exact ⟨W, (mπ W).2 (Or.inr ⟨hW, e⟩), hiW, hjW⟩
  have hab' : a ≠ b := fun e => nsame ⟨A, hA, haA, e ▸ haA⟩
  have nreach : ¬τ.Reachable a b := fun e => nsame ((h.reach a b).1 e)
  have nadj : ¬τ.Adj a b := fun e => nreach e.reachable
  have new : State z r π' H' d' L' R' τ' := by
    refine
      { sub := ?_, nonempty := ?_, disj := ?_, cover := ?_, singleton_mem := ?_, inBlock := ?_,
        nested := ?_, split := ?_, parent := ?_, noParent := ?_, inner := ?_, ge := ?_,
        mono := ?_, outerBlock := ?_, outerChild := ?_, diam := ?_, acyclic := ?_,
        reach := ?_, weight := ?_ }
    · intro U hU
      rcases (mπ U).1 hU with rfl | ⟨hU, -⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.sub hU)
    · intro U hU
      rcases (CH' U).1 hU with rfl | hU
      · exact Cne
      · exact h.nonempty U hU
    · intro U hU V hV hne
      have key : ∀ W ∈ π, W ≠ A → W ≠ B → Disjoint C W := fun W hW hWA hWB =>
        Finset.disjoint_union_left.2 ⟨h.disj A hA W hW hWA.symm, h.disj B hB W hW hWB.symm⟩
      rcases (mπ U).1 hU with rfl | ⟨hU', hUA, hUB⟩
      · rcases (mπ V).1 hV with rfl | ⟨hV', hVA, hVB⟩
        · exact absurd rfl hne
        · exact key V hV' hVA hVB
      · rcases (mπ V).1 hV with rfl | ⟨hV', -⟩
        · exact (key U hU' hUA hUB).symm
        · exact h.disj U hU' V hV' hne
    · intro i
      obtain ⟨W, hW, hiW⟩ := h.cover i
      obtain ⟨U, hU, hiU, -⟩ := sameπ i i ⟨W, hW, hiW, hiW⟩
      exact ⟨U, hU, hiU⟩
    · exact fun i => Finset.mem_insert_of_mem (h.singleton_mem i)
    · intro U hU
      rcases (CH' U).1 hU with rfl | hU
      · exact ⟨C, (mπ C).2 (Or.inl rfl), Finset.Subset.refl _⟩
      obtain ⟨W, hW, hUW⟩ := h.inBlock U hU
      by_cases e : W = A ∨ W = B
      · refine ⟨C, (mπ C).2 (Or.inl rfl), hUW.trans ?_⟩
        rcases e with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      · rw [not_or] at e
        exact ⟨W, (mπ W).2 (Or.inr ⟨hW, e⟩), hUW⟩
    · have key : ∀ V ∈ H, Disjoint C V ∨ V ⊆ C := by
        intro V hV
        obtain ⟨W, hW, hVW⟩ := h.inBlock V hV
        by_cases e : W = A ∨ W = B
        · right
          refine hVW.trans ?_
          rcases e with rfl | rfl
          · exact Finset.subset_union_left
          · exact Finset.subset_union_right
        · left
          rw [not_or] at e
          exact Finset.disjoint_union_left.2
            ⟨(h.disj A hA W hW (Ne.symm e.1)).mono_right hVW,
              (h.disj B hB W hW (Ne.symm e.2)).mono_right hVW⟩
      intro U hU V hV
      rcases (CH' U).1 hU with rfl | hU' <;> rcases (CH' V).1 hV with rfl | hV'
      · exact Or.inr (Or.inl (Finset.Subset.refl _))
      · exact (key V hV').imp_right Or.inr
      · rcases key U hU' with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (Or.inl h')
      · exact h.nested U hU' V hV'
    · intro U hU h2U
      rcases (CH' U).1 hU with rfl | hU
      · rw [LC, RC]
        exact ⟨Finset.mem_insert_of_mem (h.sub h1), Finset.mem_insert_of_mem (h.sub h2), h12, hu,
          hmin1⟩
      · rw [Lold U hU, Rold U hU]
        obtain ⟨p1, p2, p3⟩ := h.split U hU h2U
        exact ⟨Finset.mem_insert_of_mem p1, Finset.mem_insert_of_mem p2, p3⟩
    · intro U hU hUπ
      have hUC : U ≠ C := fun e => hUπ ((mπ U).2 (Or.inl e))
      have hUH : U ∈ H := ((CH' U).1 hU).resolve_left hUC
      by_cases e : U = A ∨ U = B
      · have hUb : U ∈ π := by
          rcases e with rfl | rfl
          exacts [hA, hB]
        refine ⟨C, ⟨Finset.mem_insert_self _ _, C2, by rw [LC, RC]; exact parts' U e⟩, ?_⟩
        rintro V ⟨hV, h2V, hUV⟩
        rcases (CH' V).1 hV with rfl | hV
        · rfl
        rw [Lold V hV, Rold V hV] at hUV
        obtain ⟨n1, n2⟩ := h.noParent U hUb V hV h2V
        exact absurd hUV (not_or.2 ⟨n1, n2⟩)
      · have hUb : U ∉ π := fun hUb => by
          rw [not_or] at e
          exact hUπ ((mπ U).2 (Or.inr ⟨hUb, e⟩))
        obtain ⟨V, ⟨hV, h2V, hUV⟩, uniq⟩ := h.parent U hUH hUb
        refine ⟨V, ⟨Finset.mem_insert_of_mem hV, h2V, by rwa [Lold V hV, Rold V hV]⟩, ?_⟩
        rintro W ⟨hW, h2W, hUW⟩
        rcases (CH' W).1 hW with rfl | hW
        · rw [LC, RC] at hUW
          exact absurd (parts U hUW) e
        rw [Lold W hW, Rold W hW] at hUW
        exact uniq W ⟨hW, h2W, hUW⟩
    · intro U hU V hV h2V
      have hUH' : U ∈ H ∨ U = C := by
        rcases (mπ U).1 hU with e | ⟨hU, -⟩
        exacts [Or.inr e, Or.inl (h.sub hU)]
      rcases (CH' V).1 hV with rfl | hV
      · rw [LC, RC]
        have key : ∀ W ∈ π, W = A ∨ W = B → U ≠ W := by
          intro W hW hWAB e
          rcases (mπ U).1 hU with rfl | ⟨-, hUA, hUB⟩
          · exact CH (e ▸ h.sub hW)
          · rcases hWAB with rfl | rfl
            exacts [hUA e, hUB e]
        exact ⟨key A₁ h1 (parts _ (Or.inl rfl)), key A₂ h2 (parts _ (Or.inr rfl))⟩
      · rw [Lold V hV, Rold V hV]
        rcases (mπ U).1 hU with rfl | ⟨hU, -⟩
        · exact ⟨fun e => CH (e ▸ chold V hV h2V _ (Or.inl rfl)),
            fun e => CH (e ▸ chold V hV h2V _ (Or.inr rfl))⟩
        · exact h.noParent U hU V hV h2V
    · intro i
      rw [dold _ (h.singleton_mem i), h.inner]
    · intro U hU
      rcases (CH' U).1 hU with rfl | hU
      · rwa [dC]
      · rw [dold U hU]
        exact h.ge U hU
    · intro V hV h2V
      rcases (CH' V).1 hV with rfl | hV
      · rw [LC, RC, dC, dold _ (h.sub h1), dold _ (h.sub h2)]
        exact ⟨td _ (h.sub h1), td _ (h.sub h2)⟩
      · obtain ⟨p1, p2, -⟩ := h.split V hV h2V
        rw [Lold V hV, Rold V hV, dold V hV, dold _ p1, dold _ p2]
        exact h.mono V hV h2V
    · intro W hW i hi j hj V hV
      rcases (mπ W).1 hW with rfl | ⟨hW, -⟩
      · rcases (CH' V).1 hV with rfl | hV
        · rw [dC]
          exact tmin i j (sameC i hi j hj)
        · rw [dold V hV]
          rcases Finset.mem_union.1 hi with h' | h'
          · exact h.outerBlock A hA i h' j (fun h'' => hj (Finset.mem_union_left _ h'')) V hV
          · exact h.outerBlock B hB i h' j (fun h'' => hj (Finset.mem_union_right _ h'')) V hV
      · rcases (CH' V).1 hV with rfl | hV
        · rw [dC]
          refine tmin i j fun ⟨U, hU, hiU, hjU⟩ => hj ?_
          rwa [block_eq h hW hU hi hiU]
        · rw [dold V hV]
          exact h.outerBlock W hW i hi j hj V hV
    · intro V hV h2V U hU i hi j hj
      rcases (CH' V).1 hV with rfl | hV
      · rw [LC, RC] at hU
        rw [dC]
        refine tmin i j fun ⟨W, hW, hiW, hjW⟩ => hj ?_
        have hUπ : U ∈ π := by
          rcases hU with rfl | rfl
          exacts [h1, h2]
        rwa [block_eq h hUπ hW hi hiW]
      · rw [Lold V hV, Rold V hV] at hU
        rw [dold V hV]
        exact h.outerChild V hV h2V U hU i hi j hj
    · intro U hU i hi j hj
      rcases (CH' U).1 hU with rfl | hU
      swap
      · rw [dold U hU]
        exact h.diam U hU i hi j hj
      rw [dC]
      have t0 : 0 ≤ t := norm_nonneg _
      have part : ∀ W ∈ π, ∀ x ∈ W, ∀ y ∈ W, ‖z x - z y‖ ≤ ((W.card : ℝ) - 1) * t := by
        intro W hW x hx y hy
        have c : 1 ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
        exact (h.diam W (h.sub hW) x hx y hy).trans
          (mul_le_mul_of_nonneg_left (td W (h.sub hW)) (by linarith))
      have card : (C.card : ℝ) = A.card + B.card := by exact_mod_cast Ccard
      have a1 : 1 ≤ (A.card : ℝ) := by exact_mod_cast Apos
      have b1 : 1 ≤ (B.card : ℝ) := by exact_mod_cast Bpos
      have cross : ∀ x ∈ A, ∀ y ∈ B, ‖z x - z y‖ ≤ ((C.card : ℝ) - 1) * t := by
        intro x hx y hy
        have s1 := part A hA x hx a haA
        have s2 := part B hB b hbB y hy
        have s3 := norm_sub_le_norm_sub_add_norm_sub (z x) (z a) (z y)
        have s4 := norm_sub_le_norm_sub_add_norm_sub (z a) (z b) (z y)
        rw [card]
        nlinarith
      rcases Finset.mem_union.1 hi with hiA | hiB <;> rcases Finset.mem_union.1 hj with hjA | hjB
      · exact (part A hA i hiA j hjA).trans
          (mul_le_mul_of_nonneg_right (by rw [card]; linarith) t0)
      · exact cross i hiA j hjB
      · rw [norm_sub_rev]
        exact cross j hjA i hiB
      · exact (part B hB i hiB j hjB).trans
          (mul_le_mul_of_nonneg_right (by rw [card]; linarith) t0)
    · exact h.acyclic.sup_edge_of_not_reachable nreach
    · intro i j
      have adj : τ'.Adj a b := Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hab'⟩)
      have up : ∀ x y, τ.Reachable x y → τ'.Reachable x y := fun x y e => e.mono le_sup_left
      constructor
      · intro e
        rw [SimpleGraph.reachable_iff_reflTransGen] at e
        induction e with
        | refl =>
          obtain ⟨W, hW, hiW⟩ := h.cover i
          exact sameπ i i ⟨W, hW, hiW, hiW⟩
        | @tail x y _ hxy ih =>
          have step : SameBlock π' x y := by
            rcases hxy with hxy | hxy
            · exact sameπ x y ((h.reach x y).1 hxy.reachable)
            · have aC : a ∈ C := Finset.mem_union_left _ haA
              have bC : b ∈ C := Finset.mem_union_right _ hbB
              rcases ((SimpleGraph.edge_adj ..).1 hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [⟨C, (mπ C).2 (Or.inl rfl), aC, bC⟩, ⟨C, (mπ C).2 (Or.inl rfl), bC, aC⟩]
          obtain ⟨U, hU, hiU, hxU⟩ := ih
          obtain ⟨V, hV, hxV, hyV⟩ := step
          have : U = V := by
            by_contra hne
            have dis : Disjoint U V := by
              have key : ∀ W ∈ π, W ≠ A → W ≠ B → Disjoint C W := fun W hW hWA hWB =>
                Finset.disjoint_union_left.2
                  ⟨h.disj A hA W hW hWA.symm, h.disj B hB W hW hWB.symm⟩
              rcases (mπ U).1 hU with rfl | ⟨hU', hUA, hUB⟩
              · rcases (mπ V).1 hV with rfl | ⟨hV', hVA, hVB⟩
                · exact absurd rfl hne
                · exact key V hV' hVA hVB
              · rcases (mπ V).1 hV with rfl | ⟨hV', -⟩
                · exact (key U hU' hUA hUB).symm
                · exact h.disj U hU' V hV' hne
            exact Finset.disjoint_left.1 dis hxU hxV
          exact ⟨U, hU, hiU, this ▸ hyV⟩
      · rintro ⟨W, hW, hiW, hjW⟩
        rcases (mπ W).1 hW with rfl | ⟨hW, -⟩
        swap
        · exact up i j ((h.reach i j).2 ⟨W, hW, hiW, hjW⟩)
        have toa : ∀ x ∈ C, τ'.Reachable x a := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact up x a ((h.reach x a).2 ⟨A, hA, hx, haA⟩)
          · exact (up x b ((h.reach x b).2 ⟨B, hB, hx, hbB⟩)).trans adj.reachable.symm
        exact (toa i hiW).trans (toa j hjW).symm
    · intro w
      have e1 : (H'.filter fun U => 2 ≤ U.card) = insert C (H.filter fun U => 2 ≤ U.card) := by
        rw [hH', Finset.filter_insert, ite_eq_left C2]
      have nm : C ∉ H.filter fun U => 2 ≤ U.card := fun e => CH (Finset.mem_filter.1 e).1
      rw [e1, Finset.prod_insert nm, dC, Finset.prod_congr rfl (g := fun U => w (d U))
        (fun U hU => by rw [dold U (Finset.mem_filter.1 hU).1]), h.weight w]
      -- the new edge
      set f : Fin m × Fin m := if a < b then (a, b) else (b, a) with hf
      set E := Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ.Adj e.1 e.2 with hE
      have memE : ∀ e, e ∈ E ↔ e.1 < e.2 ∧ τ.Adj e.1 e.2 := fun e => by simp [hE]
      have e2 : ∀ e : Fin m × Fin m, e ∈ insert f E ↔ e.1 < e.2 ∧ τ'.Adj e.1 e.2 := by
        rintro ⟨x, y⟩
        simp only [Finset.mem_insert, memE, hτ', SimpleGraph.sup_adj, SimpleGraph.edge_adj, hf]
        constructor
        · rintro (e | ⟨hxy, hadj⟩)
          swap
          · exact ⟨hxy, Or.inl hadj⟩
          split_ifs at e with hlt
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
            exact ⟨hlt, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab'⟩⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
            exact ⟨lt_of_le_of_ne (not_lt.1 hlt) hab'.symm,
              Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab'.symm⟩⟩
        · rintro ⟨hxy, hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩⟩
          · exact Or.inr ⟨hxy, hadj⟩
          · exact Or.inl (by rw [ite_eq_left hxy])
          · exact Or.inl (by rw [ite_eq_right (not_lt.2 hxy.le)])
      have nf : f ∉ E := by
        intro e
        have := ((memE f).1 e).2
        simp only [hf] at this
        split_ifs at this
        · exact nadj this
        · exact nadj this.symm
      have wf : w ‖z f.1 - z f.2‖ = w t := by
        simp only [hf]
        split_ifs
        · rfl
        · rw [ht, norm_sub_rev]
      rw [treeWeight_eq τ _ E memE, treeWeight_eq τ' _ (insert f E) e2, Finset.prod_insert nf, wf]
  refine ⟨π', H', d', L', R', τ', new, ?_⟩
  have nm : C ∉ (π.erase A).erase B := fun e =>
    CH (h.sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase e)))
  have hB' : B ∈ π.erase A := Finset.mem_erase.2 ⟨hAB.symm, hB⟩
  rw [hπ', Finset.card_insert_of_notMem nm, Finset.card_erase_of_mem hB',
    Finset.card_erase_of_mem hA]
  omega

/-- The procedure ends with one group. -/
private theorem final (hsep : ∀ i j, i ≠ j → r ≤ ‖z i - z j‖) (n : ℕ) :
    ∀ (π H : Finset (Finset (Fin m))) (d : Finset (Fin m) → ℝ)
      (L R : Finset (Fin m) → Finset (Fin m)) (τ : SimpleGraph (Fin m)),
      π.card = n → State z r π H d L R τ → ∃ (π H : Finset (Finset (Fin m)))
        (d : Finset (Fin m) → ℝ) (L R : Finset (Fin m) → Finset (Fin m))
        (τ : SimpleGraph (Fin m)), π.card ≤ 1 ∧ State z r π H d L R τ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π H d L R τ hn h
    by_cases h1 : π.card ≤ 1
    · exact ⟨π, H, d, L, R, τ, h1, h⟩
    obtain ⟨π', H', d', L', R', τ', h', lt⟩ := step hsep h (by omega)
    exact ih π'.card (hn ▸ lt) π' H' d' L' R' τ' rfl h'

end Several

open Several

/-- Step `u.groups`, proof of Lemma 7.4: the groups exist and their edges form a tree. -/
theorem Groups.proof : Groups.Stmt := by
  classical
  intro m z r hm _ hsep
  obtain ⟨π, H, d, L, R, τ, h1, h⟩ := final hsep _ _ _ _ _ _ _ rfl (initial z r hsep)
  have i0 : Fin m := ⟨0, hm⟩
  -- the last group
  have huniv : π = {Finset.univ} := by
    obtain ⟨B, hB, -⟩ := h.cover i0
    have e : π = {B} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hB, fun C hC => ?_⟩
      exact Finset.card_le_one.1 h1 C hC B hB
    have : B = Finset.univ := by
      refine Finset.eq_univ_iff_forall.2 fun i => ?_
      obtain ⟨C, hC, hiC⟩ := h.cover i
      rw [e, Finset.mem_singleton] at hC
      exact hC ▸ hiC
    rw [e, this]
  have uπ : Finset.univ ∈ π := by rw [huniv]; exact Finset.mem_singleton_self _
  have notπ : ∀ U : Finset (Fin m), U ≠ Finset.univ → U ∉ π := fun U hU hUπ => by
    rw [huniv, Finset.mem_singleton] at hUπ
    exact hU hUπ
  set D : Finset (Fin m) → ℝ := fun U =>
    if e : ∃ V, V ∈ H ∧ 2 ≤ V.card ∧ (U = L V ∨ U = R V) then d e.choose else 1 with hD
  have Dpar : ∀ U ∈ H, U ∉ π → ∀ V ∈ H, 2 ≤ V.card → U = L V ∨ U = R V → D U = d V := by
    intro U hU hUπ V hV h2V hUV
    have e : ∃ V, V ∈ H ∧ 2 ≤ V.card ∧ (U = L V ∨ U = R V) := ⟨V, hV, h2V, hUV⟩
    obtain ⟨W, -, uniq⟩ := h.parent U hU hUπ
    simp only [hD, dite_eq_left e]
    rw [uniq _ e.choose_spec, uniq V ⟨hV, h2V, hUV⟩]
  have par : ∀ U ∈ H, U ≠ Finset.univ → ∃ V, V ∈ H ∧ 2 ≤ V.card ∧ (U = L V ∨ U = R V) ∧
      D U = d V := fun U hU hne => by
    obtain ⟨V, ⟨hV, h2V, hUV⟩, -⟩ := h.parent U hU (notπ U hne)
    exact ⟨V, hV, h2V, hUV, Dpar U hU (notπ U hne) V hV h2V hUV⟩
  refine ⟨H, d, D, L, R, τ, ?_, ?_, h.weight⟩
  · refine
      { nonempty := h.nonempty
        singleton_mem := h.singleton_mem
        univ_mem := h.sub uπ
        nested := h.nested
        split := h.split
        parent := fun U hU hne => h.parent U hU (notπ U hne)
        inner_singleton := h.inner
        outer_univ := ?_
        outer_split := fun U hU h2U => ?_
        inner_le_outer := fun U hU hne => ?_
        outer_le_dist := fun U hU i hi j hj => ?_
        dist_le_inner := fun U hU i hi j hj => ?_ }
    · refine dite_eq_right fun ⟨V, hV, h2V, e⟩ => ?_
      obtain ⟨n1, n2⟩ := h.noParent _ uπ V hV h2V
      exact e.elim n1 n2
    · obtain ⟨p1, p2, -⟩ := h.split U hU h2U
      have child : ∀ W, W = L U ∨ W = R U → W ∈ H → D W = d U := by
        intro W hW hWH
        refine Dpar W hWH (fun hWπ => ?_) U hU h2U hW
        obtain ⟨n1, n2⟩ := h.noParent W hWπ U hU h2U
        exact hW.elim n1 n2
      exact ⟨child _ (Or.inl rfl) p1, child _ (Or.inr rfl) p2⟩
    · obtain ⟨V, hV, h2V, hUV, e⟩ := par U hU hne
      rw [e]
      obtain ⟨m1, m2⟩ := h.mono V hV h2V
      rcases hUV with rfl | rfl
      exacts [m1, m2]
    · have hne : U ≠ Finset.univ := fun e => hj (e ▸ Finset.mem_univ _)
      obtain ⟨V, hV, h2V, hUV, e⟩ := par U hU hne
      rw [e]
      exact h.outerChild V hV h2V U hUV i hi j hj
    · have hd : 0 ≤ d U := le_trans (by linarith) (h.ge U hU)
      refine (h.diam U hU i hi j hj).trans (mul_le_mul_of_nonneg_right ?_ hd)
      have : (U.card : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin m)
      linarith
  · have : Nonempty (Fin m) := ⟨i0⟩
    refine ⟨⟨fun i j => (h.reach i j).2 ⟨_, uπ, Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      h.acyclic⟩

end PlanarASD
