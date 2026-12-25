module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The combinatorial sums of the proof of Proposition 3.2: tuples through their distinct entries,
the sum over the positions of the vertices of a tree, and a sum over the points of a square
lattice. -/

public section

open Finset
open scoped ENNReal

namespace PlanarASD.Several

/-- The `m`-th power of a number of entries, through the tuples of distinct entries, proof of
Proposition 3.2. -/
theorem sum_pow_le_injective {α : Type*} [DecidableEq α] (T : Finset α) (χ : α → ℕ)
    (χ1 : ∀ a, χ a ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (∑ a ∈ T, χ a) ^ m ≤ m ^ m * ∑ n ∈ Finset.Icc 1 m,
      ∑ q ∈ (Fintype.piFinset fun _ : Fin n => T) with Function.Injective q, ∏ j, χ (q j) := by
  classical
  set I : (n : ℕ) → Finset (Fin n → α) := fun n =>
    (Fintype.piFinset fun _ : Fin n => T).filter Function.Injective with hI
  set S : (n : ℕ) → Finset (Fin m → Fin n) := fun n =>
    Finset.univ.filter Function.Surjective with hS
  set J := (Finset.Icc 1 m).sigma fun n => I n ×ˢ S n with hJ
  set Φ : (Σ n : ℕ, (Fin n → α) × (Fin m → Fin n)) → Fin m → α := fun x => x.2.1 ∘ x.2.2 with hΦ
  have cover : (Fintype.piFinset fun _ : Fin m => T) ⊆ J.image Φ := by
    intro p hp
    rw [Fintype.mem_piFinset] at hp
    set V := Finset.univ.image p with hV
    set e := V.equivFin with he
    have mem : ∀ i, p i ∈ V := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have c1 : 1 ≤ V.card := Finset.card_pos.2 ⟨_, mem ⟨0, hm⟩⟩
    have c2 : V.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    refine Finset.mem_image.2 ⟨⟨V.card, fun j => (e.symm j).1, fun i => e ⟨p i, mem i⟩⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨c1, c2⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, fun a b h => ?_⟩
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm j).2
          change (e.symm j).1 ∈ T
          rw [← hi]
          exact hp i
        · exact e.symm.injective (Subtype.ext h)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm j).2
        refine ⟨i, ?_⟩
        rw [← e.apply_symm_apply j]
        exact congrArg e (Subtype.ext hi)
    · funext i
      simp only [hΦ, Function.comp_apply, Equiv.symm_apply_apply]
  have same : ∀ x ∈ J, ∏ i, χ (Φ x i) = ∏ j, χ (x.2.1 j) := by
    intro x hx
    have surj : Function.Surjective x.2.2 :=
      (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hx).2).2).2
    by_cases h : ∀ j, χ (x.2.1 j) = 1
    · rw [Finset.prod_eq_one fun j _ => h j]
      exact Finset.prod_eq_one fun i _ => h _
    · obtain ⟨j, hj⟩ := not_forall.1 h
      have j0 : χ (x.2.1 j) = 0 := by
        have := χ1 (x.2.1 j)
        omega
      obtain ⟨i, hi⟩ := surj j
      rw [Finset.prod_eq_zero (Finset.mem_univ j) j0]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hΦ, Function.comp_apply, hi, j0]
  rw [Finset.sum_pow']
  refine (Finset.sum_le_sum_of_subset cover).trans ?_
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
  rw [Finset.sum_congr rfl same, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  change ∑ _σ ∈ S n, ∏ j, χ (q j) ≤ _
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  refine (Finset.card_le_univ (S n)).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.mem_Icc.1 hn).2 m

/-- **Sum over a tree**, proof of Proposition 3.2: if the weight of the edges has sums bounded by
`B`, then the sum over the positions of the vertices is at most `|ι| B^n`. A leaf is removed, and so
on. -/
theorem tree_sum {ι : Type*} [Fintype ι] (w : ι → ι → ℝ≥0∞) (symm : ∀ x y, w x y = w y x)
    (B : ℝ≥0∞) (hB : ∀ x, ∑ y, w x y ≤ B) (n : ℕ) (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (hG : G.IsTree) :
    ∑ q : Fin (n + 1) → ι, ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => w (q i) (q j),
      fun _ _ => symm _ _⟩ e ≤ Fintype.card ι * B ^ n := by
  classical
  induction n with
  | zero =>
    have : G.edgeFinset = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne (Subsingleton.elim (α := Fin 1) a b)
    simp [this]
  | succ n ih =>
    obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, vu, uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
    set G' : SimpleGraph (Fin (n + 1)) := G.comap v.succAbove with hG'
    have G't : G'.IsTree := by
      have iso : G' ≃g G.induce ({v}ᶜ : Set (Fin (n + 2))) :=
        { toEquiv := finSuccAboveEquiv v
          map_rel_iff' := Iff.rfl }
      exact iso.isTree_iff.2
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩
    obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq vu.ne'
    have edges : G.edgeFinset =
        insert s(v, u) (G'.edgeFinset.image (Sym2.map v.succAbove)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hab
          by_cases ha : a = v
          · subst ha
            exact Or.inl (by rw [uniq b hab])
          by_cases hb : b = v
          · subst hb
            exact Or.inl (by rw [uniq a hab.symm, Sym2.eq_swap])
          obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
          exact Or.inr ⟨s(a', b'), by simpa [hG'] using hab, rfl⟩
        · rintro (h | ⟨e, he, h⟩)
          · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [vu, vu.symm]
          · induction e using Sym2.ind with
            | _ c d =>
              have : G.Adj (v.succAbove c) (v.succAbove d) := by simpa [hG'] using he
              rw [Sym2.map_mk] at h
              rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [this, this.symm]
    have out : s(v, u) ∉ G'.edgeFinset.image (Sym2.map v.succAbove) := by
      intro h
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 h
      have : v ∈ Sym2.map v.succAbove e := he ▸ Sym2.mem_mk_left _ _
      obtain ⟨c, -, hc⟩ := Sym2.mem_map.1 this
      exact Fin.succAbove_ne v c hc
    set P : (Fin (n + 1) → ι) → ℝ≥0∞ := fun q => ∏ e ∈ G'.edgeFinset,
      Sym2.lift ⟨fun i j => w (q i) (q j), fun _ _ => symm _ _⟩ e with hP
    have split : ∀ q : Fin (n + 2) → ι, (∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j => w (q i) (q j), fun _ _ => symm _ _⟩ e) =
        w (q v) (q u) * P (q ∘ v.succAbove) := by
      intro q
      rw [edges, Finset.prod_insert out, Finset.prod_image fun a _ b _ h =>
        Sym2.map.injective Fin.succAbove_right_injective h]
      congr 1
      refine Finset.prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ c d => rfl
    rw [Finset.sum_congr rfl fun q _ => split q,
      ← (Fin.insertNthEquiv (fun _ => ι) v).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have e : ∀ (q' : Fin (n + 1) → ι) (x : ι),
        w ((Fin.insertNthEquiv (fun _ => ι) v (x, q')) v)
          ((Fin.insertNthEquiv (fun _ => ι) v (x, q')) u) *
          P ((Fin.insertNthEquiv (fun _ => ι) v (x, q')) ∘ v.succAbove) =
        w (q' u') x * P q' := by
      intro q' x
      have h1 : (Fin.insertNthEquiv (fun _ => ι) v (x, q')) ∘ v.succAbove = q' := by
        funext j
        exact Fin.insertNth_apply_succAbove (α := fun _ => ι) v x q' j
      have h2 : (Fin.insertNthEquiv (fun _ => ι) v (x, q')) v = x :=
        Fin.insertNth_apply_same (α := fun _ => ι) v x q'
      have h3 : (Fin.insertNthEquiv (fun _ => ι) v (x, q')) u = q' u' := by
        rw [← hu']
        exact Fin.insertNth_apply_succAbove (α := fun _ => ι) v x q' u'
      rw [h1, h2, h3, symm]
    rw [Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun x _ => e q' x]
    refine (Finset.sum_le_sum (g := fun q' => B * P q') fun q' _ => ?_).trans ?_
    · rw [← Finset.sum_mul]
      exact mul_le_mul_left (hB _) _
    rw [← Finset.mul_sum, pow_succ', mul_left_comm]
    exact mul_le_mul_right (ih G' G't) B

/-- The points of the lattice at distances `1, …, M` in the maximum norm from `x`, weighted by a
function of the distance: there are at most `8 j` points at the distance `j`. -/
theorem lattice_sum (T : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (M : ℕ) (g : ℕ → ℝ≥0∞)
    (hT : ∀ y ∈ T, y ≠ x → (y.1 - x.1).natAbs ≤ M ∧ (y.2 - x.2).natAbs ≤ M) :
    ∑ y ∈ T.erase x, g (max (y.1 - x.1).natAbs (y.2 - x.2).natAbs) ≤
      ∑ j ∈ Finset.Icc 1 M, (8 * j : ℕ) * g j := by
  classical
  set f : ℤ × ℤ → ℕ := fun y => max (y.1 - x.1).natAbs (y.2 - x.2).natAbs with hf
  have maps : ∀ y ∈ T.erase x, f y ∈ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨ne, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨h1, h2⟩ := hT y hy ne
    refine Finset.mem_Icc.2 ⟨?_, max_le h1 h2⟩
    refine Nat.one_le_iff_ne_zero.2 fun h => ne ?_
    have a : (y.1 - x.1).natAbs ≤ f y := le_max_left _ _
    have b : (y.2 - x.2).natAbs ≤ f y := le_max_right _ _
    exact Prod.ext (by omega) (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_le_sum fun j hj => ?_
  have j1 := (Finset.mem_Icc.1 hj).1
  rw [Finset.sum_congr rfl fun y hy => show g (f y) = g j by rw [(Finset.mem_filter.1 hy).2],
    Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  set Q : ℕ → Finset (ℤ × ℤ) := fun k =>
    Finset.Icc (x.1 - k) (x.1 + k) ×ˢ Finset.Icc (x.2 - k) (x.2 + k) with hQ
  have sub : (T.erase x).filter (fun y => f y = j) ⊆ Q j \ Q (j - 1) := by
    intro y hy
    have h := (Finset.mem_filter.1 hy).2
    have a : (y.1 - x.1).natAbs ≤ j := h ▸ le_max_left _ _
    have b : (y.2 - x.2).natAbs ≤ j := h ▸ le_max_right _ _
    have c : (y.1 - x.1).natAbs = j ∨ (y.2 - x.2).natAbs = j := by
      rcases max_choice (y.1 - x.1).natAbs (y.2 - x.2).natAbs with e | e
      · exact Or.inl (e.symm.trans h)
      · exact Or.inr (e.symm.trans h)
    simp only [hQ, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc]
    omega
  refine (Finset.card_le_card sub).trans ?_
  have inner : Q (j - 1) ⊆ Q j := by
    refine Finset.product_subset_product ?_ ?_ <;>
    · refine Finset.Icc_subset_Icc ?_ ?_ <;> omega
  have card : ∀ k : ℕ, (Q k).card = (2 * k + 1) * (2 * k + 1) := by
    intro k
    rw [hQ, Finset.card_product, Int.card_Icc, Int.card_Icc]
    congr 1 <;> omega
  rw [Finset.card_sdiff_of_subset inner, card, card]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine Nat.sub_le_of_le_add (le_of_eq ?_)
  ring

end PlanarASD.Several
