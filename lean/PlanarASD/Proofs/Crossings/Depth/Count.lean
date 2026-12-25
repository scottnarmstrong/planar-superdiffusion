module

public import PlanarASD.Statements.Crossings.Depth
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import PlanarASD.Proofs.Topology.SeparationProofs

/-! # Lemma 6.3, the number of shallow shifts

Proof of `ShallowCount.Stmt`. The heights order the shallow shifts; along this order the
first and the last `n` coordinates do not decrease, for the two lexicographic orders. -/

public section

open Set

namespace PlanarASD

/-- The first point of a path on the line `{p = m}`, proof of Lemma 6.3. -/
private theorem exists_first {X : Type*} [TopologicalSpace X] {O : Set X} {x y : X}
    (h : JoinedIn O x y) {p : X → ℝ} (hp : Continuous p) {m : ℝ} (hx : p x ≤ m) (hy : m ≤ p y) :
    ∃ z, p z = m ∧ JoinedIn (O ∩ {w | p w ≤ m}) x z := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous fun t => p (c t) := hp.comp c.continuous
  set S : Set unitInterval := {t | m ≤ p (c t)}
  have hS : IsClosed S := isClosed_le continuous_const hcont
  have hne : S.Nonempty := ⟨1, by simpa [S] using hy⟩
  have hmem : sInf S ∈ S := hS.isCompact.sInf_mem hne
  have hlt : ∀ t < sInf S, p (c t) < m := fun t ht => by
    by_contra! h
    exact absurd (sInf_le (show t ∈ S from h)) (not_le.2 ht)
  have heq : p (c (sInf S)) = m := by
    refine le_antisymm ?_ hmem
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ sInf S from bot_le)
      hcont.continuousOn (show m ∈ Icc _ _ from ⟨by simpa using hx, hmem⟩)
    rw [← le_antisymm ht.2 (sInf_le (show t ∈ S from h.ge))]
    exact h.le
  refine ⟨c (sInf S), heq, ?_⟩
  refine ⟨⟨⟨fun t => c (t * sInf S), by fun_prop⟩, by simp, by simp⟩, fun t => ⟨hc _, ?_⟩⟩
  rcases (unitInterval.mul_le_right (x := t) (y := sInf S)).lt_or_eq with h | h
  · exact (hlt _ h).le
  · exact (congrArg (fun r => p (c r)) h).trans heq |>.le

/-- The step of the proof of Lemma 6.3, for a component seen from one of its points `x`. The
function `p` is the coordinate, or its negative. -/
private theorem shallow_step {B : Set Plane} (hB : IsRegion B) {g g' p : B → ℝ}
    (hg' : Continuous g') (hp : Continuous p) {x y : B} {b b' m θ : ℝ} (hb : b ≤ b')
    (hy : y ∈ connectedComponentIn {z | b' < g' z} x) (hxm : p x ≤ m) (hym : m ≤ p y)
    (hle : ∀ z, p z ≤ m → g' z ≤ g z) (heq : ∀ z, p z = m → g' z + 2 * θ ≤ g z) (hθ : 0 < θ)
    (hup : ∀ z ∈ connectedComponentIn {z | b < g z} x, p z = m → g z ≤ b + θ) : False := by
  have hO : IsOpen {z | b' < g' z} := isOpen_lt continuous_const hg'
  have hJ := (((RegionSpaces.proof.1 B hB).2 _ hO x y hy).mono (connectedComponentIn_subset _ _))
  obtain ⟨z, hz, hj⟩ := exists_first hJ hp hxm hym
  have h1 : JoinedIn {z | b < g z} x z := hj.mono fun w hw =>
    lt_of_le_of_lt hb (lt_of_lt_of_le hw.1 (hle w hw.2))
  have h2 : z ∈ connectedComponentIn {z | b < g z} x := by
    obtain ⟨c, hc⟩ := h1
    have := (isPreconnected_range c.continuous).subset_connectedComponentIn (F := {z | b < g z})
      ⟨0, c.source⟩ (range_subset_iff.2 hc)
    exact this ⟨1, c.target⟩
  have h3 := hup z h2 hz
  have h4 : b' < g' z := hj.target_mem.1
  linarith [heq z hz]

open scoped Classical in
/-- The number of elements of a finite set of vectors before a given one. -/
private theorem rank_lt {n : ℕ} (A : Finset (Lex (Fin n → ℝ))) {x : Lex (Fin n → ℝ)} (hx : x ∈ A) :
    (A.filter (· < x)).card < A.card :=
  Finset.card_lt_card ((Finset.filter_ssubset).2 ⟨x, hx, lt_irrefl x⟩)

open scoped Classical in
private theorem rank_mono {n : ℕ} (A : Finset (Lex (Fin n → ℝ))) {x y : Lex (Fin n → ℝ)}
    (h : x ≤ y) : (A.filter (· < x)).card ≤ (A.filter (· < y)).card :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

open scoped Classical in
private theorem rank_strict {n : ℕ} (A : Finset (Lex (Fin n → ℝ))) {x y : Lex (Fin n → ℝ)}
    (hx : x ∈ A) (h : x < y) : (A.filter (· < x)).card < (A.filter (· < y)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · simpa using ⟨hx, h⟩
  · simp only [Finset.mem_filter, not_and]
    exact fun _ => lt_irrefl x

/-- The counting of the proof of Lemma 6.3: a relation that is total on `T`, and along which the
first `n` and the last `n` coordinates do not decrease. -/
private theorem encard_le_of_lex {n M : ℕ} {Λ : Fin (2 * n) → Finset ℝ} {T : Set (Fin (2 * n) → ℝ)}
    (hΛ : ∀ i, (Λ i).card ≤ M) (hT : ∀ t ∈ T, ∀ i, t i ∈ Λ i)
    (R : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → Prop)
    (htot : ∀ t ∈ T, ∀ t' ∈ T, R t t' ∨ R t' t)
    (hfirst : ∀ t ∈ T, ∀ t' ∈ T, R t t' → ∀ i, (∀ j < i, t j = t' j) → t i ≤ t' i)
    (hlast : ∀ t ∈ T, ∀ t' ∈ T, R t t' → ∀ i, (∀ j, i < j → t j = t' j) → t i ≤ t' i) :
    T.encard ≤ (2 * M ^ n : ℕ) := by
  classical
  let e : Fin n → Fin (2 * n) := fun j => ⟨j, by lia⟩
  let F : (Fin (2 * n) → ℝ) → Lex (Fin n → ℝ) := fun t => toLex fun j => t (e j)
  let G : (Fin (2 * n) → ℝ) → Lex (Fin n → ℝ) := fun t => toLex fun j => t (Fin.rev (e j))
  let A : Finset (Lex (Fin n → ℝ)) := (Fintype.piFinset fun j => Λ (e j)).map toLex.toEmbedding
  let A' : Finset (Lex (Fin n → ℝ)) :=
    (Fintype.piFinset fun j => Λ (Fin.rev (e j))).map toLex.toEmbedding
  have hF : ∀ t ∈ T, F t ∈ A := fun t ht =>
    Finset.mem_map_of_mem _ (Fintype.mem_piFinset.2 fun j => hT t ht _)
  have hG : ∀ t ∈ T, G t ∈ A' := fun t ht =>
    Finset.mem_map_of_mem _ (Fintype.mem_piFinset.2 fun j => hT t ht _)
  have hcard : ∀ s : Fin n → Fin (2 * n),
      ((Fintype.piFinset fun j => Λ (s j)).map toLex.toEmbedding).card ≤ M ^ n := fun s => by
    rw [Finset.card_map, Fintype.card_piFinset]
    exact (Finset.prod_le_pow_card _ _ _ fun j _ => hΛ _).trans (by simp)
  have hFm : ∀ t ∈ T, ∀ t' ∈ T, R t t' → F t ≤ F t' := by
    intro t ht t' ht' hR
    by_contra! h
    obtain ⟨i, hi, hlt⟩ := h
    refine absurd (hfirst t ht t' ht' hR (e i) fun j hj => ?_) (not_le.2 hlt)
    exact (hi ⟨j, lt_trans hj i.2⟩ hj).symm
  have hGm : ∀ t ∈ T, ∀ t' ∈ T, R t t' → G t ≤ G t' := by
    intro t ht t' ht' hR
    by_contra! h
    obtain ⟨i, hi, hlt⟩ := h
    refine absurd (hlast t ht t' ht' hR (Fin.rev (e i)) fun j hj => ?_) (not_le.2 hlt)
    have hj' : (Fin.rev j).1 < i := Fin.rev_lt_iff.2 hj
    have h := (hi ⟨Fin.rev j, lt_trans hj' i.2⟩ hj').symm
    have he : Fin.rev (e ⟨Fin.rev j, lt_trans hj' i.2⟩) = j := Fin.rev_rev j
    change t (Fin.rev (e _)) = t' (Fin.rev (e _)) at h
    rwa [he] at h
  let r : (Fin (2 * n) → ℝ) → ℕ := fun t => (A.filter (· < F t)).card + (A'.filter (· < G t)).card
  have hr : ∀ t ∈ T, r t < 2 * M ^ n := fun t ht => by
    have h1 := (rank_lt A (hF t ht)).trans_le (hcard _)
    have h2 := (rank_lt A' (hG t ht)).trans_le (hcard _)
    simp only [r]
    lia
  have hinj' : ∀ t ∈ T, ∀ t' ∈ T, R t t' → r t = r t' → t = t' := by
    intro t ht t' ht' hR hrr
    have h1 := hFm t ht t' ht' hR
    have h2 := hGm t ht t' ht' hR
    have h1' := rank_mono A h1
    have h2' := rank_mono A' h2
    simp only [r] at hrr
    have e1 : F t = F t' := h1.eq_of_not_lt fun h => by
      have := rank_strict A (hF t ht) h
      lia
    have e2 : G t = G t' := h2.eq_of_not_lt fun h => by
      have := rank_strict A' (hG t ht) h
      lia
    funext i
    by_cases hi : i.1 < n
    · exact congrFun (toLex.injective e1) ⟨i, hi⟩
    · have hi' : (Fin.rev i).1 < n := by rw [Fin.val_rev]; lia
      have h := congrFun (toLex.injective e2) ⟨Fin.rev i, hi'⟩
      have he : Fin.rev (e ⟨Fin.rev i, hi'⟩) = i := Fin.rev_rev i
      change t (Fin.rev (e _)) = t' (Fin.rev (e _)) at h
      rwa [he] at h
  have hinj : InjOn r T := fun t ht t' ht' h => (htot t ht t' ht').elim
    (fun hR => hinj' t ht t' ht' hR h) fun hR => (hinj' t' ht' t ht hR h.symm).symm
  calc T.encard = (r '' T).encard := hinj.encard_image.symm
    _ ≤ ((Finset.range (2 * M ^ n) : Finset ℕ) : Set ℕ).encard :=
        encard_le_encard (by rintro _ ⟨t, ht, rfl⟩; simpa using hr t ht)
    _ = (2 * M ^ n : ℕ) := by rw [encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- **Lemma 6.3**. -/
theorem ShallowCount.proof : ShallowCount.Stmt := by
  intro B hB k n M lo mid hi u v f g θ Λ hlmh hord huv hf hθ hg hΛ
  have hcoord : Continuous fun x : B => x.1 k := by fun_prop
  have hgt : ∀ t : Fin (2 * n) → ℝ, Continuous fun x => g x + ∑ i, t i * f i x := fun t =>
    hg.add (continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).1)
  -- where the shifts agree on one side of `ℓ i`, the difference is one term
  have hdiff : ∀ (t t' : Fin (2 * n) → ℝ) (i : Fin (2 * n)) (x : B),
      (∀ j, j ≠ i → t j = t' j ∨ f j x = 0) →
      g x + ∑ j, t j * f j x = g x + ∑ j, t' j * f j x + (t i - t' i) * f i x := by
    intro t t' i x h
    have : ∑ j, t j * f j x - ∑ j, t' j * f j x = (t i - t' i) * f i x := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · ring
      · intro j _ hj
        rcases h j hj with h | h <;> simp [h]
      · simp
    linarith
  have hgap : ∀ (t t' : Fin (2 * n) → ℝ) (i : Fin (2 * n)), t i ∈ Λ i → t' i ∈ Λ i → t' i < t i →
      2 * θ ≤ t i - t' i := fun t t' i h h' hlt => by
    have : 2 * θ ≤ |t i - t' i| := (hΛ i).2 h h' hlt.ne'
    rwa [abs_of_pos (sub_pos.2 hlt)] at this
  let S (t : Fin (2 * n) → ℝ) (b : ℝ) : Prop :=
    v ∈ connectedComponentIn {y | b < g y + ∑ i, t i * f i y} u ∧
      ∀ x ∈ connectedComponentIn {y | b < g y + ∑ i, t i * f i y} u ∩
        {x : B | ∃ i, x.1 k ∈ Ioo (lo i) (hi i)}, g x + ∑ i, t i * f i x ≤ b + θ
  refine encard_le_of_lex (Λ := Λ) (fun i => (hΛ i).1) (fun t ht => ht.1)
    (fun t t' => ∃ b b', b ≤ b' ∧ S t b ∧ S t' b') ?_ ?_ ?_
  · rintro t ⟨-, b, h⟩ t' ⟨-, b', h'⟩
    rcases le_total b b' with hb | hb
    · exact Or.inl ⟨b, b', hb, h, h'⟩
    · exact Or.inr ⟨b', b, hb, h', h⟩
  · rintro t ⟨ht, -⟩ t' ⟨ht', -⟩ ⟨b, b', hb, h, h'⟩ i hi'
    by_contra! hlt
    have hgi := hgap t t' i (ht i) (ht' i) hlt
    have hz : ∀ x : B, x.1 k ≤ mid i → ∀ j, j ≠ i → t j = t' j ∨ f j x = 0 := by
      intro x hx j hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact Or.inl (hi' j hj)
      · right
        by_contra h0
        linarith [((hf j).2.2.1 x h0).1, hord i j hj, (hlmh i).2]
    refine shallow_step hB (hgt t') hcoord hb h'.1 (m := mid i) (θ := θ)
      (by linarith [(huv i).1, (hlmh i).1]) (by linarith [(huv i).2, (hlmh i).2])
      (fun x hx => ?_) (fun x hx => ?_) hθ fun x hx hxm => h.2 x ⟨hx, i, ?_⟩
    · rw [hdiff t t' i x (hz x hx)]
      nlinarith [((hf i).2.1 x).1]
    · rw [hdiff t t' i x (hz x hx.le), (hf i).2.2.2 x hx]
      linarith
    · rw [show x.1 k = mid i from hxm]
      exact hlmh i
  · rintro t ⟨ht, -⟩ t' ⟨ht', -⟩ ⟨b, b', hb, h, h'⟩ i hi'
    by_contra! hlt
    have hgi := hgap t t' i (ht i) (ht' i) hlt
    have hz : ∀ x : B, -x.1 k ≤ -mid i → ∀ j, j ≠ i → t j = t' j ∨ f j x = 0 := by
      intro x hx j hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · right
        by_contra h0
        linarith [((hf j).2.2.1 x h0).2, hord j i hj, (hlmh i).1]
      · exact Or.inl (hi' j hj)
    have h1 := h.2
    rw [connectedComponentIn_eq h.1] at h1
    have h2 := h'.1
    have h3 := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, h'.1⟩)
    rw [connectedComponentIn_eq h'.1] at h3
    refine shallow_step hB (hgt t') (p := fun x => -x.1 k) hcoord.neg hb h3 (m := -mid i) (θ := θ)
      (by linarith [(huv i).2, (hlmh i).2]) (by linarith [(huv i).1, (hlmh i).1])
      (fun x hx => ?_) (fun x hx => ?_) hθ fun x hx hxm => h1 x ⟨hx, i, ?_⟩
    · rw [hdiff t t' i x (hz x hx)]
      nlinarith [((hf i).2.1 x).1]
    · rw [hdiff t t' i x (hz x hx.le), (hf i).2.2.2 x (neg_injective hx)]
      linarith
    · rw [show x.1 k = mid i from neg_injective hxm]
      exact hlmh i

end PlanarASD
