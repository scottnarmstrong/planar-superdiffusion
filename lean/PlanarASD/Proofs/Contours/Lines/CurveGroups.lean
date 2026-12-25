module

public import PlanarASD.Proofs.Contours.Lines.Groups
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The groups of curves, proof of Proposition 9.2 (`CurveGroups.Stmt`). Each side is divided into
`N = ⌈l/θ⌉` segments. A curve falls in the class given by the two segments of its end points (one
curve `o` is alone, and each segment is cut at the angle of `o`). Since the angles of the end
points are in the same or in the reverse order on the two squares, the classes form a chain: there
are at most `8 N + 1` of them, and the arcs spanned by different classes do not overlap. -/

public section

open Set Real

namespace PlanarASD.CurveLines

/-- The number of division angles up to `t`, the angles being measured from `θ`. -/
noncomputable def cellNo (N : ℕ) (θ t : ℝ) : ℕ :=
  ((Finset.range (4 * N)).filter fun k : ℕ => rel θ (divAngle N k) ≤ t).card

lemma cellNo_mono (N : ℕ) (θ : ℝ) : Monotone (cellNo N θ) := by
  intro a b hab
  refine Finset.card_le_card fun k hk => ?_
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans hab⟩

lemma cellNo_le (N : ℕ) (θ t : ℝ) : cellNo N θ t ≤ 4 * N :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Two angles with the same number lie between the same two division angles. -/
lemma exists_cell {N : ℕ} (hN : 0 < N) {θ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 2 * π)
    (h : cellNo N θ a = cellNo N θ b) :
    ∃ m : ℤ, divAngle N m ≤ θ + a ∧ θ + b < divAngle N (m + 1) := by
  obtain ⟨m, h1, h2⟩ := exists_divAngle hN (θ + a)
  refine ⟨m, h1, lt_of_not_ge fun hc => ?_⟩
  set c := divAngle N (m + 1) - θ with hcd
  have c0 : a < c := by linarith
  have c1 : c ≤ b := by linarith
  have M0 : (0 : ℤ) < (4 * N : ℕ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) hN
  set r := (m + 1) % ((4 * N : ℕ) : ℤ) with hr
  set t := (m + 1) / ((4 * N : ℕ) : ℤ) with ht
  have r0 : 0 ≤ r := Int.emod_nonneg _ M0.ne'
  have r1 : r < (4 * N : ℕ) := Int.emod_lt_of_pos _ M0
  have e : m + 1 = r + (4 * t) * N := by
    rw [hr, ht]
    have := Int.emod_add_mul_ediv (m + 1) ((4 * N : ℕ) : ℤ)
    push_cast at this ⊢
    linear_combination -this
  have ed : divAngle N (m + 1) = divAngle N r + t * (2 * π) := by
    rw [e, divAngle_add_mul hN]
    push_cast
    ring
  have hrel : rel θ (divAngle N r) = c := by
    have h3 : rel θ (divAngle N r) = toIcoMod two_pi_pos 0 c := by
      have e2 : c = (divAngle N r - θ) + t • (2 * π) := by
        rw [hcd, ed, zsmul_eq_mul]
        ring
      rw [rel, e2, toIcoMod_add_zsmul]
    rw [h3, toIcoMod_eq_self two_pi_pos, zero_add]
    exact ⟨(ha.trans c0.le), c1.trans_lt hb⟩
  have hk : r.toNat ∈ (Finset.range (4 * N)).filter (fun k : ℕ => rel θ (divAngle N k) ≤ b) := by
    rw [Finset.mem_filter, Finset.mem_range, Int.toNat_of_nonneg r0]
    exact ⟨by omega, hrel.le.trans c1⟩
  have hk' : r.toNat ∉ (Finset.range (4 * N)).filter (fun k : ℕ => rel θ (divAngle N k) ≤ a) := by
    rw [Finset.mem_filter, Int.toNat_of_nonneg r0, hrel]
    exact fun h => not_le.2 c0 h.2
  have hsub : (Finset.range (4 * N)).filter (fun k : ℕ => rel θ (divAngle N k) ≤ a) ⊂
      (Finset.range (4 * N)).filter (fun k : ℕ => rel θ (divAngle N k) ≤ b) := by
    refine ⟨fun k hk2 => ?_, fun h => hk' (h hk)⟩
    rw [Finset.mem_filter] at hk2 ⊢
    exact ⟨hk2.1, hk2.2.trans hab⟩
  exact (Finset.card_lt_card hsub).ne h

/-- An angle between two members of a class belongs to the class. -/
lemma class_sandwich {ι : Type*} {f h : ι → ℝ} {cf ch : ℝ → ℕ} (hcf : Monotone cf)
    (hch : Monotone ch) (hfinj : ∀ i j, f i = f j → i = j)
    (hrel : (∀ i j, f i < f j → h i < h j) ∨ (∀ i j, f i < f j → h j < h i))
    {a b c : ι} (h1 : f a ≤ f c) (h2 : f c ≤ f b) (e1 : cf (f a) = cf (f b))
    (e2 : ch (h a) = ch (h b)) : cf (f c) = cf (f a) ∧ ch (h c) = ch (h a) := by
  refine ⟨le_antisymm ((hcf h2).trans_eq e1.symm) (hcf h1), ?_⟩
  rcases h1.eq_or_lt with h1 | h1
  · rw [hfinj _ _ h1]
  rcases h2.eq_or_lt with h2 | h2
  · rw [hfinj _ _ h2, e2]
  rcases hrel with hr | hr
  · have x1 := hr _ _ h1
    have x2 := hr _ _ h2
    exact le_antisymm ((hch x2.le).trans_eq e2.symm) (hch x1.le)
  · have x1 := hr _ _ h1
    have x2 := hr _ _ h2
    exact le_antisymm (hch x1.le) (e2.le.trans (hch x2.le))

/-- The segments of the classes, on one square. -/
lemma exists_grouping {z : Plane} {l θ : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) (hNθ : l / N ≤ θ)
    {ι K : Type*} [DecidableEq K] {n : ℕ} (eq : Fin n ≃ Option K) {x : ι → Plane}
    (o : ι) (θ₀ : ℝ) (f : ι → ℝ) (hx : ∀ j, x j = bd z l (θ₀ + f j)) (f0 : f o = 0)
    (frange : ∀ j, f j ∈ Ico 0 (2 * π)) (key : ι → Option K) (hko : ∀ j, key j = none ↔ j = o)
    (hsurj : ∀ k : K, ∃ j, key j = some k) [Finite ι]
    (hcell : ∀ a b, a ≠ o → key a = key b → cellNo N θ₀ (f a) = cellNo N θ₀ (f b))
    (hsep : ∀ a b a' b' c, key a ≠ none → key a = key b → key a' = key b' → key a ≠ key a' →
      f a ≤ f c → f c ≤ f b → f a' ≤ f c → f c < f b' → False) :
    ∃ I : Fin n → AxisSegment, ∀ x' : ι → Plane, x' = x →
      (∀ m, (I m).lo ≤ (I m).hi) ∧ (∀ m, (I m).hi - (I m).lo ≤ θ) ∧
      (∀ m, (I m).carrier ⊆ frontier (closedSquare z l)) ∧
      (Pairwise fun m m' => Disjoint (I m).inner (I m').inner) ∧
      ∀ j, x' j ∈ (I (eq.symm (key j))).carrier := by
  classical
  have := Fintype.ofFinite ι
  -- the angles spanned by a class
  have span : ∀ e : Option K, ∃ A B : ℝ, A ≤ B ∧ θ₀ ≤ A ∧ B < θ₀ + 2 * π ∧
      (∃ m, divAngle N m ≤ A ∧ B ≤ divAngle N (m + 1)) ∧ (∀ j, key j = e → θ₀ + f j ∈ Icc A B) ∧
      (e = none → A = B) ∧
      (e ≠ none → ∃ a b, key a = e ∧ key b = e ∧ A = θ₀ + f a ∧ B = θ₀ + f b) := by
    intro e
    cases e with
    | none =>
      obtain ⟨m, h1, h2⟩ := exists_divAngle hN θ₀
      refine ⟨θ₀, θ₀, le_rfl, le_rfl, by linarith [two_pi_pos], ⟨m, h1, h2.le⟩, fun j hj => ?_,
        fun _ => rfl, fun h => absurd rfl h⟩
      rw [(hko j).1 hj, f0, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    | some k =>
      set J := Finset.univ.filter fun j => key j = some k with hJ
      have Jne : J.Nonempty := by
        obtain ⟨j, hj⟩ := hsurj k
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      obtain ⟨a, ha, hmin⟩ := J.exists_min_image f Jne
      obtain ⟨b, hb, hmax⟩ := J.exists_max_image f Jne
      have ka : key a = some k := (Finset.mem_filter.1 ha).2
      have kb : key b = some k := (Finset.mem_filter.1 hb).2
      have hao : a ≠ o := fun h => by
        rw [(hko a).2 h] at ka
        exact Option.some_ne_none _ ka.symm
      have hab : f a ≤ f b := hmin b hb
      obtain ⟨m, h1, h2⟩ := exists_cell hN (frange a).1 hab (frange b).2
        (hcell a b hao (ka.trans kb.symm))
      refine ⟨θ₀ + f a, θ₀ + f b, add_le_add_right hab _, le_add_of_nonneg_right (frange a).1,
        add_lt_add_right (frange b).2 _, ⟨m, h1, h2.le⟩, fun j hj => ?_,
        fun h => absurd h (Option.some_ne_none _), fun _ => ⟨a, b, ka, kb, rfl, rfl⟩⟩
      have hj' : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      exact ⟨add_le_add_right (hmin j hj') _, add_le_add_right (hmax j hj') _⟩
  choose A B hAB hA hB hm hmem hnone hends using span
  have seg : ∀ e, ∃ I : AxisSegment, I.lo ≤ I.hi ∧ I.hi - I.lo ≤ l / N ∧
      I.carrier = bd z l '' Icc (A e) (B e) ∧ I.inner = bd z l '' Ioo (A e) (B e) := by
    intro e
    obtain ⟨m, h1, h2⟩ := hm e
    exact exists_segment hl hN h1 (hAB e) h2
  choose S hS1 hS2 hS3 hS4 using seg
  refine ⟨fun m => S (eq m), fun x' hx' => ⟨fun m => hS1 _, fun m => (hS2 _).trans hNθ,
    fun m => ?_, fun m m' hmm => ?_, fun j => ?_⟩⟩
  · rw [hS3]
    rintro _ ⟨α, -, rfl⟩
    exact bd_mem_frontier hl α
  · have hne : eq m ≠ eq m' := eq.injective.ne hmm
    dsimp only
    have empty : ∀ e, e = none → (S e).inner = ∅ := by
      intro e he
      rw [hS4, hnone e he, Ioo_self, image_empty]
    by_cases h1 : eq m = none
    · rw [empty _ h1]
      exact empty_disjoint _
    by_cases h2 : eq m' = none
    · rw [empty _ h2]
      exact disjoint_empty _
    rw [hS4, hS4]
    refine disjoint_left.2 ?_
    rintro w ⟨α, hα, rfl⟩ ⟨α', hα', hw⟩
    have sub : ∀ e, Ioo (A e) (B e) ⊆ Ico θ₀ (θ₀ + 2 * π) := fun e t ht =>
      ⟨(hA e).trans ht.1.le, ht.2.trans (hB e)⟩
    have e : α' = α := bd_injOn hl θ₀ (sub _ hα') (sub _ hα) hw
    rw [e] at hα'
    obtain ⟨a, b, ka, kb, eA, eB⟩ := hends _ h1
    obtain ⟨a', b', ka', kb', eA', eB'⟩ := hends _ h2
    rw [eA, eB] at hα
    rw [eA', eB'] at hα'
    have n1 : key a ≠ none := ka ▸ h1
    have n2 : key a' ≠ none := ka' ▸ h2
    have n3 : key a ≠ key a' := by rwa [ka, ka']
    have e1 : key a = key b := ka.trans kb.symm
    have e2 : key a' = key b' := ka'.trans kb'.symm
    have o1 := hα.1
    have o2 := hα.2
    have o3 := hα'.1
    have o4 := hα'.2
    rcases le_total (f a) (f a') with h | h
    · exact hsep a b a' b' a' n1 e1 e2 n3 h (by linarith) le_rfl (by linarith)
    · exact hsep a' b' a b a n2 e2 e1 n3.symm h (by linarith) le_rfl (by linarith)
  · dsimp only
    rw [hx', Equiv.apply_symm_apply, hS3]
    exact ⟨_, hmem _ j rfl, (hx j).symm⟩

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines

/-- **The groups of curves**, proof of Proposition 9.2. -/
theorem CurveGroups.proof : CurveGroups.Stmt := by
  refine ⟨20, by norm_num, fun z z' l θ hθ hθl hdisj ι _ γ x y F => ?_⟩
  classical
  have := Fintype.ofFinite ι
  have hl : 0 < l := hθ.trans_le hθl
  have h1 : 1 ≤ l / θ := (one_le_div hθ).2 hθl
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
  · refine ⟨0, fun j => isEmptyElim j, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · rw [Nat.cast_zero]
      positivity
    all_goals
      exact ⟨fun m => m.elim0, fun m => m.elim0, fun m => m.elim0, fun m => m.elim0,
        fun j => isEmptyElim j⟩
  set N := ⌈l / θ⌉₊ with hNdef
  have hN : 0 < N := Nat.ceil_pos.2 (div_pos hl hθ)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : l / θ ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * (l / θ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ l / θ from div_nonneg hl.le hθ.le)
    linarith
  have hNθ : l / N ≤ θ := by
    rw [div_le_iff₀ hNr]
    have := (div_le_iff₀ hθ).1 hN1
    linarith
  choose α hα using fun j => exists_bd_eq (F.start_mem j).2
  choose τ hτ using fun j => exists_bd_eq (F.end_mem j).2
  obtain ⟨inj1, inj2, pos1, pos2, hord⟩ := order_of_family hl hl hdisj F o hα hτ
  set u : ι → ℝ := fun j => rel (α o) (α j) with hu
  set v : ι → ℝ := fun j => rel (τ o) (τ j) with hv
  set cu := cellNo N (α o) with hcu
  set cv := cellNo N (τ o) with hcv
  have u0 : u o = 0 := rel_self _
  have v0 : v o = 0 := rel_self _
  -- the order, for all curves other than `o`
  have relU : (∀ i j : {j // j ≠ o}, u i < u j → v i < v j) ∨
      (∀ i j : {j // j ≠ o}, u i < u j → v j < v i) := by
    rcases hord with h | h
    · exact Or.inl fun i j => h i j i.2 j.2
    · exact Or.inr fun i j => h i j i.2 j.2
  have relV : (∀ i j : {j // j ≠ o}, v i < v j → u i < u j) ∨
      (∀ i j : {j // j ≠ o}, v i < v j → u j < u i) := by
    have uinj : ∀ i j : {j // j ≠ o}, i ≠ j → u i < u j ∨ u j < u i := by
      intro i j hij
      exact lt_or_gt_of_ne fun h => hij (Subtype.ext (inj1 _ _ h))
    rcases relU with h | h
    · refine Or.inl fun i j hv' => ?_
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hv'
      rcases uinj i j hij with h' | h'
      · exact h'
      · exact absurd (h j i h') (not_lt.2 hv'.le)
    · refine Or.inr fun i j hv' => ?_
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hv'
      rcases uinj i j hij with h' | h'
      · exact absurd (h i j h') (not_lt.2 hv'.le)
      · exact h'
  set p : ι → ℕ × ℕ := fun j => (cu (u j), cv (v j)) with hp
  set K : Finset (ℕ × ℕ) := (Finset.univ.filter fun j => j ≠ o).image p with hK
  have memK : ∀ j, j ≠ o → p j ∈ K := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  set key : ι → Option K := fun j => if h : j = o then none else some ⟨p j, memK j h⟩ with hkey
  have hko : ∀ j, key j = none ↔ j = o := by
    intro j
    simp only [hkey]
    split
    · rename_i h
      exact iff_of_true rfl h
    · rename_i h
      exact iff_of_false (Option.some_ne_none _) h
  have kp : ∀ a b, a ≠ o → key a = key b → b ≠ o ∧ p a = p b := by
    intro a b ha h
    have hb : b ≠ o := fun hb => ha ((hko a).1 (h.trans ((hko b).2 hb)))
    simp only [hkey, dite_eq_right ha, dite_eq_right hb, Option.some.injEq, Subtype.mk.injEq] at h
    exact ⟨hb, h⟩
  have hsurj : ∀ k : K, ∃ j, key j = some k := by
    rintro ⟨k, hk⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hjo := (Finset.mem_filter.1 hj).2
    exact ⟨j, by simp only [hkey, dite_eq_right hjo]⟩
  -- the classes form a chain
  have Kcard : K.card ≤ 8 * N + 1 := by
    set g : ℕ × ℕ → ℕ := fun q =>
      q.1 + if (∀ i j : {j // j ≠ o}, u i < u j → v i < v j) then q.2 else 4 * N - q.2 with hg
    have ginj : InjOn g K := by
      intro q hq q' hq' h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hq'
      have hjo := (Finset.mem_filter.1 hj).2
      have hjo' := (Finset.mem_filter.1 hj').2
      -- it suffices to treat `u j ≤ u j'`
      have main : ∀ a b : ι, a ≠ o → b ≠ o → u a ≤ u b → g (p a) = g (p b) → p a = p b := by
        intro a b ha hb hab heq
        rcases hab.eq_or_lt with hab | hab
        · rw [inj1 _ _ hab]
        have h1 : cu (u a) ≤ cu (u b) := cellNo_mono _ _ hab.le
        have c1 : cv (v a) ≤ 4 * N := cellNo_le _ _ _
        have c2 : cv (v b) ≤ 4 * N := cellNo_le _ _ _
        simp only [hg, hp] at heq ⊢
        by_cases hmono : ∀ i j : {j // j ≠ o}, u i < u j → v i < v j
        · rw [ite_eq_left hmono, ite_eq_left hmono] at heq
          have h2 : cv (v a) ≤ cv (v b) := cellNo_mono _ _ (hmono ⟨a, ha⟩ ⟨b, hb⟩ hab).le
          exact Prod.ext (show cu (u a) = cu (u b) by omega)
            (show cv (v a) = cv (v b) by omega)
        · rw [ite_eq_right hmono, ite_eq_right hmono] at heq
          have hanti := relU.resolve_left hmono
          have h2 : cv (v b) ≤ cv (v a) := cellNo_mono _ _ (hanti ⟨a, ha⟩ ⟨b, hb⟩ hab).le
          exact Prod.ext (show cu (u a) = cu (u b) by omega)
            (show cv (v a) = cv (v b) by omega)
      rcases le_total (u j) (u j') with h' | h'
      · exact main j j' hjo hjo' h' h
      · exact (main j' j hjo' hjo h' h.symm).symm
    have hmaps : K.image g ⊆ Finset.range (8 * N + 1) := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have c1 : cu (u j) ≤ 4 * N := cellNo_le _ _ _
      have c2 : cv (v j) ≤ 4 * N := cellNo_le _ _ _
      rw [Finset.mem_range]
      simp only [hg, hp]
      split <;> omega
    have := Finset.card_le_card hmaps
    rwa [Finset.card_image_of_injOn ginj, Finset.card_range] at this
  set eq : Fin (K.card + 1) ≃ Option K :=
    (finSuccEquiv K.card).trans (Equiv.optionCongr K.equivFin.symm) with heq
  -- the separation of the classes
  have sep : ∀ (f h : ι → ℝ) (cf ch : ℝ → ℕ), Monotone cf → Monotone ch →
      (∀ i j, f i = f j → i = j) → (∀ j, j ≠ o → 0 < f j) → f o = 0 →
      ((∀ i j : {j // j ≠ o}, f i < f j → h i < h j) ∨
        (∀ i j : {j // j ≠ o}, f i < f j → h j < h i)) →
      (∀ a b, a ≠ o → b ≠ o → (p a = p b ↔ cf (f a) = cf (f b) ∧ ch (h a) = ch (h b))) →
      ∀ a b a' b' c, key a ≠ none → key a = key b → key a' = key b' → key a ≠ key a' →
        f a ≤ f c → f c ≤ f b → f a' ≤ f c → f c < f b' → False := by
    intro f h cf ch hcf hch finj fpos f0 frel hpk a b a' b' c na e1 e2 ne h1 h2 h3 h4
    have ha : a ≠ o := fun h' => na ((hko a).2 h')
    have ha' : a' ≠ o := by
      intro h'
      have hb' : b' = o := (hko b').1 (e2.symm.trans ((hko a').2 h'))
      rw [h', f0] at h3
      rw [hb', f0] at h4
      exact lt_irrefl _ (h3.trans_lt h4)
    obtain ⟨hb, pab⟩ := kp a b ha e1
    obtain ⟨hb', pab'⟩ := kp a' b' ha' e2
    have hc : c ≠ o := by
      intro h'
      rw [h', f0] at h1
      exact absurd h1 (not_le.2 (fpos a ha))
    have key_eq : ∀ a b : ι, a ≠ o → b ≠ o → f a ≤ f c → f c ≤ f b → p a = p b → p c = p a := by
      intro a b ha hb h1 h2 pab
      have q := (hpk a b ha hb).1 pab
      have s := class_sandwich (ι := {j // j ≠ o}) (f := fun j => f j) (h := fun j => h j)
        hcf hch (fun i j e => Subtype.ext (finj _ _ e)) frel (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        (c := ⟨c, hc⟩) h1 h2 q.1 q.2
      exact (hpk c a hc ha).2 s
    have k1 := key_eq a b ha hb h1 h2 pab
    have k2 := key_eq a' b' ha' hb' h3 h4.le pab'
    have : p a = p a' := k1.symm.trans k2
    apply ne
    simp only [hkey, dite_eq_right ha, dite_eq_right ha', this]
  have pk1 : ∀ a b, a ≠ o → b ≠ o → (p a = p b ↔ cu (u a) = cu (u b) ∧ cv (v a) = cv (v b)) :=
    fun a b _ _ => Prod.ext_iff
  have pk2 : ∀ a b, a ≠ o → b ≠ o → (p a = p b ↔ cv (v a) = cv (v b) ∧ cu (u a) = cu (u b)) :=
    fun a b _ _ => Prod.ext_iff.trans and_comm
  have xu : ∀ j, x j = bd z l (α o + u j) := fun j => by rw [hα j, hu, bd_rel]
  have yv : ∀ j, y j = bd z' l (τ o + v j) := fun j => by rw [hτ j, hv, bd_rel]
  obtain ⟨I, hI⟩ := exists_grouping (z := z) hl hN hNθ eq o (α o) u xu u0
    (fun j => rel_mem _ _) key hko hsurj
    (fun a b ha h => congrArg Prod.fst (kp a b ha h).2)
    (sep u v cu cv (cellNo_mono _ _) (cellNo_mono _ _) inj1 pos1 u0 relU pk1)
  obtain ⟨I', hI'⟩ := exists_grouping (z := z') hl hN hNθ eq o (τ o) v yv v0
    (fun j => rel_mem _ _) key hko hsurj
    (fun a b ha h => congrArg Prod.snd (kp a b ha h).2)
    (sep v u cv cu (cellNo_mono _ _) (cellNo_mono _ _) inj2 pos2 v0 relV pk2)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hI x rfl
  obtain ⟨b1, b2, b3, b4, b5⟩ := hI' y rfl
  refine ⟨K.card + 1, fun j => eq.symm (key j), I, I', ?_, ⟨a1, a2, a3, a4, a5⟩,
    ⟨b1, b2, b3, b4, b5⟩⟩
  have hc : ((K.card + 1 : ℕ) : ℝ) ≤ 8 * N + 2 := by
    have : ((K.card + 1 : ℕ) : ℝ) ≤ ((8 * N + 2 : ℕ) : ℝ) := by exact_mod_cast by omega
    exact_mod_cast this
  have : (1 : ℝ) ≤ N := h1.trans hN1
  linarith

end PlanarASD

end
