module

public import PlanarASD.Statements.Insertion.Sites
import PlanarASD.Proofs.Insertion.NewLaw.Number
import PlanarASD.Proofs.Topology.Thresholds

/-! # Few squares and many sites (`FewSites.Stmt`), Lemma 10.8

`InOut` compares, for a list of `k` sites with separated squares, the probability that they are
ready with that of an event `𝒪_i`. One stream belongs to few of the events `𝒪_i`, and a stream of
the lemma belongs to many lists. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Few

/-- If every point of `E` lies in at least `n` of the sets `A i`, then `n P(E)` is at most the sum
of their measures. The sets need not be measurable. -/
private theorem many_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Finset ι)
    (A : ι → Set Ω) (E : Set Ω) (n : ℝ≥0∞)
    (h : ∀ x ∈ E, n ≤ ∑ i ∈ T, (A i).indicator 1 x) : n * P E ≤ ∑ i ∈ T, P (A i) := by
  set B : ι → Set Ω := fun i => toMeasurable P (A i) with hB
  have m : ∀ i, Measurable ((B i).indicator (1 : Ω → ℝ≥0∞)) := fun i =>
    measurable_one.indicator (measurableSet_toMeasurable _ _)
  have sub : E ⊆ {x | n ≤ ∑ i ∈ T, (B i).indicator 1 x} := fun x hx =>
    (h x hx).trans (Finset.sum_le_sum fun i _ =>
      indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => zero_le) x)
  refine (mul_le_mul_right (measure_mono sub) _).trans ?_
  refine (mul_meas_ge_le_lintegral (Finset.measurable_fun_sum _ fun i _ => m i) n).trans_eq ?_
  rw [lintegral_finsetSum _ fun i _ => m i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

/-- If every point lies in at most `B` of the measurable sets `A i`, then the sum of their
probabilities is at most `B`. -/
private theorem sum_le_of_few {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ T, MeasurableSet (A i))
    (B : ℝ≥0∞) (h : ∀ x, ∑ i ∈ T, (A i).indicator 1 x ≤ B) : ∑ i ∈ T, P (A i) ≤ B := by
  have e : ∑ i ∈ T, P (A i) = ∫⁻ x, ∑ i ∈ T, (A i).indicator 1 x ∂P := by
    rw [lintegral_finsetSum _ fun i hi => measurable_one.indicator (hA i hi)]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hA i hi)).symm
  rw [e]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- "The square `Q` is accessible" is an open condition on the stream, §10.6. -/
private theorem isOpen_accessible (B : Set Plane) (p q : Plane) (w b : ℝ) (Q : Set Plane) :
    IsOpen {f : C(Plane, ℝ) | IsAccessible f B p q w b Q} := by
  have h1 := (PathEventsOpen.proof B Q {p}).preimage
    (show Continuous fun f : C(Plane, ℝ) => (f, b + w) by fun_prop)
  have h2 := (PathEventsOpen.proof B Q {q}).preimage
    (show Continuous fun f : C(Plane, ℝ) => (-f, -(b - w)) by fun_prop)
  convert h1.inter h2 using 1
  ext f
  simp only [IsAccessible, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
    exists_eq_left, ContinuousMap.neg_apply, neg_lt_neg_iff]

private theorem measurable_count {X : Type*} [MeasurableSpace X] (S : X → Set (Fin 2 → ℤ))
    (h : ∀ k, MeasurableSet {x | k ∈ S x}) : Measurable fun x => ((S x).encard : ℝ≥0∞) := by
  have e : (fun x => ((S x).encard : ℝ≥0∞)) =
      fun x => ∑' k, {x | k ∈ S x}.indicator 1 x := by
    funext x
    rw [← ENNReal.tsum_set_one, tsum_subtype (S x) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun _ => rfl
  rw [e]
  exact Measurable.tsum fun k => measurable_one.indicator (h k)

/-- The event `𝒪_i` of the proof of Lemma 10.8 is measurable. -/
private theorem measurableSet_shows (D : RareData) (w a L m b : ℝ) {k : ℕ} (i : Fin k → Site) :
    MeasurableSet {f : C(Plane, ℝ) | ShowsSites D w a L m b i f} := by
  have acc : ∀ (G : Set Plane) (q : Fin 2 → ℤ),
      MeasurableSet {f : C(Plane, ℝ) | q ∈ accessibleIn D f w a b G} := by
    intro G q
    exact (MeasurableSet.const (meshSquare a q ⊆ G)).inter
      (isOpen_accessible D.B D.p D.q w b (meshSquare a q)).measurableSet
  refine MeasurableSet.inter (s₁ := {f : C(Plane, ℝ) | ∀ j, ENNReal.ofReal m ≤
      ((accessibleIn D f w a b (bigSite L 2 (i j).1)).encard : ℝ≥0∞)}) ?_ ?_
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const (measurable_count _ (acc _))
  · refine measurableSet_lt (measurable_count _ fun q => ?_) measurable_const
    exact (acc D.Vp q).inter (MeasurableSet.const
      (∀ j, Disjoint (meshSquare a q) (bigSite L 20 (i j).1)))

/-- A square `2S'` that contains an accessible square meeting `20S` is near `S`. -/
private theorem near {L : ℝ} (hL : 0 < L) {s s' : Fin 2 → ℤ} {x : Plane}
    (h1 : x ∈ bigSite L 2 s') (h2 : x ∈ bigSite L 20 s) (e : Fin 2) :
    s' e ∈ Finset.Icc (s e - 11) (s e + 11) := by
  have a := abs_le.1 (h1 e)
  have b := abs_le.1 (h2 e)
  have ha : (meshCentre L s') e = L * (s' e + 1 / 2) := rfl
  have hb : (meshCentre L s) e = L * (s e + 1 / 2) := rfl
  rw [ha] at a
  rw [hb] at b
  have u : L * ((s' e : ℝ) - s e) ≤ L * 11 := by
    have := a.1
    have := b.2
    rw [mul_sub]
    linarith [mul_add L (s' e : ℝ) (1 / 2), mul_add L (s e : ℝ) (1 / 2)]
  have v : L * ((s e : ℝ) - s' e) ≤ L * 11 := by
    have := a.2
    have := b.1
    rw [mul_sub]
    linarith [mul_add L (s' e : ℝ) (1 / 2), mul_add L (s e : ℝ) (1 / 2)]
  have u' : s' e - s e ≤ 11 := by
    have := le_of_mul_le_mul_left u hL
    exact_mod_cast this
  have v' : s e - s' e ≤ 11 := by
    have := le_of_mul_le_mul_left v hL
    exact_mod_cast this
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

/-- `2S` lies in `V⁺` for a mesh square `S` that meets `V`. -/
private theorem big_two_subset {D : RareData} {L : ℝ} (hL : 0 < L) (hc : 3 * L ≤ D.c)
    {s : Fin 2 → ℤ} (h : (meshSquare L s ∩ D.V).Nonempty) : bigSite L 2 s ⊆ D.Vp := by
  obtain ⟨v, vs, vV⟩ := h
  intro x hx
  refine Metric.mem_cthickening_of_dist_le x v D.c D.V vV (le_trans ?_ hc)
  have co : ∀ e, |(x - v) e| ≤ 3 * L / 2 := by
    intro e
    have h1 : |x e - meshCentre L s e| ≤ 2 * L / 2 := hx e
    have h2 : |v e - meshCentre L s e| ≤ L / 2 := vs e
    have h3 := abs_sub_le (x e) (meshCentre L s e) (v e)
    rw [abs_sub_comm (meshCentre L s e)] at h3
    rw [PiLp.sub_apply]
    linarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_two]
  have sq : ∀ e, ‖(x - v) e‖ ^ 2 ≤ (3 * L / 2) ^ 2 := fun e =>
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using co e) 2
  have := sq 0
  have := sq 1
  nlinarith

/-- **How many lists fit to one stream?** Proof of Lemma 10.8. -/
private theorem few_lists {D : RareData} {w a L m b : ℝ} {k : ℕ} (hL : 0 < L)
    (hc : 3 * L ≤ D.c) (S : Finset Site) (hS : ∀ t ∈ S, t ∈ sites D.V L)
    (fiber : ∀ s : Fin 2 → ℤ, ((S.filter fun t => t.1 = s).card : ℝ) ≤ L ^ (-(7 / 10) : ℝ))
    (f : Plane → ℝ) (T : Finset (Fin k → Site)) (hT : ∀ i ∈ T, ∀ j, i j ∈ S)
    [DecidablePred fun i : Fin k → Site => ShowsSites D w a L m b i f] :
    ((T.filter fun i => ShowsSites D w a L m b i f).card : ℝ) ≤
      (529 * k * L ^ (-(7 / 10) : ℝ)) ^ k := by
  classical
  have B0 : 0 ≤ L ^ (-(7 / 10) : ℝ) := Real.rpow_nonneg hL.le _
  rcases (T.filter fun i => ShowsSites D w a L m b i f).eq_empty_or_nonempty with e | ⟨i, hi⟩
  · rw [e, Finset.card_empty, Nat.cast_zero]
    exact pow_nonneg (mul_nonneg (by positivity) B0) _
  obtain ⟨iT, Oi⟩ := Finset.mem_filter.1 hi
  set box : Fin k → Finset (Fin 2 → ℤ) := fun j =>
    Fintype.piFinset fun e => Finset.Icc ((i j).1 e - 11) ((i j).1 e + 11) with hbox
  set near_sq := Finset.univ.biUnion box with hsq
  set N := S.filter fun t => t.1 ∈ near_sq with hN
  have sub : (T.filter fun i' => ShowsSites D w a L m b i' f) ⊆
      Fintype.piFinset fun _ : Fin k => N := by
    intro i' hi'
    obtain ⟨i'T, Oi'⟩ := Finset.mem_filter.1 hi'
    refine Fintype.mem_piFinset.2 fun j' => Finset.mem_filter.2 ⟨hT i' i'T j', ?_⟩
    have meets := (hS _ (hT i' i'T j')).1
    have two := big_two_subset hL hc meets
    obtain ⟨q, hq, j, hj⟩ : ∃ q ∈ accessibleIn D f w a b (bigSite L 2 (i' j').1),
        ∃ j, ¬Disjoint (meshSquare a q) (bigSite L 20 (i j).1) := by
      by_contra hall
      have incl : accessibleIn D f w a b (bigSite L 2 (i' j').1) ⊆
          {q ∈ accessibleIn D f w a b D.Vp |
            ∀ j, Disjoint (meshSquare a q) (bigSite L 20 (i j).1)} := by
        intro q hq
        refine ⟨⟨hq.1.trans two, hq.2⟩, fun j => by_contra fun hd => hall ⟨q, hq, j, hd⟩⟩
      have h1 := (Oi'.1 j').trans (ENat.toENNReal_mono (encard_le_encard incl))
      exact (h1.trans_lt Oi.2).not_ge (by
        rcases le_total 0 m with h | h
        · exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [ENNReal.ofReal_of_nonpos (by linarith)]
          exact zero_le)
    obtain ⟨x, xq, x20⟩ := Set.not_disjoint_iff.1 hj
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Fintype.mem_piFinset.2 fun e => ?_⟩
    exact near hL (hq.1 xq) x20 e
  have boxcard : ∀ j, (box j).card = 529 := by
    intro j
    have e : ∀ x : ℤ, (Finset.Icc (x - 11) (x + 11)).card = 23 := fun x => by
      rw [Int.card_Icc]
      omega
    rw [hbox, Fintype.card_piFinset, Fin.prod_univ_two, e, e]
    norm_num
  have sqcard : near_sq.card ≤ 529 * k := by
    refine Finset.card_biUnion_le.trans_eq ?_
    rw [Finset.sum_congr rfl fun j _ => boxcard j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have Ncard : (N.card : ℝ) ≤ 529 * k * L ^ (-(7 / 10) : ℝ) := by
    have e : N.card = ∑ s ∈ near_sq, (S.filter fun t => t.1 = s).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Site => t.1) (s := N) (t := near_sq)
        fun t ht => (Finset.mem_filter.1 ht).2]
      refine Finset.sum_congr rfl fun s hs => congrArg _ ?_
      ext t
      simp only [hN, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hs⟩, h.2⟩⟩
    rw [e, Nat.cast_sum]
    refine (Finset.sum_le_sum fun s _ => fiber s).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sqcard) B0
  have h1 := Finset.card_le_card sub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) Ncard _

end Few

open Few

/-- **Lemma 10.8**. -/
theorem FewSites.proof_of (hI : InOut.Stmt) : FewSites.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ α hα c₁ hc₁ d hd D hD ω hω c₄ k c40
  obtain ⟨c₂, c20, hI⟩ := hI φ μ hφ hμ γ hγ α hα c₁ hc₁ d hd
  obtain ⟨a₂, a20, hI⟩ := hI D hD ω hω
  obtain ⟨L₀, hL₀, num⟩ := SiteNumber.proof D.V hD.isCompact.isBounded
  have c0 := hD.c_pos
  set ℓ : ℝ := min (min L₀ (D.c / 3)) (c₄ / (2 * (k + 1))) with hℓ
  have ℓ0 : 0 < ℓ := lt_min (lt_min hL₀.1 (by linarith)) (by positivity)
  set C : ℝ := (1058 * (k + 1) / (c₄ * c₂)) ^ k with hC
  have C0 : 0 < C := pow_pos (div_pos (by positivity) (mul_pos c40 c20)) _
  refine ⟨C, min a₂ (ℓ ^ (4 / ω)), C0, lt_min a20 (Real.rpow_pos_of_pos ℓ0 _), ?_⟩
  intro Ω _ P _ W ψ Y model a ha haa Λ b L w
  have a0 : 0 < a := by
    obtain ⟨n, rfl⟩ := ha
    positivity
  have ω0 := hω.1
  have La : L ≤ a ^ (ω / 4) := by
    have := Int.zpow_log_le_self (b := 3) (by norm_num) (Real.rpow_pos_of_pos a0 (ω / 4))
    exact_mod_cast this
  have Ltri : IsTriadic L := ⟨_, rfl⟩
  have L0 : 0 < L := zpow_pos (by norm_num) _
  have Lℓ : L ≤ ℓ := by
    refine La.trans ?_
    refine (Real.rpow_le_rpow a0.le (haa.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul ℓ0.le, show 4 / ω * (ω / 4) = 1 by field_simp, Real.rpow_one]
  have LL₀ : L ≤ L₀ := Lℓ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Lc : 3 * L ≤ D.c := by
    have := Lℓ.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have Lc4 : L ≤ c₄ / (2 * (k + 1)) := Lℓ.trans (min_le_right _ _)
  obtain ⟨-, -, fib, tot⟩ := num L Ltri LL₀
  have fin : (sites D.V L).Finite := by
    refine encard_ne_top_iff.1 fun h => ?_
    rw [h, ENat.toENNReal_top, top_le_iff] at tot
    exact ENNReal.ofReal_ne_top tot
  set S := fin.toFinset with hS
  have memS : ∀ t, t ∈ S ↔ t ∈ sites D.V L := fun t => fin.mem_toFinset
  have fiber : ∀ s : Fin 2 → ℤ,
      ((S.filter fun t => t.1 = s).card : ℝ) ≤ L ^ (-(7 / 10) : ℝ) := by
    intro s
    have e : {i ∈ sites D.V L | i.1 = s} = ↑(S.filter fun t => t.1 = s) := by
      ext t
      rw [Finset.coe_filter]
      exact and_congr_left' (memS t).symm
    have := fib s
    rw [e, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg L0.le _)] at this
    exact this
  set T : Finset (Fin k → Site) :=
    (Fintype.piFinset fun _ : Fin k => S).filter fun i => IsSeparatedList L i with hT
  have TS : ∀ i ∈ T, ∀ j, i j ∈ S := fun i hi =>
    Fintype.mem_piFinset.1 (Finset.mem_filter.1 hi).1
  set m : ℝ := siteCount c₁ γ α L a with hm
  set few : Set Ω := {ω' | ((accessibleIn D (ψ ω') w a b D.Vp).encard : ℝ≥0∞) <
    ENNReal.ofReal (m / 2)} with hfew
  set Ii : (Fin k → Site) → Set Ω := fun i => {ω' |
    ((accessibleIn D (ψ ω') w a b D.Vp).encard : ℝ≥0∞) < ENNReal.ofReal (m / 2) ∧
    ∀ j, IsReady d D Λ γ w L b (ψ ω') (Y (i j).2.1 (i j).2.2 ω') (i j)} with hIi
  set Oi : (Fin k → Site) → Set Ω := fun i => {ω' | ShowsSites D w a L m b i (ψ ω')} with hOi
  have ψm : Measurable ψ := model.stream.measurable
  have Om : ∀ i, MeasurableSet (Oi i) := fun i =>
    ψm (measurableSet_shows D w a L m b i)
  -- the sum of the probabilities of the events `𝒪_i`
  set B : ℝ := (529 * k * L ^ (-(7 / 10) : ℝ)) ^ k with hB
  have B0 : 0 ≤ B := pow_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg L0.le _)) _
  have sumO : ∑ i ∈ T, P (Oi i) ≤ ENNReal.ofReal B := by
    refine sum_le_of_few P T Oi (fun i _ => Om i) _ fun x => ?_
    have h1 := few_lists (w := w) (a := a) (m := m) (b := b) L0 Lc S (fun t => (memS t).1)
      fiber (ψ x) T TS
    have e : ∑ i ∈ T, (Oi i).indicator (1 : Ω → ℝ≥0∞) x =
        ((T.filter fun i => ShowsSites D w a L m b i (ψ x)).card : ℝ≥0∞) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [indicator_apply]
      rfl
    rw [e, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h1
  have sumI : ENNReal.ofReal c₂ ^ k * ∑ i ∈ T, P (Ii i) ≤ ENNReal.ofReal B := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) sumO
    exact hI Ω P W ψ Y model a ha (haa.trans (min_le_left _ _)) Λ b k i
      (fun j => (memS _).1 (TS i hi j)) (Finset.mem_filter.1 hi).2
  -- every stream of the lemma belongs to many lists
  set E : Set Ω := {ω' | ((accessibleIn D (ψ ω') w a b D.Vp).encard : ℝ≥0∞) <
      ENNReal.ofReal (m / 2) ∧
    ∃ F : Finset (Fin 2 → ℤ), IsSeparatedFamily L (F : Set (Fin 2 → ℤ)) ∧
      c₄ / L ≤ F.card ∧ ∀ s ∈ F, ∃ i ∈ sites D.V L, i.1 = s ∧
        IsReady d D Λ γ w L b (ψ ω') (Y i.2.1 i.2.2 ω') i} with hE
  change P E ≤ _
  set n : ℝ := (c₄ / (2 * L)) ^ k with hn
  have n0 : 0 < n := pow_pos (div_pos c40 (by positivity)) _
  have many : ∀ x ∈ E, ENNReal.ofReal n ≤ ∑ i ∈ T, (Ii i).indicator 1 x := by
    rintro x ⟨xfew, F, sep, card, sites_of⟩
    choose! τ τS τ1 τr using sites_of
    set G : (Fin k ↪ F) → Fin k → Site := fun e j => τ (e j).1 with hG
    have Ginj : Function.Injective G := by
      intro e e' h
      refine DFunLike.ext _ _ fun j => Subtype.ext ?_
      have := congrArg Prod.fst (congrFun h j)
      simp only [hG] at this
      rwa [τ1 _ (e j).2, τ1 _ (e' j).2] at this
    have GT : ∀ e, G e ∈ T ∧ x ∈ Ii (G e) := by
      intro e
      refine ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j =>
        (memS _).2 (τS _ (e j).2), fun j l jl => ?_⟩, xfew, fun j => τr _ (e j).2⟩
      have ne : (e j).1 ≠ (e l).1 := fun h => jl (e.injective (Subtype.ext h))
      simp only [hG]
      rw [τ1 _ (e j).2, τ1 _ (e l).2]
      exact sep (e j).2 (e l).2 ne
    have count : n ≤ (Fintype.card (Fin k ↪ F) : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      have big : 2 * ((k : ℝ) + 1) ≤ c₄ / L := by
        rw [le_div_iff₀ L0]
        rw [le_div_iff₀ (by positivity)] at Lc4
        linarith
      have kF : k ≤ F.card := by
        have : (k : ℝ) ≤ F.card := by
          have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        exact_mod_cast this
      have h1 : c₄ / (2 * L) ≤ ((F.card + 1 - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have e : c₄ / (2 * L) = c₄ / L / 2 := by ring
        rw [e]
        linarith
      refine (pow_le_pow_left₀ (div_nonneg c40.le (by positivity)) h1 k).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial F.card k
    have sub : Finset.univ.image G ⊆ T := by
      intro i hi
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hi
      exact (GT e).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
    rw [Finset.sum_image Ginj.injOn]
    have one : ∀ e, (Ii (G e)).indicator (1 : Ω → ℝ≥0∞) x = 1 := fun e =>
      indicator_of_mem (GT e).2 _
    rw [Finset.sum_congr rfl fun e _ => one e, Finset.sum_const, Finset.card_univ,
      nsmul_one, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal count
  have h1 := many_le P T Ii E (ENNReal.ofReal n) many
  have h2 : ENNReal.ofReal (c₂ ^ k * n) * P E ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul (pow_nonneg c20.le _), ENNReal.ofReal_pow c20.le, mul_assoc]
    exact (mul_le_mul_right h1 _).trans sumI
  have p0 : 0 < c₂ ^ k * n := mul_pos (pow_pos c20 _) n0
  have h3 : P E ≤ ENNReal.ofReal (B / (c₂ ^ k * n)) := by
    rw [ENNReal.ofReal_div_of_pos p0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 p0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ p0]
  have pw : L ^ (3 * (k : ℝ) / 10) * L ^ (-(k : ℝ)) = (L ^ (-(7 / 10) : ℝ)) ^ k := by
    rw [← Real.rpow_natCast (L ^ (-(7 / 10) : ℝ)), ← Real.rpow_mul L0.le, ← Real.rpow_add L0]
    congr 1
    ring
  have Lk : (L⁻¹) ^ k = L ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg L0.le, Real.rpow_natCast, inv_pow]
  have rhs : C * L ^ (3 * (k : ℝ) / 10) * (c₂ ^ k * n) =
      (529 * (k + 1) * L ^ (-(7 / 10) : ℝ)) ^ k := by
    have e : (1058 * (k + 1) / (c₄ * c₂)) * (c₂ * (c₄ / (2 * L))) =
        529 * ((k : ℝ) + 1) * L⁻¹ := by
      field_simp
      ring
    have e2 : C * (c₂ ^ k * n) = (529 * ((k : ℝ) + 1)) ^ k * L ^ (-(k : ℝ)) := by
      rw [hC, hn, ← mul_pow, ← mul_pow, e, mul_pow, Lk]
    rw [mul_right_comm, e2, mul_assoc, mul_comm (L ^ (-(k : ℝ))), pw, ← mul_pow]
  rw [rhs, hB]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg L0.le _)) ?_ _
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg L0.le _)

end PlanarASD
