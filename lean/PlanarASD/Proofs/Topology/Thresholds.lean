module

public import PlanarASD.Statements.Background.Topology.Paths
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thresholds and projections

Proofs of `Thresholds.Stmt` (§6.3), `PathEventsOpen.Stmt` (§6.1, proof of Proposition 6.2, §7.1,
§10.6) and `ProjectionInterval.Stmt` (proof of Proposition 6.2, proof of Proposition 9.2).
-/

public section

open Set Topology

namespace PlanarASD

section Threshold

variable {X : Type*} [TopologicalSpace X] {K E E' : Set X} {g : X → ℝ}

/-- The minimum of `g` along a path in a set on which `g` is continuous is attained. -/
private theorem exists_iInf_along_path (hg : ContinuousOn g K) (c : C(unitInterval, X))
    (hc : ∀ t, c t ∈ K) : (∃ t₀, (⨅ t, g (c t)) = g (c t₀)) ∧ ∀ t, (⨅ t, g (c t)) ≤ g (c t) := by
  have hcont : Continuous fun t => g (c t) := hg.comp_continuous c.continuous hc
  obtain ⟨t₀, -, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hbdd : BddBelow (range fun t => g (c t)) :=
    ⟨g (c t₀), by rintro _ ⟨t, rfl⟩; exact h (mem_univ t)⟩
  have hle : ∀ t, (⨅ t, g (c t)) ≤ g (c t) := fun t => ciInf_le hbdd t
  exact ⟨⟨t₀, le_antisymm (hle t₀) (le_ciInf fun t => h (mem_univ t))⟩, hle⟩

private theorem thresholdValues_nonempty (h : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) :
    (thresholdValues K E E' g).Nonempty := by
  obtain ⟨x, hx, y, hy, γ, hγ⟩ := h
  exact ⟨_, γ.toContinuousMap, by simpa using hx, by simpa using hy, hγ, rfl⟩

private theorem thresholdValues_bddAbove (hK : IsCompact K) (hg : ContinuousOn g K) :
    BddAbove (thresholdValues K E E' g) := by
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hg).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨c, -, -, hc, rfl⟩
  exact ((exists_iInf_along_path hg c hc).2 0).trans (hM ⟨_, hc 0, rfl⟩)

/-- `a < T(g;E,E')` if and only if a path in `K ∩ {g > a}` joins `E` to `E'` (§6.3). -/
private theorem lt_threshold_iff (hK : IsCompact K) (hg : ContinuousOn g K)
    (h : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) (a : ℝ) :
    a < threshold K E E' g ↔ ∃ x ∈ E, ∃ y ∈ E', JoinedIn (K ∩ {z | a < g z}) x y := by
  rw [threshold, lt_csSup_iff (thresholdValues_bddAbove hK hg) (thresholdValues_nonempty h)]
  constructor
  · rintro ⟨_, ⟨c, h0, h1, hc, rfl⟩, ha⟩
    refine ⟨c 0, h0, c 1, h1, ⟨c, rfl, rfl⟩, fun t => ⟨hc t, ?_⟩⟩
    exact ha.trans_le ((exists_iInf_along_path hg c hc).2 t)
  · rintro ⟨x, hx, y, hy, γ, hγ⟩
    have hc : ∀ t, γ.toContinuousMap t ∈ K := fun t => (hγ t).1
    refine ⟨_, ⟨γ.toContinuousMap, by simpa using hx, by simpa using hy, hc, rfl⟩, ?_⟩
    obtain ⟨t₀, ht₀⟩ := (exists_iInf_along_path hg γ.toContinuousMap hc).1
    rw [ht₀]
    exact (hγ t₀).2

private theorem threshold_add_const (hK : IsCompact K) (hg : ContinuousOn g K)
    (h : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) (a : ℝ) :
    threshold K E E' (fun x => g x + a) = threshold K E E' g + a := by
  have key : thresholdValues K E E' (fun x => g x + a)
      = (fun m => m + a) '' thresholdValues K E E' g := by
    have hinf : ∀ c : C(unitInterval, X), (∀ t, c t ∈ K) →
        (⨅ t, (g (c t) + a)) = (⨅ t, g (c t)) + a := by
      intro c hc
      obtain ⟨⟨t₀, ht₀⟩, hle⟩ := exists_iInf_along_path hg c hc
      have hbdd : BddBelow (range fun t => g (c t) + a) :=
        ⟨(⨅ t, g (c t)) + a, by rintro _ ⟨t, rfl⟩; linarith [hle t]⟩
      refine le_antisymm ?_ (le_ciInf fun t => by linarith [hle t])
      rw [ht₀]
      exact ciInf_le hbdd t₀
    ext m
    constructor
    · rintro ⟨c, h0, h1, hc, rfl⟩
      exact ⟨_, ⟨c, h0, h1, hc, rfl⟩, (hinf c hc).symm⟩
    · rintro ⟨_, ⟨c, h0, h1, hc, rfl⟩, rfl⟩
      exact ⟨c, h0, h1, hc, (hinf c hc).symm⟩
  have hne := thresholdValues_nonempty (g := g) h
  have hbdd := thresholdValues_bddAbove (E := E) (E' := E') hK hg
  rw [threshold, threshold, key]
  exact (Monotone.map_csSup_of_continuousAt (f := fun m : ℝ => m + a) (by fun_prop)
    (fun _ _ h => by simpa using h) hne hbdd).symm

private theorem threshold_le_add (hK : IsCompact K) (hg : ContinuousOn g K) {g' : X → ℝ}
    (hg' : ContinuousOn g' K) (h : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) {ε : ℝ}
    (hε : ∀ x ∈ K, |g x - g' x| ≤ ε) : threshold K E E' g ≤ threshold K E E' g' + ε := by
  refine csSup_le (thresholdValues_nonempty h) ?_
  rintro _ ⟨c, h0, h1, hc, rfl⟩
  obtain ⟨⟨t₀, ht₀⟩, -⟩ := exists_iInf_along_path hg' c hc
  have h2 : (⨅ t, g' (c t)) ≤ threshold K E E' g' :=
    le_csSup (thresholdValues_bddAbove hK hg') ⟨c, h0, h1, hc, rfl⟩
  have h3 := (exists_iInf_along_path hg c hc).2 t₀
  have h4 := (abs_le.1 (hε _ (hc t₀))).2
  linarith

/-- Thresholds, §6.3: the criterion with paths, the effect of a constant, and the Lipschitz
bound. -/
theorem Thresholds.proof : Thresholds.Stmt := by
  intro X _ K E E' g hK hg h
  refine ⟨lt_threshold_iff hK hg h, threshold_add_const hK hg h, fun g' ε hg' hε => ?_⟩
  have h1 := threshold_le_add hK hg hg' h hε
  have h2 := threshold_le_add hK hg' hg h (ε := ε) fun x hx => by
    rw [abs_sub_comm]; exact hε x hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Threshold

/-- Path events are open, jointly in the stream and the height: §6.1, proof of Proposition 6.2,
§7.1, §10.6. -/
theorem PathEventsOpen.proof : PathEventsOpen.Stmt := by
  intro K E E'
  rw [isOpen_iff_mem_nhds]
  rintro ⟨f, a⟩ ⟨x, hx, y, hy, γ, hγ⟩
  have hcont : Continuous fun t => f (γ t) := f.continuous.comp γ.continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  obtain ⟨m, ham, hm⟩ := exists_between (show a < f (γ t₀) from (hγ t₀).2)
  have hU : IsOpen {g : C(Plane, ℝ) | MapsTo g (range γ) (Ioi m)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range γ.continuous) isOpen_Ioi
  have hf : f ∈ {g : C(Plane, ℝ) | MapsTo g (range γ) (Ioi m)} := by
    rintro _ ⟨t, rfl⟩
    exact hm.trans_le (ht₀ (mem_univ t))
  refine Filter.mem_of_superset (prod_mem_nhds (hU.mem_nhds hf) (Iio_mem_nhds ham)) ?_
  rintro ⟨g, b⟩ ⟨hg, hb⟩
  exact ⟨x, hx, y, hy, γ, fun t => ⟨(hγ t).1, lt_trans hb (hg ⟨t, rfl⟩)⟩⟩

/-- One of the two projections of a connected set of diameter at least `d` contains an interval of
length `d / 2` (proof of Proposition 6.2, proof of Proposition 9.2). -/
theorem ProjectionInterval.proof : ProjectionInterval.Stmt := by
  intro G d hG hd hdiam
  have hbdd : Bornology.IsBounded G := by
    by_contra h
    rw [Metric.diam_eq_zero_of_unbounded h] at hdiam
    linarith
  have hne : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with rfl | h
    · rw [Metric.diam_empty] at hdiam; linarith
    · exact h
  have hbound : ∀ k : Fin 2, BddBelow ((fun x : Plane => x k) '' G) ∧
      BddAbove ((fun x : Plane => x k) '' G) := by
    intro k
    obtain ⟨M, -, hM⟩ := hbdd.exists_pos_norm_le
    have h : ∀ r ∈ (fun x : Plane => x k) '' G, |r| ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      have := PiLp.norm_apply_le x k
      rw [Real.norm_eq_abs] at this
      exact this.trans (hM x hx)
    exact ⟨⟨-M, fun r hr => (abs_le.1 (h r hr)).1⟩, ⟨M, fun r hr => (abs_le.1 (h r hr)).2⟩⟩
  have hwide : ∃ k : Fin 2, d / 2 < sSup ((fun x : Plane => x k) '' G)
      - sInf ((fun x : Plane => x k) '' G) := by
    by_contra h
    push Not at h
    have hdist : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 3 / 4 * d := by
      intro x hx y hy
      have hc : ∀ k : Fin 2, |(x - y) k| ≤ d / 2 := by
        intro k
        have h1 := le_csSup (hbound k).2 ⟨x, hx, rfl⟩
        have h2 := le_csSup (hbound k).2 ⟨y, hy, rfl⟩
        have h3 := csInf_le (hbound k).1 ⟨x, hx, rfl⟩
        have h4 := csInf_le (hbound k).1 ⟨y, hy, rfl⟩
        have h5 := h k
        have e : (x - y) k = x k - y k := by simp
        rw [e]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by linarith)]
      have s0 : ‖(x - y) 0‖ ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
      have s1 : ‖(x - y) 1‖ ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
      nlinarith
    have := Metric.diam_le_of_forall_dist_le (by linarith) hdist
    linarith
  obtain ⟨k, hk⟩ := hwide
  set P := (fun x : Plane => x k) '' G with hP
  have hPne : P.Nonempty := hne.image _
  have hPc : IsPreconnected P :=
    hG.image _ ((by fun_prop : Continuous fun x : Plane => x k).continuousOn)
  have hIoo : Ioo (sInf P) (sSup P) ⊆ P :=
    IsConnected.Ioo_csInf_csSup_subset ⟨hPne, hPc⟩ (hbound k).1 (hbound k).2
  refine ⟨k, sInf P + (sSup P - sInf P - d / 2) / 2, fun r hr => hIoo ⟨?_, ?_⟩⟩
  · linarith [hr.1]
  · linarith [hr.2]

end PlanarASD
