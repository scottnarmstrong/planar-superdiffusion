module

public import PlanarASD.Defs.Sites
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Topology.Thresholds

/-! # The events of §10.4 are measurable

§10.6, for the property `ShowsSites` that defines the event `𝒪_i`, and for the properties of the
new function in Lemma 10.7. All of them are combinations of path events, which are open in the
stream. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.NewLaw

theorem isOpen_joined_above (K E E' : Set Plane) (h : ℝ) :
    IsOpen {f : C(Plane, ℝ) | ∃ x ∈ E, ∃ y ∈ E', JoinedIn (K ∩ {z | h < f z}) x y} :=
  (PathEventsOpen.proof K E E').preimage
    (Continuous.prodMk continuous_id continuous_const : Continuous fun f : C(Plane, ℝ) => (f, h))

theorem isOpen_joined_below (K E E' : Set Plane) (h : ℝ) :
    IsOpen {f : C(Plane, ℝ) | ∃ x ∈ E, ∃ y ∈ E', JoinedIn (K ∩ {z | f z < h}) x y} := by
  refine (congrArg IsOpen ?_).mpr ((isOpen_joined_above K E E' (-h)).preimage continuous_neg)
  ext f
  have e : {z | f z < h} = {z | -h < (-f) z} := by
    ext z
    simp
  simp only [mem_ofPred_eq, mem_preimage, e]

theorem isOpen_isAccessible (B Q : Set Plane) (p q : Plane) (w b : ℝ) :
    IsOpen {f : C(Plane, ℝ) | IsAccessible f B p q w b Q} := by
  have h := (isOpen_joined_above B Q {p} (b + w)).inter (isOpen_joined_below B Q {q} (b - w))
  refine (congrArg IsOpen ?_).mpr h
  ext f
  simp only [IsAccessible, mem_ofPred_eq, mem_inter_iff, mem_singleton_iff, exists_eq_left]

/-- "At least `c` of the open conditions hold" is an open condition. -/
theorem isOpen_count {X ι : Type*} [TopologicalSpace X] {U : ι → Set X} (hU : ∀ k, IsOpen (U k))
    (c : ℝ) : IsOpen {x | ENNReal.ofReal c ≤ ({k | x ∈ U k}.encard : ℝ≥0∞)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : (⌈c⌉₊ : ℕ∞) ≤ {k | x ∈ U k}.encard := by
    rcases eq_or_ne {k | x ∈ U k}.encard ⊤ with h | h
    · rw [h]
      exact le_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    have hx' : ENNReal.ofReal c ≤ ({k | x ∈ U k}.encard : ℝ≥0∞) := hx
    rw [← hn] at hx' ⊢
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)] at hx'
    exact_mod_cast Nat.ceil_le.2 hx'
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq h1
  have hfin : t.Finite := finite_of_encard_eq_coe htc
  refine Filter.mem_of_superset ((Filter.biInter_mem hfin).2 fun k hk =>
    (hU k).mem_nhds (ht hk)) fun y hy => ?_
  have h2 : t.encard ≤ {k | y ∈ U k}.encard :=
    encard_le_encard fun k hk => mem_iInter₂.1 hy k hk
  rw [htc] at h2
  refine le_trans ?_ (ENat.toENNReal_mono h2)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil c)

private theorem isOpen_const_and {X : Type*} [TopologicalSpace X] (p : Prop) {U : Set X}
    (hU : IsOpen U) : IsOpen {x | p ∧ x ∈ U} := by
  by_cases hp : p <;> simp [hp, hU]

theorem measurableSet_showsSites (D : RareData) (w a L m b : ℝ) {k : ℕ} (i : Fin k → Site) :
    MeasurableSet {f : C(Plane, ℝ) | ShowsSites D w a L m b i f} := by
  have hacc : ∀ κ : Fin 2 → ℤ,
      IsOpen {f : C(Plane, ℝ) | IsAccessible f D.B D.p D.q w b (meshSquare a κ)} := fun κ =>
    isOpen_isAccessible _ _ _ _ _ _
  refine MeasurableSet.inter ?_ ?_
  · have h : IsOpen {f : C(Plane, ℝ) | ∀ j, ENNReal.ofReal m ≤
        ((accessibleIn D f w a b (bigSite L 2 (i j).1)).encard : ℝ≥0∞)} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_count (fun κ => isOpen_const_and (meshSquare a κ ⊆ bigSite L 2 (i j).1) (hacc κ)) m
    exact h.measurableSet
  · have h := isOpen_count (fun κ => (isOpen_const_and (meshSquare a κ ⊆ D.Vp) (hacc κ)).inter
      (isOpen_const (p := ∀ j, Disjoint (meshSquare a κ) (bigSite L 20 (i j).1)))) (m / 2)
    refine (congrArg MeasurableSet ?_).mpr h.measurableSet.compl
    ext f
    exact (not_le (α := ℝ≥0∞)).symm

theorem isOpen_patternSet (c₁ γ α r : ℝ) : IsOpen (patternSet c₁ γ α r) :=
  isOpen_count (fun κ => isOpen_const_and (meshSquare r κ ∩ closedSquare 0 1).Nonempty
    (isOpen_isAccessible (closedSquare 0 2) (meshSquare r κ) e₁ (-e₁) (c₁ * r ^ γ) 0)) _

theorem continuous_zoom (γ : ℝ) (y : Plane) (R : ℝ) : Continuous (zoom γ y R) := by
  have h : Continuous fun f : C(Plane, ℝ) =>
      R ^ (-γ) • f.comp ⟨fun x : Plane => y + R • x, by fun_prop⟩ :=
    (continuous_const_smul (R ^ (-γ))).comp (ContinuousMap.continuous_precomp _)
  exact h

theorem measurableSet_hasInsertion (κ₂ M₃ c₁ γ α r : ℝ) (q q' : Plane) :
    MeasurableSet {g : C(Plane, ℝ) | HasInsertion κ₂ M₃ c₁ γ α r q q' g} := by
  have h1 : IsClosed {g : C(Plane, ℝ) | ∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ M₃} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x).abs continuous_const
  have h2 := isOpen_joined_above (Metric.closedBall 0 2) {(1 / 27 : ℝ) • e₁} {q} κ₂
  have h3 := isOpen_joined_below (Metric.closedBall 0 2) {-((1 / 27 : ℝ) • e₁)} {q'} (-κ₂)
  have h4 := (isOpen_patternSet c₁ γ α r).preimage (continuous_zoom γ 0 (1 / 27))
  refine (congrArg MeasurableSet ?_).mpr (h1.measurableSet.inter (h2.measurableSet.inter
    (h3.measurableSet.inter h4.measurableSet)))
  ext g
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, mem_preimage]
  exact ⟨fun h => ⟨h.bound, h.join_above, h.join_below, h.pattern⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end PlanarASD.NewLaw
