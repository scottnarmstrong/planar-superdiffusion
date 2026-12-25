module

public import PlanarASD.Statements.Background.Topology.Separation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# First and last visits of a path

Proofs of `EntranceCut.Stmt` (proof of Lemma 10.3) and `CrossingPart.Stmt` (§6.1).
-/

public section

open Set

namespace PlanarASD

/-- The part of a path between the times `a` and `b` joins the points at these times. -/
private theorem joinedIn_of_subpath {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) {F : Set X} (h : ∀ t ∈ Icc a b, g t ∈ F) : JoinedIn F (g a) (g b) := by
  refine JoinedIn.ofLine (f := fun s => g (a + s * (b - a))) ?_ (by simp) (by simp) ?_
  · exact (hg.comp (by fun_prop)).continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    refine h _ ⟨?_, ?_⟩
    · have := mul_nonneg hs.1 (sub_nonneg.2 hab); linarith
    · have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 hab); linarith

/-- The first time in `[a, b]` at which a continuous path is in a closed set. -/
private theorem exists_first_time {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : Continuous g)
    {a b : ℝ} {C : Set X} (hC : IsClosed C) (h : ∃ t ∈ Icc a b, g t ∈ C) :
    ∃ s ∈ Icc a b, g s ∈ C ∧ ∀ t ∈ Ico a s, g t ∉ C := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' C) := isCompact_Icc.inter_right (hC.preimage hg)
  obtain ⟨s, hs⟩ := hK.exists_isLeast (let ⟨t, ht, htC⟩ := h; ⟨t, ht, htC⟩)
  refine ⟨s, hs.1.1, hs.1.2, fun t ht htC => ?_⟩
  exact not_lt.2 (hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, htC⟩) ht.2

/-- The last time in `[a, b]` at which a continuous path is in a closed set. -/
private theorem exists_last_time {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : Continuous g)
    {a b : ℝ} {C : Set X} (hC : IsClosed C) (h : ∃ t ∈ Icc a b, g t ∈ C) :
    ∃ s ∈ Icc a b, g s ∈ C ∧ ∀ t ∈ Ioc s b, g t ∉ C := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' C) := isCompact_Icc.inter_right (hC.preimage hg)
  obtain ⟨s, hs⟩ := hK.exists_isGreatest (let ⟨t, ht, htC⟩ := h; ⟨t, ht, htC⟩)
  refine ⟨s, hs.1.1, hs.1.2, fun t ht htC => ?_⟩
  exact not_lt.2 (hs.2 ⟨⟨hs.1.1.1.trans ht.1.le, ht.2⟩, htC⟩) ht.1

/-- A path from the disk of radius `r` to the outside of the disk of radius `R` has a part that
crosses the annulus between the two circles (§6.1). -/
theorem CrossingPart.proof : CrossingPart.Stmt := by
  intro F z p q r R hrR hp hq hpq
  obtain ⟨γ, hγ⟩ := hpq
  set g : ℝ → Plane := ⇑γ.extend with hgdef
  have hg : Continuous g := γ.continuous_extend
  have hF : ∀ t, g t ∈ F := fun t => hγ _
  have hg0 : g 0 = p := γ.extend_zero
  have hg1 : g 1 = q := γ.extend_one
  have hd : Continuous fun t => dist (g t) z := hg.dist continuous_const
  obtain ⟨s, hs, hsR, hfirst⟩ := exists_first_time hg (a := 0) (b := 1)
    (C := {w | R ≤ dist w z}) (isClosed_le continuous_const (continuous_id.dist continuous_const))
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [mem_ofPred_eq, hg1]; exact hq⟩
  have hbefore : ∀ t ∈ Ico 0 s, dist (g t) z < R := fun t ht => not_le.1 (hfirst t ht)
  obtain ⟨u, hu, hur, hlast⟩ := exists_last_time hg (a := 0) (b := s)
    (C := {w | dist w z ≤ r}) (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    ⟨0, left_mem_Icc.2 hs.1, by rw [mem_ofPred_eq, hg0]; exact hp⟩
  have hafter : ∀ t ∈ Ioc u s, r < dist (g t) z := fun t ht => not_le.1 (hlast t ht)
  have hsR' : dist (g s) z = R := by
    refine le_antisymm ?_ hsR
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hg0]; exact hp.trans hrR
    · have : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
      exact le_on_closure (fun t ht => (hbefore t ht).le) hd.continuousOn continuousOn_const this
  have hur' : dist (g u) z = r := by
    refine le_antisymm hur ?_
    rcases hu.2.eq_or_lt with h | h
    · rw [h, hsR']; exact hrR
    · have : u ∈ closure (Ioc u s) := by
        rw [closure_Ioc h.ne]; exact left_mem_Icc.2 h.le
      exact le_on_closure (fun t ht => (hafter t ht).le) continuousOn_const hd.continuousOn this
  refine ⟨g u, g s, hur', hsR', ?_, ?_, ?_⟩
  · rw [← hg0]; exact joinedIn_of_subpath hg hu.1 fun t _ => hF t
  · refine joinedIn_of_subpath hg hu.2 fun t ht => ⟨hF t, ?_, ?_⟩
    · rcases ht.1.eq_or_lt with h | h
      · rw [← h, hur']
      · exact (hafter t ⟨h, ht.2⟩).le
    · rcases ht.2.eq_or_lt with h | h
      · rw [h, hsR']
      · exact (hbefore t ⟨hu.1.trans ht.1, h⟩).le
  · rw [← hg1]; exact joinedIn_of_subpath hg hs.2 fun t _ => hF t

/-- A path into a disk is cut into three parts: up to the outer circle, through the annulus, and
inside the disk (proof of Lemma 10.3). -/
theorem EntranceCut.proof : EntranceCut.Stmt := by
  intro F D z p q r R _ hrR hD hDr hp hq hpq
  obtain ⟨γ, hγ⟩ := hpq
  set g : ℝ → Plane := ⇑γ.extend with hgdef
  have hg : Continuous g := γ.continuous_extend
  have hF : ∀ t, g t ∈ F := fun t => hγ _
  have hg0 : g 0 = p := γ.extend_zero
  have hg1 : g 1 = q := γ.extend_one
  have hd : Continuous fun t => dist (g t) z := hg.dist continuous_const
  have hDd : ∀ w ∈ D, dist w z ≤ r := fun w hw => Metric.mem_closedBall.1 (hDr hw)
  obtain ⟨t₁, ht₁, htD, hfirst⟩ := exists_first_time hg (a := 0) (b := 1) (C := D) hD
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [hg1]; exact hq⟩
  obtain ⟨s, hs, hsR, hlast⟩ := exists_last_time hg (a := 0) (b := t₁)
    (C := {w | R ≤ dist w z}) (isClosed_le continuous_const (continuous_id.dist continuous_const))
    ⟨0, left_mem_Icc.2 ht₁.1, by rw [mem_ofPred_eq, hg0]; exact hp.le⟩
  have hafter : ∀ t ∈ Ioc s t₁, dist (g t) z < R := fun t ht => not_le.1 (hlast t ht)
  have hst : s < t₁ := by
    refine hs.2.lt_of_ne fun h => ?_
    have h1 : R ≤ dist (g t₁) z := h ▸ hsR
    linarith [hDd _ htD]
  have hsR' : dist (g s) z = R := by
    refine le_antisymm ?_ hsR
    have : s ∈ closure (Ioc s t₁) := by
      rw [closure_Ioc hst.ne]; exact left_mem_Icc.2 hst.le
    exact le_on_closure (fun t ht => (hafter t ht).le) hd.continuousOn continuousOn_const this
  obtain ⟨u, hu, hur, hfirstr⟩ := exists_first_time hg (a := s) (b := t₁)
    (C := {w | dist w z ≤ r}) (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    ⟨t₁, right_mem_Icc.2 hst.le, hDd _ htD⟩
  have hbefore : ∀ t ∈ Ico s u, r < dist (g t) z := fun t ht => not_le.1 (hfirstr t ht)
  have hsu : s < u := by
    refine hu.1.lt_of_ne fun h => ?_
    have h1 : dist (g s) z ≤ r := h ▸ hur
    linarith
  have hur' : dist (g u) z = r := by
    refine le_antisymm hur ?_
    have : u ∈ closure (Ico s u) := by
      rw [closure_Ico hsu.ne]; exact right_mem_Icc.2 hsu.le
    exact le_on_closure (fun t ht => (hbefore t ht).le) continuousOn_const hd.continuousOn this
  have hle : ∀ t ∈ Icc s t₁, dist (g t) z ≤ R := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hsR']
    · exact (hafter t ⟨h, ht.2⟩).le
  refine ⟨g s, g u, g t₁, hsR', hur', htD, ?_, ?_, ?_⟩
  · rw [← hg0]
    exact joinedIn_of_subpath hg hs.1 fun t ht =>
      ⟨hF t, hfirst t ⟨ht.1, ht.2.trans_lt hst⟩⟩
  · refine joinedIn_of_subpath hg hu.1 fun t ht => ⟨hF t, ?_, hle t ⟨ht.1, ht.2.trans hu.2⟩⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hur']
    · exact (hbefore t ⟨ht.1, h⟩).le
  · exact joinedIn_of_subpath hg hu.2 fun t ht =>
      ⟨hF t, Metric.mem_closedBall.2 (hle t ⟨hu.1.trans ht.1, ht.2⟩)⟩

end PlanarASD
