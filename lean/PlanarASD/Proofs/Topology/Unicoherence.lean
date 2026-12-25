/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher

The theorem `isPreconnected_inter_of_union_eq_univ` is ported from drift-lean,
`IsotropicDrift/Foundations/MomentTopology/Unicoherence.lean`, commit 6b06284f5acd (Apache 2.0),
and generalized from a real normed space to a simply connected, locally path connected, normal
space.
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Basic
public import PlanarASD.Defs.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Contractible

/-!
# Unicoherence, and two facts on local path connectedness

The tool for the planar topology.

* **Unicoherence** (Eilenberg): in a simply connected, locally path connected, normal space, two
  closed preconnected sets that cover the space have a preconnected intersection. It is the source
  of the separation theorems in `PlanarASD.Proofs.Topology.Separation`, which are used in the proofs
  of Proposition 7.1 and Corollary 1.1 ("a closed square is unicoherent"), in the proof of
  Lemma 8.3, in §10.2 and in the proof of Lemma 10.2.
* A nonempty convex set is simply connected. With `Convex.locallyPathConnectedSpace` of Mathlib this
  gives unicoherence of a closed rectangle or square `B`, as used in Section 10.
* A closed annulus is locally path connected (§6.2, proof of Lemma 6.5, proof of Lemma 7.2, proof of
  Lemma 8.5).
-/

public section

open Set Topology

namespace PlanarASD

section Unicoherence

variable {X : Type*} [TopologicalSpace X]

private theorem const_of_int_valued {S : Set X} (hS : IsPreconnected S) {g : X → ℝ}
    (hg : ContinuousOn g S) (hZ : ∀ x ∈ S, ∃ n : ℤ, g x = n) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    g x = g y := by
  have hm : MapsTo g S (range ((↑) : ℤ → ℝ)) := fun z hz => by
    obtain ⟨n, hn⟩ := hZ z hz
    exact ⟨n, hn.symm⟩
  exact hS.constant_of_mapsTo
    (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range) hg hm hx hy

private theorem int_of_addCircle_coe_eq_zero {t : ℝ} (h : ((t : ℝ) : AddCircle (1 : ℝ)) = 0) :
    ∃ n : ℤ, t = n := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa using hn.symm⟩

private theorem addCircle_half_eq_neg_half :
    (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-((1 : ℝ) / 2) : ℝ) : AddCircle (1 : ℝ)) := by
  have : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) =
      ((-((1 : ℝ) / 2) + 1 : ℝ) : AddCircle (1 : ℝ)) := by
    congr 1; ring
  rw [this, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- **Unicoherence** (Eilenberg): two closed preconnected sets whose union is the whole space have a
preconnected intersection. Used for the separation theorems.
Adapted from drift-lean, `MomentTopology/Unicoherence.lean` (Apache 2.0). -/
theorem isPreconnected_inter_of_union_eq_univ [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [NormalSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hAB : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨p, hpS, hpt⟩ ⟨q, hqS, hqt⟩
  by_contra hne
  have hP : IsClosed (A ∩ B ∩ t) := (hA.inter hB).inter ht
  have hQ : IsClosed (A ∩ B ∩ t') := (hA.inter hB).inter ht'
  have hd : Disjoint (A ∩ B ∩ t) (A ∩ B ∩ t') := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hne ⟨x, hx.1, hx.2, hx'.2⟩
  obtain ⟨a, ha0, ha1, -⟩ := exists_continuous_zero_one_of_isClosed hP hQ hd
  classical
  let G₁ : X → AddCircle (1 : ℝ) := fun x => ((a x / 2 : ℝ) : AddCircle (1 : ℝ))
  let G₂ : X → AddCircle (1 : ℝ) := fun x => ((-(a x / 2) : ℝ) : AddCircle (1 : ℝ))
  have hG₁ : Continuous G₁ := (AddCircle.continuous_mk' 1).comp (a.continuous.div_const 2)
  have hG₂ : Continuous G₂ := (AddCircle.continuous_mk' 1).comp (a.continuous.div_const 2).neg
  have hagree : ∀ x ∈ A ∩ B, G₁ x = G₂ x := by
    intro x hx
    rcases hsub hx with h | h
    · have : a x = 0 := ha0 ⟨hx, h⟩
      simp [G₁, G₂, this]
    · have : a x = 1 := ha1 ⟨hx, h⟩
      simp only [G₁, G₂, this]
      exact addCircle_half_eq_neg_half
  let F : X → AddCircle (1 : ℝ) := fun x => if x ∈ A then G₁ x else G₂ x
  have hFA : ContinuousOn F A := hG₁.continuousOn.congr (fun x hx => by simp [F, hx])
  have hFB : ContinuousOn F B := hG₂.continuousOn.congr (fun x hx => by
    by_cases hxA : x ∈ A
    · simp [F, hxA, hagree x ⟨hxA, hx⟩]
    · simp [F, hxA])
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← hAB]
    exact hFA.union_of_isClosed hFB hA hB
  obtain ⟨e0, he0⟩ := QuotientAddGroup.mk_surjective (F p)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (⟨F, hF⟩ : C(X, AddCircle (1 : ℝ))) p e0 he0)
  have hΦx : ∀ x, ((Φ x : ℝ) : AddCircle (1 : ℝ)) = F x := fun x => congrFun hΦ x
  have hgA : ∀ x ∈ A, ∃ n : ℤ, Φ x - a x / 2 = n := by
    intro x hx
    apply int_of_addCircle_coe_eq_zero
    rw [AddCircle.coe_sub, hΦx, sub_eq_zero]
    simp [F, hx, G₁]
  have hgB : ∀ x ∈ B, ∃ n : ℤ, Φ x + a x / 2 = n := by
    intro x hx
    apply int_of_addCircle_coe_eq_zero
    rw [AddCircle.coe_add, hΦx]
    by_cases hxA : x ∈ A
    · simp only [F, hxA, ite_true]
      rw [hagree x ⟨hxA, hx⟩]
      simp [G₂]
    · simp [F, hxA, G₂]
  have h1 := const_of_int_valued hAc (g := fun x => Φ x - a x / 2)
    ((Φ.continuous.sub (a.continuous.div_const 2)).continuousOn) hgA hpS.1 hqS.1
  have h2 := const_of_int_valued hBc (g := fun x => Φ x + a x / 2)
    ((Φ.continuous.add (a.continuous.div_const 2)).continuousOn) hgB hpS.2 hqS.2
  have hp0 : a p = 0 := ha0 ⟨hpS, hpt⟩
  have hq1 : a q = 1 := ha1 ⟨hqS, hqt⟩
  simp only [hp0, hq1] at h1 h2
  linarith

end Unicoherence

/-- A nonempty convex set in a real normed space is simply connected. With
`Convex.locallyPathConnectedSpace` this gives the hypotheses of unicoherence for a rectangle (proof
of Lemma 10.2). -/
theorem simplyConnectedSpace_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty) : SimplyConnectedSpace S :=
  have := hS.contractibleSpace hne
  inferInstance

section Annulus

/-- A retract of a locally path connected space is locally path connected. Used for annuli. -/
theorem locallyPathConnectedSpace_of_retraction {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace X] {r : X → Y} {i : Y → X} (hr : Continuous r)
    (hi : Continuous i) (h : Function.LeftInverse r i) : LocallyPathConnectedSpace Y :=
  (IsQuotientMap.of_inverse hi hr h).locallyPathConnectedSpace

/-- **Closed annuli are locally path connected**: components of relatively open subsets are path
connected (§6.2, proof of Lemma 6.5, proof of Lemma 7.2, proof of Lemma 8.5, proof of Lemma
10.2). -/
theorem locallyPathConnectedSpace_annulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    LocallyPathConnectedSpace {z : Plane | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  have hO : IsOpen {z : Plane | z ≠ 0} := isOpen_ne
  have := hO.locallyPathConnectedSpace
  have h0 : ∀ z : {z : Plane | z ≠ 0}, ‖(z : Plane)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
  have hn : ∀ z : {z : Plane | z ≠ 0},
      ‖(max r (min R ‖(z : Plane)‖) * ‖(z : Plane)‖⁻¹) • (z : Plane)‖
        = max r (min R ‖(z : Plane)‖) := by
    intro z
    have h1 : 0 < max r (min R ‖(z : Plane)‖) := lt_max_of_lt_left hr
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1, abs_inv, abs_norm, mul_assoc,
      inv_mul_cancel₀ (h0 z), mul_one]
  refine locallyPathConnectedSpace_of_retraction (X := {z : Plane | z ≠ 0})
    (r := fun z => ⟨(max r (min R ‖(z : Plane)‖) * ‖(z : Plane)‖⁻¹) • (z : Plane), by
      rw [mem_ofPred_eq, hn]; exact ⟨le_max_left _ _, max_le hrR (min_le_left _ _)⟩⟩)
    (i := fun z => ⟨z, fun h => by have := z.2.1; rw [h, norm_zero] at this; linarith⟩) ?_ ?_ ?_
  · have hc : Continuous fun z : {z : Plane | z ≠ 0} => ‖(z : Plane)‖ := continuous_subtype_val.norm
    exact (((continuous_const.max (continuous_const.min hc)).mul (hc.inv₀ h0)).smul
      continuous_subtype_val).subtype_mk _
  · exact Continuous.subtype_mk continuous_subtype_val _
  · intro z
    apply Subtype.ext
    have h1 : ‖(z : Plane)‖ ≠ 0 := by have := z.2.1; linarith
    change (max r (min R ‖(z : Plane)‖) * ‖(z : Plane)‖⁻¹) • (z : Plane) = z
    rw [min_eq_right z.2.2, max_eq_right z.2.1, mul_inv_cancel₀ h1, one_smul]

end Annulus

end PlanarASD
