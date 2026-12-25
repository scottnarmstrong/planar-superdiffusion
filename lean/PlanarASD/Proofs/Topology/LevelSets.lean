module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PlanarASD.Proofs.Topology.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Level sets of the solution (Section 9) without Sard, coarea or manifolds

* `level_component_meets_frontier`: if `u` satisfies the weak maximum principle, the component
  through `x` of its level set in a convex compact `D` reaches the frontier of `D` (proof of
  Proposition 9.2). It replaces Sard's theorem and the classification of one-dimensional manifolds.
* `volume_levels_mul_le`: an area bound for the levels of a map `Φ = (u, v)` on whose level sets `v`
  has oscillation `≥ δ` (proof of Proposition 9.2). It replaces the coarea formula.
-/

public section

open Set Topology MeasureTheory

namespace PlanarASD

section Levels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Level sets reach the boundary** (proof of Proposition 9.2): if `u` satisfies the weak maximum
principle on the open sets with closure in the interior of `D`, then the component through `x` of
the level set in `D` meets the frontier of `D`. -/
theorem level_component_meets_frontier {D : Set E} (hD : Convex ℝ D) (hDc : IsCompact D)
    (hfr : IsConnected (frontier D)) {u : E → ℝ} (hu : ContinuousOn u D)
    (hmp : ∀ W : Set E, IsOpen W → closure W ⊆ interior D → ∀ z ∈ W,
      (∃ w ∈ frontier W, u w ≤ u z) ∧ ∃ w ∈ frontier W, u z ≤ u w)
    {x : E} (hx : x ∈ interior D) :
    (connectedComponentIn (D ∩ {z | u z = u x}) x ∩ frontier D).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hxD : x ∈ D := interior_subset hx
  have hfD : frontier D ⊆ D := hDc.isClosed.frontier_subset
  set M := D ∩ {z | u z = u x} with hMdef
  have hM : IsCompact M := hDc.of_isClosed_subset
    (hu.preimage_isClosed_of_isClosed hDc.isClosed (isClosed_singleton (x := u x)))
    inter_subset_left
  have hxM : x ∈ M := ⟨hxD, rfl⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hPQM, hAP, hBQ⟩ := exists_compact_split hM
    (isClosed_singleton (x := x)) (isClosed_frontier (s := D)) (by rintro a ⟨-, rfl⟩; exact hne)
  have hPM : P ⊆ M := hPQM ▸ subset_union_left
  have hdis : Disjoint P (Q ∪ frontier D) := disjoint_union_right.2 ⟨hPQ,
    disjoint_left.2 fun z hz hz' => disjoint_left.1 hPQ hz (hBQ ⟨hPM hz, hz'⟩)⟩
  obtain ⟨V, V', hV, hV', hPV, hQV, hVV⟩ := normal_separation hP.isClosed
    (hQ.isClosed.union isClosed_frontier) hdis
  have hfV : Disjoint (frontier V) V' := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz.1 V' hV' hz'
    exact disjoint_left.1 hVV hw' hw
  have hfM : Disjoint (frontier V) M := by
    refine disjoint_left.2 fun z hz hzM => ?_
    rw [← hPQM] at hzM
    rcases hzM with h | h
    · rw [hV.frontier_eq] at hz; exact hz.2 (hPV h)
    · exact disjoint_left.1 hfV hz (hQV (Or.inl h))
  obtain ⟨y, hy⟩ := hfr.nonempty
  have hyV' : y ∈ V' := hQV (Or.inr hy)
  have hxV : x ∈ V := hPV (hAP ⟨hxM, rfl⟩)
  obtain ⟨K, hKV, hKcl, hKc, hK⟩ := exists_connected_separates_of_convex hD hDc.isClosed
    (isClosed_frontier (s := V)) hxD (hfD hy) (fun h => disjoint_left.1 hfM h hxM)
    (fun h => disjoint_left.1 hfV h hyV') (fun S _ hS hxS hyS =>
      inter_frontier_nonempty hS ⟨x, hxS, hxV⟩ ⟨y, hyS, fun h => disjoint_left.1 hVV h hyV'⟩)
  have hKfr : Disjoint K (frontier D) := disjoint_left.2 fun z hz hz' =>
    disjoint_left.1 hfV (hKV hz).1 (hQV (Or.inr hz'))
  have hxK : x ∉ K := fun h => disjoint_left.1 hfM (hKV h).1 hxM
  have hOo : IsOpen (Kᶜ ∩ interior D) := hKcl.isOpen_compl.inter isOpen_interior
  set W := connectedComponentIn (Kᶜ ∩ interior D) x with hW
  have hxW : x ∈ W := mem_connectedComponentIn ⟨hxK, hx⟩
  have hWo : IsOpen W := hOo.connectedComponentIn
  have hWsub : W ⊆ Kᶜ ∩ interior D := connectedComponentIn_subset _ _
  have hWD : closure W ⊆ D :=
    closure_minimal (fun z hz => interior_subset (hWsub hz).2) hDc.isClosed
  have hWint : closure W ⊆ interior D := by
    intro z hz
    by_contra hzi
    have hzf : z ∈ frontier D := ⟨subset_closure (hWD hz), hzi⟩
    have hzK : z ∉ K := fun h => disjoint_left.1 hKfr h hzf
    obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hKcl.isOpen_compl z hzK
    obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hz _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hS : IsPreconnected (W ∪ (D ∩ Metric.ball z r) ∪ frontier D) :=
      IsPreconnected.union z (Or.inr ⟨hWD hz, Metric.mem_ball_self hr⟩) hzf
        (IsPreconnected.union w hwW ⟨hWD (subset_closure hwW), hwB⟩
          isPreconnected_connectedComponentIn (hD.inter (convex_ball _ _)).isPreconnected)
        hfr.isPreconnected
    obtain ⟨k, hk, hkK⟩ := hK _ (union_subset (union_subset (subset_closure.trans hWD)
      inter_subset_left) hfD) hS (Or.inl (Or.inl hxW)) (Or.inr hy)
    rcases hk with (hk | hk) | hk
    · exact (hWsub hk).1 hkK
    · exact hrK hk.2 hkK
    · exact disjoint_left.1 hKfr hkK hk
  have hWfr : frontier W ⊆ K := by
    intro z hz
    have h1 := frontier_connectedComponentIn_subset_compl hOo x hz
    by_contra hzK
    exact h1 ⟨hzK, hWint hz.1⟩
  obtain ⟨⟨w, hw, hw1⟩, ⟨w', hw', hw1'⟩⟩ := hmp W hWo hWint x hxW
  obtain ⟨k, hk, hk1⟩ := hKc.isPreconnected.intermediate_value (hWfr hw) (hWfr hw')
    (hu.mono fun z hz => (hKV hz).2) ⟨hw1, hw1'⟩
  exact disjoint_left.1 hfM (hKV hk).1 ⟨(hKV hk).2, hk1⟩

end Levels

/-- **Area bound for levels**, in place of the coarea formula (proof of Proposition 9.2): the set of
levels `t` of the first component on which a connected part of the level set in `Q` carries an
oscillation `≥ δ` of the second component has measure at most `δ⁻¹ ∫_Q |det DΦ|`. -/
theorem volume_levels_mul_le {Q : Set Plane} (hQ : IsCompact Q) {Φ : Plane → Plane}
    {Φ' : Plane → Plane →L[ℝ] Plane}
    (hΦ : ∀ z ∈ Q, HasFDerivWithinAt Φ (Φ' z) Q z) (δ : ℝ) :
    ENNReal.ofReal δ * volume {t : ℝ | ∃ S ⊆ Q, IsPreconnected S ∧ (∀ z ∈ S, Φ z 0 = t) ∧
      ∃ x ∈ S, ∃ y ∈ S, δ ≤ Φ y 1 - Φ x 1} ≤
      ∫⁻ z in Q, ENNReal.ofReal |(Φ' z).det| := by
  have hc : ContinuousOn Φ Q := fun z hz => (hΦ z hz).continuousWithinAt
  have hA : IsCompact (Φ '' Q) := hQ.image_of_continuousOn hc
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hex : ∀ z, e z = (z 0, z 1) := fun z => rfl
  have hAm : MeasurableSet (e '' (Φ '' Q)) := e.measurableSet_image.2 hA.measurableSet
  have hvol : volume (e '' (Φ '' Q)) = volume (Φ '' Q) := by
    rw [← he.measure_preimage_equiv, e.preimage_image]
  have hfub : volume (e '' (Φ '' Q)) =
      ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' (e '' (Φ '' Q))) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hAm]
  refine le_trans ?_ (addHaar_image_le_lintegral_abs_det_fderiv volume hQ.measurableSet hΦ)
  rw [← hvol, hfub]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hAm)
    (ENNReal.ofReal δ))
  gcongr with t
  rintro ⟨S, hSQ, hS, hSt, x, hx, y, hy, hxy⟩
  have hsub : Icc (Φ x 1) (Φ y 1) ⊆ Prod.mk t ⁻¹' (e '' (Φ '' Q)) := by
    intro r hr
    obtain ⟨z, hz, hzr⟩ := hS.intermediate_value hx hy
      (f := fun z => Φ z 1) ((by fun_prop : Continuous fun w : Plane => w 1).comp_continuousOn
        (hc.mono hSQ)) hr
    refine ⟨Φ z, ⟨z, hSQ hz, rfl⟩, ?_⟩
    rw [hex, hSt z hz]
    exact Prod.ext rfl hzr
  calc ENNReal.ofReal δ ≤ ENNReal.ofReal (Φ y 1 - Φ x 1) := ENNReal.ofReal_le_ofReal hxy
    _ = volume (Icc (Φ x 1) (Φ y 1)) := (Real.volume_Icc).symm
    _ ≤ _ := measure_mono hsub

end PlanarASD
