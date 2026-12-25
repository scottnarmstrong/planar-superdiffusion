module

public import PlanarASD.Statements.Background.Topology.Contours
import PlanarASD.Proofs.Topology.ShortPaths
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Components with a deep point are finitely many

Proof of `FinitelyManyComponents.Stmt` (§10.2): each large component of `{f ≠ b}` contains a point
of one finite net.
-/

public section

open Set Topology

namespace PlanarASD

private theorem isCompact_of_isRegion {B : Set Plane} (hB : IsRegion B) : IsCompact B := by
  rcases hB with ⟨a, b, -, rfl⟩ | ⟨z, r, -, rfl⟩ | ⟨z, r, R, -, -, rfl⟩
  · have h : closedRect a b = (WithLp.toLp 2) '' (univ.pi fun i => Icc (a i) (b i)) := by
      ext x
      constructor
      · exact fun hx => ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1, (hx i).2⟩, WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩ i
        exact ⟨(hy i trivial).1, (hy i trivial).2⟩
    rw [h]
    exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  · exact isCompact_closedBall z r
  · have h : IsClosed {x : Plane | r ≤ dist x z ∧ dist x z ≤ R} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    exact (isCompact_closedBall z R).of_isClosed_subset h fun x hx => Metric.mem_closedBall.2 hx.2

/-- A component of `{f ≠ b}` with a point `y` of depth `δ` contains every point to which `y` is
joined by a path of oscillation less than `δ`. -/
private theorem mem_of_path {B : Set Plane} {f : B → ℝ} {b δ : ℝ} {x y p : B}
    (hy : y ∈ connectedComponentIn {w | f w ≠ b} x) (hδ : δ < |f y - b|) {S : Set Plane}
    (hS : JoinedIn (B ∩ S) y p) (hosc : ∀ q : B, (q : Plane) ∈ S → |f q - f y| < δ) :
    p ∈ connectedComponentIn {w | f w ≠ b} x := by
  obtain ⟨γ, hγ⟩ := hS
  let γ' : unitInterval → B := fun t => ⟨γ t, (hγ t).1⟩
  have hγ' : Continuous γ' := γ.continuous.subtype_mk _
  have hsub : range γ' ⊆ {w | f w ≠ b} := by
    rintro _ ⟨t, rfl⟩ h
    have h1 := hosc (γ' t) (hγ t).2
    rw [h, abs_sub_comm] at h1
    exact lt_asymm h1 hδ
  have hy0 : γ' 0 = y := Subtype.ext γ.source
  have hp1 : γ' 1 = p := Subtype.ext γ.target
  have h1 : range γ' ⊆ connectedComponentIn {w | f w ≠ b} y :=
    (isPreconnected_range hγ').subset_connectedComponentIn ⟨0, hy0⟩ hsub
  rw [connectedComponentIn_eq hy]
  exact h1 ⟨1, hp1⟩

/-- If every large component of `{f ≠ b}` has a point of depth `δ`, then the number of these
components is bounded uniformly in `b` (§10.2). -/
theorem FinitelyManyComponents.proof : FinitelyManyComponents.Stmt := by
  intro B hB f d δ hf _ hδ hdeep
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_of_isRegion hB)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) δ hδ
  obtain ⟨C, -, hnet⟩ := PathNets.proof B hB
  obtain ⟨N, -, -, hcov⟩ := hnet (min (η / 2) 1)
    ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  refine ⟨N.card, fun b => ?_⟩
  -- every large component contains a point of the net
  have hkey : ∀ K ∈ largeComponents f b d, ∃ p : B, (p : Plane) ∈ N ∧ p ∈ K := by
    rintro K ⟨⟨x, rfl⟩, hdiam⟩
    have hx : x ∈ {w | f w ≠ b} := by
      by_contra h
      rw [connectedComponentIn_eq_empty h, Metric.diam_empty] at hdiam
      linarith
    have hdeepK : ∃ y ∈ connectedComponentIn {w | f w ≠ b} x, δ < |f y - b| := by
      have hK := isPreconnected_connectedComponentIn (x := x) (F := {w | f w ≠ b})
      have hxK : x ∈ connectedComponentIn {w | f w ≠ b} x := mem_connectedComponentIn hx
      have hne : ∀ w ∈ connectedComponentIn {w | f w ≠ b} x, f w ≠ b :=
        fun w hw => connectedComponentIn_subset {w | f w ≠ b} x hw
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hsub : connectedComponentIn {w | f w ≠ b} x ⊆ {w | f w < b} := by
          intro w hw
          rcases lt_or_gt_of_ne (hne w hw) with h | h
          · exact h
          obtain ⟨v, hv, hvb⟩ := hK.intermediate_value hxK hw hf.continuousOn ⟨hlt.le, h.le⟩
          exact absurd hvb (hne v hv)
        have heq : connectedComponentIn {w | f w < b} x
            = connectedComponentIn {w | f w ≠ b} x :=
          Subset.antisymm (connectedComponentIn_mono x
            (show {w | f w < b} ⊆ {w | f w ≠ b} from fun w h => ne_of_lt h))
            (hK.subset_connectedComponentIn hxK hsub)
        have h := (hdeep b x).2
        rw [heq] at h
        exact h hdiam
      · have hsub : connectedComponentIn {w | f w ≠ b} x ⊆ {w | b < f w} := by
          intro w hw
          rcases lt_or_gt_of_ne (hne w hw) with h | h
          swap
          · exact h
          obtain ⟨v, hv, hvb⟩ := hK.intermediate_value hw hxK hf.continuousOn ⟨h.le, hgt.le⟩
          exact absurd hvb (hne v hv)
        have heq : connectedComponentIn {w | b < f w} x
            = connectedComponentIn {w | f w ≠ b} x :=
          Subset.antisymm (connectedComponentIn_mono x
            (show {w | b < f w} ⊆ {w | f w ≠ b} from fun w h => ne_of_gt h))
            (hK.subset_connectedComponentIn hxK hsub)
        have h := (hdeep b x).1
        rw [heq] at h
        exact h hdiam
    obtain ⟨y, hyK, hyδ⟩ := hdeepK
    obtain ⟨p, hpN, hjoin⟩ := hcov y y.2
    have hpB : p ∈ B := hjoin.target_mem.1
    refine ⟨⟨p, hpB⟩, hpN, mem_of_path (p := ⟨p, hpB⟩) hyK hyδ hjoin fun q hq => ?_⟩
    have h1 : dist q y < η := by
      rw [Subtype.dist_eq]
      exact (Metric.mem_closedBall.1 hq).trans_lt
        ((min_le_left _ _).trans_lt (by linarith))
    have h2 := huc h1
    rwa [Real.dist_eq] at h2
  -- a large component is the component of each of its points
  have hsub : largeComponents f b d ⊆
      (fun p : B => connectedComponentIn {w | f w ≠ b} p) '' (Subtype.val ⁻¹' (N : Set Plane)) := by
    intro K hK
    obtain ⟨p, hpN, hpK⟩ := hkey K hK
    obtain ⟨⟨x, rfl⟩, -⟩ := hK
    exact ⟨p, hpN, (connectedComponentIn_eq hpK).symm⟩
  calc (largeComponents f b d).encard
      ≤ (Subtype.val ⁻¹' (N : Set Plane) : Set B).encard :=
        (encard_le_encard hsub).trans (encard_image_le _ _)
    _ ≤ (N : Set Plane).encard :=
        encard_le_encard_of_injOn (mapsTo_preimage _ _) Subtype.val_injective.injOn
    _ = N.card := encard_coe_eq_coe_finsetCard N

end PlanarASD
