module

public import PlanarASD.Proofs.Topology.Separation
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Path
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Crossing lemmas in the disk and outside the disk

The step between the Poincaré-Miranda theorem (`Separation.lean`) and the order of disjoint curves
(`CyclicOrder.lean`), which replaces Lemma 9.4 in the proof of Proposition 9.2.

* Two closed connected sets in the closed unit disk that contain `a, -a` and `b, -b` with `a`, `b`
  unit vectors meet.
* Two compact connected sets outside the open unit disk which contain the end points of two chords
  that meet, meet. A homeomorphism of the plane moves the intersection of the chords to the centre,
  and an inversion exchanges the inside and the outside.
-/

public section

open Set Topology
open scoped RealInnerProductSpace

namespace PlanarASD

/-- Disjoint closed connected sets contain points joined by disjoint paths nearby (a step to the
crossing lemmas). -/
theorem exists_disjoint_paths {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [LocallyPathConnectedSpace X] {K L : Set X} (hK : IsClosed K) (hL : IsClosed L)
    (hKc : IsPreconnected K) (hLc : IsPreconnected L) (hKL : Disjoint K L) {x₁ x₂ x₃ x₄ : X}
    (h1 : x₁ ∈ K) (h3 : x₃ ∈ K) (h2 : x₂ ∈ L) (h4 : x₄ ∈ L) :
    ∃ (γ : Path x₁ x₃) (δ : Path x₂ x₄), ∀ s t, γ s ≠ δ t := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ := normal_separation hK hL hKL
  have aux : ∀ {K U : Set X} {a b : X}, IsOpen U → IsPreconnected K → K ⊆ U → a ∈ K → b ∈ K →
      JoinedIn U a b := by
    intro K U a b hU hK hKU ha hb
    have hc : IsConnected (connectedComponentIn U a) :=
      isConnected_connectedComponentIn_iff.2 (hKU ha)
    exact ((hU.connectedComponentIn.isConnected_iff_isPathConnected.1 hc).joinedIn a
      (mem_connectedComponentIn (hKU ha)) b (hK.subset_connectedComponentIn ha hKU hb)).mono
        (connectedComponentIn_subset _ _)
  have hγ := aux hU hKc hKU h1 h3
  have hδ := aux hV hLc hLV h2 h4
  exact ⟨hγ.somePath, hδ.somePath, fun s t h =>
    disjoint_left.1 hUV (hγ.somePath_mem s) (h ▸ hδ.somePath_mem t)⟩

/-- The inner product of the plane in coordinates. -/
theorem inner_plane_eq (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem eq_or_eq_neg_of_common_normal {a b w : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hw : w ≠ 0) (h1 : ⟪w, a⟫ = 0) (h2 : ⟪w, b⟫ = 0) : b = a ∨ b = -a := by
  have ha' : a 0 * a 0 + a 1 * a 1 = 1 := by
    rw [← inner_plane_eq, real_inner_self_eq_norm_sq, ha]; simp
  have hb' : b 0 * b 0 + b 1 * b 1 = 1 := by
    rw [← inner_plane_eq, real_inner_self_eq_norm_sq, hb]; simp
  rw [inner_plane_eq] at h1 h2
  have hc : a 0 * b 1 - a 1 * b 0 = 0 := by
    by_contra hc
    apply hw
    have e0 : w 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination b 1 * h1 - a 1 * h2
    have e1 : w 1 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination a 0 * h2 - b 0 * h1
    ext i; fin_cases i
    · simpa [hc] using e0
    · simpa [hc] using e1
  have hsq : (a 0 * b 0 + a 1 * b 1 - 1) * (a 0 * b 0 + a 1 * b 1 + 1) = 0 := by
    linear_combination (b 0 * b 0 + b 1 * b 1) * ha' + hb' - (a 0 * b 1 - a 1 * b 0) * hc
  rcases mul_eq_zero.1 hsq with h | h
  · left; ext i; fin_cases i
    · change b 0 = a 0
      linear_combination a 0 * h - b 0 * ha' - a 1 * hc
    · change b 1 = a 1
      linear_combination a 1 * h - b 1 * ha' + a 0 * hc
  · right; ext i; fin_cases i
    · change b 0 = -a 0
      linear_combination a 0 * h - b 0 * ha' - a 1 * hc
    · change b 1 = -a 1
      linear_combination a 1 * h - b 1 * ha' + a 0 * hc

/-- **Crossing in the disk**, antipodal end points (§9.3, proof of Lemma 9.4). -/
theorem crossing_disk_antipodal {K L : Set Plane} (hK : IsClosed K) (hL : IsClosed L)
    (hKc : IsPreconnected K) (hLc : IsPreconnected L)
    (hK1 : K ⊆ Metric.closedBall 0 1) (hL1 : L ⊆ Metric.closedBall 0 1) {a b : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (haK : a ∈ K) (haK' : -a ∈ K) (hbL : b ∈ L) (hbL' : -b ∈ L) :
    (K ∩ L).Nonempty := by
  by_contra hne
  have hKL : Disjoint K L := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  set D : Set Plane := Metric.closedBall 0 1 with hD
  have := (convex_closedBall (0 : Plane) 1).locallyPathConnectedSpace
  have pre : ∀ {S : Set Plane}, S ⊆ D → IsPreconnected S →
      IsPreconnected ((↑) ⁻¹' S : Set D) := by
    intro S hS hSc
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hS]
    exact hSc
  obtain ⟨γ, δ, hγδ⟩ := exists_disjoint_paths (X := D) (hK.preimage continuous_subtype_val)
    (hL.preimage continuous_subtype_val) (pre hK1 hKc) (pre hL1 hLc) (hKL.preimage _)
    (x₁ := ⟨a, hK1 haK⟩) (x₃ := ⟨-a, hK1 haK'⟩) (x₂ := ⟨b, hL1 hbL⟩) (x₄ := ⟨-b, hL1 hbL'⟩)
    haK haK' hbL hbL'
  have hγc : Continuous fun s : ℝ => ((γ.extend s : D) : Plane) := by fun_prop
  have hδc : Continuous fun s : ℝ => ((δ.extend s : D) : Plane) := by fun_prop
  have bd : ∀ (z : D) (u : Plane), ‖u‖ = 1 → |⟪(z : Plane), u⟫| ≤ 1 := fun z u hu => by
    have h1 := abs_real_inner_le_norm (z : Plane) u
    have h2 : ‖(z : Plane)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [hu, mul_one] at h1; exact h1.trans h2
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  obtain ⟨s, hs, t, ht, h1, h2⟩ := poincare_miranda
    (f := fun z => -⟪((γ.extend z.1 : D) : Plane) - (δ.extend z.2 : D), a⟫)
    (g := fun z => ⟪((γ.extend z.1 : D) : Plane) - (δ.extend z.2 : D), b⟫)
    (by fun_prop) (by fun_prop)
    (fun t _ => by
      have := abs_le.1 (bd (δ.extend t) a ha)
      simp only [Path.extend_zero, inner_sub_left, haa]; linarith [this.2])
    (fun t _ => by
      have := abs_le.1 (bd (δ.extend t) a ha)
      simp only [Path.extend_one, inner_sub_left, inner_neg_left, haa]; linarith [this.1])
    (fun s _ => by
      have := abs_le.1 (bd (γ.extend s) b hb)
      simp only [Path.extend_zero, inner_sub_left, hbb]; linarith [this.2])
    (fun s _ => by
      have := abs_le.1 (bd (γ.extend s) b hb)
      simp only [Path.extend_one, inner_sub_left, inner_neg_left, hbb]; linarith [this.1])
  by_cases hw : ((γ.extend s : D) : Plane) - (δ.extend t : D) = 0
  · rw [Path.extend_apply _ hs, Path.extend_apply _ ht, sub_eq_zero] at hw
    exact hγδ _ _ (Subtype.ext hw)
  · rcases eq_or_eq_neg_of_common_normal ha hb hw (neg_eq_zero.1 h1) h2 with h | h
    · exact hne ⟨a, haK, h ▸ hbL⟩
    · exact hne ⟨-a, haK', h ▸ hbL⟩

/-- A homeomorphism of the plane which keeps the disk and moves `p` to the centre along rays. -/
private theorem exists_recentre {p : Plane} (hp : ‖p‖ < 1) :
    ∃ T : Plane ≃ₜ Plane, (∀ z, 1 ≤ ‖z‖ → 1 ≤ ‖T z‖) ∧ (∀ z, ‖z‖ = 1 → ‖T z‖ = 1) ∧
      ∀ z, ∃ c : ℝ, 0 ≤ c ∧ T z = c • (z - p) := by
  have hs0 : Metric.closedBall (-p) 1 ∈ 𝓝 (0 : Plane) :=
    Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
  have ht0 : Metric.closedBall (0 : Plane) 1 ∈ 𝓝 (0 : Plane) := Metric.closedBall_mem_nhds _ one_pos
  have hsc : Convex ℝ (Metric.closedBall (-p) 1) := convex_closedBall _ _
  have hsb := (NormedSpace.isVonNBounded_closedBall ℝ Plane 1)
  have hsb' : Bornology.IsVonNBounded ℝ (Metric.closedBall (-p) (1:ℝ)) :=
    (NormedSpace.isVonNBounded_iff ℝ).2 Metric.isBounded_closedBall
  let R := gaugeRescaleHomeomorph (Metric.closedBall (-p) 1) (Metric.closedBall (0 : Plane) 1)
    hsc hs0 hsb' (convex_closedBall _ _) ht0 hsb
  have hR : ∀ y, ‖R y‖ = gauge (Metric.closedBall (-p) 1) y := by
    intro y
    have h := gauge_gaugeRescale (Metric.closedBall (-p) 1) (absorbent_nhds_zero ht0) hsb y
    rwa [gauge_closedBall zero_le_one, div_one] at h
  refine ⟨(Homeomorph.addRight (-p)).trans R, ?_, ?_, ?_⟩
  · intro z hz
    change 1 ≤ ‖R (z + -p)‖
    rw [hR]
    by_contra h
    push Not at h
    have := (gauge_lt_one_iff_mem_interior hsc hs0).1 h
    rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_eq_norm] at this
    simp at this
    linarith
  · intro z hz
    change ‖R (z + -p)‖ = 1
    rw [hR, gauge_eq_one_iff_mem_frontier hsc hs0, frontier_closedBall _ one_ne_zero,
      mem_sphere_iff_norm]
    simpa using hz
  · intro z
    refine ⟨gauge (Metric.closedBall (-p) 1) (z + -p) /
      gauge (Metric.closedBall (0 : Plane) 1) (z + -p),
      div_nonneg (gauge_nonneg _) (gauge_nonneg _), ?_⟩
    change R (z + -p) = _
    rw [sub_eq_add_neg]; rfl

private theorem recentre_antipodal {p u v : Plane} (hp : ‖p‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpuv : p ∈ segment ℝ u v) {T : Plane → Plane} (hT1 : ∀ z, ‖z‖ = 1 → ‖T z‖ = 1)
    (hT : ∀ z, ∃ c : ℝ, 0 ≤ c ∧ T z = c • (z - p)) : T v = -T u := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hpuv
  obtain ⟨c, hc, hcu⟩ := hT u
  obtain ⟨d, hd, hdv⟩ := hT v
  have e1 : T u = (c * β) • (u - v) := by
    rw [hcu, mul_smul]; congr 1
    have : α = 1 - β := by linarith
    rw [this]; module
  have e2 : T v = -((d * α) • (u - v)) := by
    rw [hdv, mul_smul, ← smul_neg]; congr 1
    have : β = 1 - α := by linarith
    rw [this]; module
  have n1 := hT1 u hu
  have n2 := hT1 v hv
  rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)] at n1
  rw [e2, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at n2
  have h0 : ‖u - v‖ ≠ 0 := fun h => by simp [h] at n1
  have : c * β = d * α := mul_right_cancel₀ h0 (n1.trans n2.symm)
  rw [e1, e2, this]

/-- A point of a chord of the unit circle which is outside the open disk is an end point. -/
theorem eq_or_eq_of_mem_segment_of_one_le_norm {u v z : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : z ∈ segment ℝ u v) (h1 : 1 ≤ ‖z‖) : z = u ∨ z = v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
  have hα' : 0 < α := lt_of_le_of_ne hα fun h => hcon.2 (by
    subst h; have : β = 1 := by linarith
    simp [this])
  have hβ' : 0 < β := lt_of_le_of_ne hβ fun h => hcon.1 (by
    subst h; have : α = 1 := by linarith
    simp [this])
  have huv : u ≠ v := by
    rintro rfl; exact hcon.1 (by rw [← add_smul, hαβ, one_smul])
  exact absurd (norm_combo_lt_of_ne hu.le hv.le huv hα' hβ' hαβ) (not_lt.2 h1)

/-- **Crossing outside the disk**: two compact connected sets outside the open unit disk which
contain end points of two chords that meet, meet (§9.3, proof of Lemma 9.4). -/
theorem crossing_outside_disk {K L : Set Plane} (hK : IsCompact K) (hL : IsCompact L)
    (hKc : IsPreconnected K) (hLc : IsPreconnected L)
    (hK1 : ∀ z ∈ K, 1 ≤ ‖z‖) (hL1 : ∀ z ∈ L, 1 ≤ ‖z‖) {u₁ u₂ u₃ u₄ : Plane}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1) (h4 : ‖u₄‖ = 1)
    (h1K : u₁ ∈ K) (h3K : u₃ ∈ K) (h2L : u₂ ∈ L) (h4L : u₄ ∈ L)
    (hx : (segment ℝ u₁ u₃ ∩ segment ℝ u₂ u₄).Nonempty) : (K ∩ L).Nonempty := by
  obtain ⟨p, hp1, hp2⟩ := hx
  by_cases hp : 1 ≤ ‖p‖
  · have hpK : p ∈ K := by
      rcases eq_or_eq_of_mem_segment_of_one_le_norm h1 h3 hp1 hp with h | h <;>
        rw [h] <;> assumption
    have hpL : p ∈ L := by
      rcases eq_or_eq_of_mem_segment_of_one_le_norm h2 h4 hp2 hp with h | h <;>
        rw [h] <;> assumption
    exact ⟨p, hpK, hpL⟩
  push Not at hp
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_recentre hp
  let ι : Plane → Plane := fun z => (‖z‖ ^ 2)⁻¹ • z
  have hιc : ContinuousOn ι {z | 1 ≤ ‖z‖} := by
    refine ContinuousOn.smul (ContinuousOn.inv₀
      ((by fun_prop : Continuous fun z : Plane => ‖z‖ ^ 2).continuousOn) ?_) continuousOn_id
    intro z hz; have : (1:ℝ) ≤ ‖z‖ := hz
    positivity
  have hιn : ∀ z, 1 ≤ ‖z‖ → ‖ι z‖ = ‖z‖⁻¹ := by
    intro z hz
    have : ‖z‖ ≠ 0 := by positivity
    simp only [ι, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  have hιι : ∀ z, 1 ≤ ‖z‖ → ι (ι z) = z := by
    intro z hz
    have h0 : ‖z‖ ≠ 0 := by positivity
    change (‖ι z‖ ^ 2)⁻¹ • ι z = z
    rw [hιn z hz]
    simp only [ι, smul_smul]
    have : ((‖z‖⁻¹) ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  have hι1 : ∀ z, ‖z‖ = 1 → ι z = z := fun z hz => by simp [ι, hz]
  have img : ∀ {S : Set Plane}, IsCompact S → IsPreconnected S → (∀ z ∈ S, 1 ≤ ‖z‖) →
      IsClosed (ι '' (T '' S)) ∧ IsPreconnected (ι '' (T '' S)) ∧
        ι '' (T '' S) ⊆ Metric.closedBall 0 1 := by
    intro S hS hSc hS1
    have hsub : T '' S ⊆ {z | 1 ≤ ‖z‖} := by rintro _ ⟨z, hz, rfl⟩; exact hT1 z (hS1 z hz)
    refine ⟨((hS.image T.continuous).image_of_continuousOn (hιc.mono hsub)).isClosed,
      (hSc.image _ T.continuous.continuousOn).image _ (hιc.mono hsub), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, hιn z (hsub hz)]
    exact inv_le_one_of_one_le₀ (hsub hz)
  have mem : ∀ {S : Set Plane} {u : Plane}, u ∈ S → ‖u‖ = 1 → T u ∈ ι '' (T '' S) :=
    fun {S u} hu hn => ⟨T u, ⟨u, hu, rfl⟩, hι1 _ (hT2 u hn)⟩
  have hu := recentre_antipodal hp h1 h3 hp1 hT2 hT3
  have hv := recentre_antipodal hp h2 h4 hp2 hT2 hT3
  obtain ⟨k1, k2, k3⟩ := img hK hKc hK1
  obtain ⟨l1, l2, l3⟩ := img hL hLc hL1
  obtain ⟨w, ⟨_, ⟨z, hz, rfl⟩, hzw⟩, ⟨_, ⟨z', hz', rfl⟩, hzw'⟩⟩ :=
    crossing_disk_antipodal k1 l1 k2 l2 k3 l3 (hT2 _ h1) (hT2 _ h2) (mem h1K h1)
      (hu ▸ mem h3K h3) (mem h2L h2) (hv ▸ mem h4L h4)
  have : T z = T z' := by
    rw [← hιι _ (hT1 z (hK1 z hz)), ← hιι _ (hT1 z' (hL1 z' hz')), hzw, hzw']
  exact ⟨z, hz, T.injective this ▸ hz'⟩

end PlanarASD
