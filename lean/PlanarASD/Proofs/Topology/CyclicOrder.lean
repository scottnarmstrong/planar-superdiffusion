module

public import PlanarASD.Proofs.Topology.CutOffs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Monotone.Basic
import PlanarASD.Proofs.Topology.Crossing
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The cyclic order of disjoint curves between two disks

The substitute for Lemma 9.4 (§9.3) in the form that the proof of Proposition 9.2 uses: disjoint
continua that join the boundaries of two disjoint disks arrive in the cyclic order in which they
start, up to the orientation. Angles are measured from the end points of one of the curves. A square
is a disk in this sense by `exists_disk_chart` in `Proofs/Contours/Lines/Boundary.lean`.
-/

public section

open Set Topology
open scoped RealInnerProductSpace

namespace PlanarASD

/-- Four disjoint compact connected sets between two disjoint closed disks `Ψ ⁻¹' D`, `Ψ' ⁻¹' D`
(`D` the unit disk): if their end points alternate on the first circle, they alternate on the
second (§9.3, proof of Lemma 9.4). -/
theorem chords_meet_of_disjoint_curves (Ψ Ψ' : Plane ≃ₜ Plane)
    (hdisj : ∀ z, ‖Ψ z‖ ≤ 1 → 1 < ‖Ψ' z‖)
    {γ : Fin 4 → Set Plane} (hγ : ∀ i, IsCompact (γ i)) (hγc : ∀ i, IsPreconnected (γ i))
    (hγd : Pairwise fun i j => Disjoint (γ i) (γ j))
    (hγ1 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ z‖) (hγ2 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ' z‖) {x y : Fin 4 → Plane}
    (hx : ∀ i, x i ∈ γ i) (hy : ∀ i, y i ∈ γ i) (hx1 : ∀ i, ‖Ψ (x i)‖ = 1)
    (hy1 : ∀ i, ‖Ψ' (y i)‖ = 1)
    (h : (segment ℝ (Ψ (x 0)) (Ψ (x 2)) ∩ segment ℝ (Ψ (x 1)) (Ψ (x 3))).Nonempty) :
    (segment ℝ (Ψ' (y 0)) (Ψ' (y 2)) ∩ segment ℝ (Ψ' (y 1)) (Ψ' (y 3))).Nonempty := by
  let A : Fin 4 → Fin 4 → Set Plane := fun i j =>
    γ i ∪ Ψ'.symm '' segment ℝ (Ψ' (y i)) (Ψ' (y j)) ∪ γ j
  have segk : ∀ u v : Plane, IsCompact (segment ℝ u v) := fun u v => by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have hAk : ∀ i j, IsCompact (A i j) := fun i j =>
    ((hγ i).union ((segk _ _).image Ψ'.symm.continuous)).union (hγ j)
  have hAc : ∀ i j, IsPreconnected (A i j) := fun i j =>
    IsPreconnected.union (y j) (Or.inr ⟨Ψ' (y j), right_mem_segment _ _ _, by simp⟩) (hy j)
      (IsPreconnected.union (y i) (hy i) ⟨Ψ' (y i), left_mem_segment _ _ _, by simp⟩ (hγc i)
        ((convex_segment _ _).isPreconnected.image _ Ψ'.symm.continuous.continuousOn)) (hγc j)
  have hA1 : ∀ i j, ∀ z ∈ A i j, 1 ≤ ‖Ψ z‖ := by
    rintro i j z ((hz | ⟨w, hw, rfl⟩) | hz)
    · exact hγ1 i z hz
    · by_contra hcon
      have h1 := hdisj _ (not_le.1 hcon).le
      rw [Homeomorph.apply_symm_apply] at h1
      have h2 : w ∈ Metric.closedBall (0 : Plane) 1 :=
        (convex_closedBall (0 : Plane) 1).segment_subset
          (mem_closedBall_zero_iff.2 (hy1 i).le) (mem_closedBall_zero_iff.2 (hy1 j).le) hw
      exact absurd (mem_closedBall_zero_iff.1 h2) (not_le.2 h1)
    · exact hγ1 j z hz
  have hmix : ∀ i j k, k ≠ i → k ≠ j → ∀ z ∈ γ k,
      z ∉ Ψ'.symm '' segment ℝ (Ψ' (y i)) (Ψ' (y j)) := by
    rintro i j k hi hj z hz ⟨w, hw, rfl⟩
    have h1 := hγ2 k _ hz
    rw [Homeomorph.apply_symm_apply] at h1
    rcases eq_or_eq_of_mem_segment_of_one_le_norm (hy1 i) (hy1 j) hw h1 with h | h
    · rw [h, Homeomorph.symm_apply_apply] at hz
      exact disjoint_left.1 (hγd hi) hz (hy i)
    · rw [h, Homeomorph.symm_apply_apply] at hz
      exact disjoint_left.1 (hγd hj) hz (hy j)
  have img : ∀ i j, IsCompact (Ψ '' A i j) ∧ IsPreconnected (Ψ '' A i j) ∧
      ∀ z ∈ Ψ '' A i j, 1 ≤ ‖z‖ := fun i j =>
    ⟨(hAk i j).image Ψ.continuous, (hAc i j).image _ Ψ.continuous.continuousOn, by
      rintro _ ⟨z, hz, rfl⟩; exact hA1 i j z hz⟩
  obtain ⟨w, ⟨z, hz, hzw⟩, ⟨z', hz', hzw'⟩⟩ := crossing_outside_disk (img 0 2).1 (img 1 3).1
    (img 0 2).2.1 (img 1 3).2.1 (img 0 2).2.2 (img 1 3).2.2 (hx1 0) (hx1 1) (hx1 2) (hx1 3)
    ⟨_, Or.inl (Or.inl (hx 0)), rfl⟩ ⟨_, Or.inr (hx 2), rfl⟩
    ⟨_, Or.inl (Or.inl (hx 1)), rfl⟩ ⟨_, Or.inr (hx 3), rfl⟩ h
  obtain rfl : z = z' := Ψ.injective (hzw.trans hzw'.symm)
  rcases hz with (hz | hz) | hz <;> rcases hz' with (hz' | hz') | hz'
  · exact absurd hz' (disjoint_left.1 (hγd (by decide)) hz)
  · exact absurd hz' (hmix 1 3 0 (by decide) (by decide) z hz)
  · exact absurd hz' (disjoint_left.1 (hγd (by decide)) hz)
  · exact absurd hz (hmix 0 2 1 (by decide) (by decide) z hz')
  · obtain ⟨w1, hw1, h1⟩ := hz
    obtain ⟨w2, hw2, h2⟩ := hz'
    obtain rfl : w1 = w2 := Ψ'.symm.injective (h1.trans h2.symm)
    exact ⟨w1, hw1, hw2⟩
  · exact absurd hz (hmix 0 2 3 (by decide) (by decide) z hz')
  · exact absurd hz' (disjoint_left.1 (hγd (by decide)) hz)
  · exact absurd hz' (hmix 1 3 2 (by decide) (by decide) z hz)
  · exact absurd hz' (disjoint_left.1 (hγd (by decide)) hz)

private noncomputable def chordSide (φ b : ℝ) (z : Plane) : ℝ :=
  (z 0 - Real.cos φ) * (Real.sin (φ + b) - Real.sin φ) -
    (z 1 - Real.sin φ) * (Real.cos (φ + b) - Real.cos φ)

private theorem chordSide_circlePoint (φ b t : ℝ) :
    chordSide φ b (circlePoint (φ + t)) =
      4 * Real.sin (t / 2) * Real.sin (b / 2) * Real.sin ((b - t) / 2) := by
  have hc : ∀ s, Real.cos (φ + s) - Real.cos φ = -2 * Real.sin (φ + s / 2) * Real.sin (s / 2) := by
    intro s; rw [Real.cos_sub_cos]; ring_nf
  have hs : ∀ s, Real.sin (φ + s) - Real.sin φ = 2 * Real.sin (s / 2) * Real.cos (φ + s / 2) := by
    intro s; rw [Real.sin_sub_sin]; ring_nf
  have h2 : Real.sin ((b - t) / 2) = Real.sin (φ + b / 2) * Real.cos (φ + t / 2) -
      Real.cos (φ + b / 2) * Real.sin (φ + t / 2) := by
    rw [← Real.sin_sub]; ring_nf
  simp only [chordSide, circlePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hc, hs, hc, hs, h2]; ring

private theorem chordSide_combo (φ b : ℝ) (u v : Plane) {α β : ℝ} (h : α + β = 1) :
    chordSide φ b (α • u + β • v) = α * chordSide φ b u + β * chordSide φ b v := by
  have : α = 1 - β := by linarith
  subst this
  simp only [chordSide, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem convex_combo_pos {α β p q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (hp : 0 < p) (hq : 0 < q) : 0 < α * p + β * q := by
  rcases hα.eq_or_lt with rfl | hα
  · have : β = 1 := by linarith
    subst this; simpa using hq
  · have := mul_pos hα hp
    have := mul_nonneg hβ hq.le
    linarith

/-- Two chords of the unit circle from distinct end points meet if and only if their end points
alternate. -/
theorem chords_meet_iff_angle_between {φ a b c : ℝ} (ha : a ∈ Ioo 0 (2 * Real.pi))
    (hb : b ∈ Ioo 0 (2 * Real.pi)) (hc : c ∈ Ioo 0 (2 * Real.pi)) (hab : a ≠ b) (hbc : b ≠ c) :
    (segment ℝ (circlePoint φ) (circlePoint (φ + b)) ∩
        segment ℝ (circlePoint (φ + a)) (circlePoint (φ + c))).Nonempty ↔
      (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  have hpos : ∀ t ∈ Ioo (0:ℝ) (2 * Real.pi), 0 < Real.sin (t / 2) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hlt : ∀ t ∈ Ioo (0:ℝ) (2 * Real.pi), t < b →
      0 < chordSide φ b (circlePoint (φ + t)) := by
    intro t ht htb
    rw [chordSide_circlePoint]
    have h1 := hpos t ht
    have h2 := hpos b hb
    have h3 : 0 < Real.sin ((b - t) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hb.2])
    positivity
  have hgt : ∀ t ∈ Ioo (0:ℝ) (2 * Real.pi), b < t →
      chordSide φ b (circlePoint (φ + t)) < 0 := by
    intro t ht htb
    rw [chordSide_circlePoint]
    have h1 := hpos t ht
    have h2 := hpos b hb
    have h3 : Real.sin ((b - t) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.2, hb.1])
    have : 0 < 4 * Real.sin (t / 2) * Real.sin (b / 2) := by positivity
    exact mul_neg_of_pos_of_neg this h3
  have h0 : chordSide φ b (circlePoint φ) = 0 := by simp [chordSide, circlePoint]
  have h0b : chordSide φ b (circlePoint (φ + b)) = 0 := by simp [chordSide, circlePoint]; ring
  constructor
  · rintro ⟨z, ⟨α, β, -, -, hαβ, rfl⟩, ⟨α', β', hα', hβ', hαβ', h⟩⟩
    have h1 := congrArg (chordSide φ b) h
    rw [chordSide_combo _ _ _ _ hαβ, chordSide_combo _ _ _ _ hαβ', h0, h0b] at h1
    rcases lt_or_gt_of_ne hab with h2 | h2 <;> rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact Or.inl ⟨h2, h3⟩
    · have e1 := hlt a ha h2
      have e2 := hlt c hc h3
      linarith [convex_combo_pos hα' hβ' hαβ' e1 e2]
    · have e1 := hgt a ha h2
      have e2 := hgt c hc h3
      linarith [convex_combo_pos hα' hβ' hαβ' (neg_pos.2 e1) (neg_pos.2 e2)]
    · exact Or.inr ⟨h3, h2⟩
  · intro h
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ segment ℝ (circlePoint (φ + a)) (circlePoint (φ + c)),
        chordSide φ b z = 0 := by
      have hcont : Continuous (chordSide φ b) := by unfold chordSide; fun_prop
      have hp := (convex_segment (𝕜 := ℝ) (circlePoint (φ + a))
        (circlePoint (φ + c))).isPreconnected
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨z, hz, h⟩ := hp.intermediate_value (right_mem_segment _ _ _)
          (left_mem_segment _ _ _) hcont.continuousOn ⟨(hgt c hc h2).le, (hlt a ha h1).le⟩
        exact ⟨z, hz, h⟩
      · obtain ⟨z, hz, h⟩ := hp.intermediate_value (left_mem_segment _ _ _)
          (right_mem_segment _ _ _) hcont.continuousOn ⟨(hgt a ha h2).le, (hlt c hc h1).le⟩
        exact ⟨z, hz, h⟩
    refine ⟨z, ?_, hz⟩
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : Plane) 1).segment_subset
        (mem_closedBall_zero_iff.2 (norm_circlePoint _).le)
        (mem_closedBall_zero_iff.2 (norm_circlePoint _).le) hz)
    have hz2 : z 0 * z 0 + z 1 * z 1 ≤ 1 := by
      rw [← inner_plane_eq, real_inner_self_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg z) hz1
    -- `z = circlePoint φ + l • d` with `d = circlePoint (φ + b) - circlePoint φ`
    set d0 := Real.cos (φ + b) - Real.cos φ with hd0
    set d1 := Real.sin (φ + b) - Real.sin φ with hd1
    have hD : 0 < d0 * d0 + d1 * d1 := by
      have e1 : d0 * d0 + d1 * d1 = 4 * Real.sin (b / 2) ^ 2 := by
        rw [hd0, hd1, Real.cos_sub_cos, Real.sin_sub_sin]
        have e2 : (φ + b + φ) / 2 = φ + b / 2 := by ring
        have e3 : (φ + b - φ) / 2 = b / 2 := by ring
        rw [e2, e3]
        linear_combination (4 * Real.sin (b / 2) ^ 2) * Real.sin_sq_add_cos_sq (φ + b / 2)
      rw [e1]; have := hpos b hb; positivity
    have hcr : (z 0 - Real.cos φ) * d1 - (z 1 - Real.sin φ) * d0 = 0 := hz0
    have hφ := Real.sin_sq_add_cos_sq φ
    have hφb := Real.sin_sq_add_cos_sq (φ + b)
    have hinn : 2 * (Real.cos φ * d0 + Real.sin φ * d1) = -(d0 * d0 + d1 * d1) := by
      rw [hd0, hd1]; linear_combination hφb - hφ
    set l := ((z 0 - Real.cos φ) * d0 + (z 1 - Real.sin φ) * d1) / (d0 * d0 + d1 * d1) with hl
    have hl' : l * (d0 * d0 + d1 * d1) = (z 0 - Real.cos φ) * d0 + (z 1 - Real.sin φ) * d1 :=
      div_mul_cancel₀ _ hD.ne'
    have z0 : z 0 = Real.cos φ + l * d0 := by
      have : (z 0 - Real.cos φ - l * d0) * (d0 * d0 + d1 * d1) = 0 := by
        linear_combination d1 * hcr - d0 * hl'
      have := (mul_eq_zero.1 this).resolve_right hD.ne'; linarith
    have z1 : z 1 = Real.sin φ + l * d1 := by
      have : (z 1 - Real.sin φ - l * d1) * (d0 * d0 + d1 * d1) = 0 := by
        linear_combination (-d0) * hcr - d1 * hl'
      have := (mul_eq_zero.1 this).resolve_right hD.ne'; linarith
    have hll : (l * l - l) * (d0 * d0 + d1 * d1) ≤ 0 := by
      rw [z0, z1] at hz2
      have : (l * l - l) * (d0 * d0 + d1 * d1) = (Real.cos φ + l * d0) * (Real.cos φ + l * d0) +
          (Real.sin φ + l * d1) * (Real.sin φ + l * d1) - 1 := by
        linear_combination (-l) * hinn - hφ
      linarith
    have hll' : l * l - l ≤ 0 := by
      by_contra hcon; push Not at hcon; linarith [mul_pos hcon hD]
    have l0 : 0 ≤ l := by linarith [mul_self_nonneg l]
    have l1 : l ≤ 1 := by
      by_contra hcon; push Not at hcon
      linarith [mul_pos (show 0 < l by linarith) (show 0 < l - 1 by linarith)]
    refine ⟨1 - l, l, by linarith, l0, by ring, ?_⟩
    ext i; fin_cases i
    · change (1 - l) * Real.cos φ + l * Real.cos (φ + b) = z 0
      rw [z0, hd0]; ring
    · change (1 - l) * Real.sin φ + l * Real.sin (φ + b) = z 1
      rw [z1, hd1]; ring

private theorem injective_vec_four {ι : Type*} {o i j k : ι} (h1 : i ≠ o) (h2 : j ≠ o)
    (h3 : k ≠ o) (h4 : i ≠ j) (h5 : j ≠ k) (h6 : i ≠ k) : Function.Injective ![o, i, j, k] := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; revert hpq; simp; tauto)

/-- Betweenness of angles is preserved by four disjoint curves between two disks. -/
private theorem angle_between_of_disjoint_curves (Ψ Ψ' : Plane ≃ₜ Plane)
    (hdisj : ∀ z, ‖Ψ z‖ ≤ 1 → 1 < ‖Ψ' z‖)
    {ι : Type*} {γ : ι → Set Plane} (hγ : ∀ i, IsCompact (γ i)) (hγc : ∀ i, IsPreconnected (γ i))
    (hγd : Pairwise fun i j => Disjoint (γ i) (γ j))
    (hγ1 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ z‖) (hγ2 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ' z‖) {x y : ι → Plane}
    (hx : ∀ i, x i ∈ γ i) (hy : ∀ i, y i ∈ γ i) {o i j k : ι} {φ φ' ai aj ak bi bj bk : ℝ}
    (hσ : Function.Injective ![o, i, j, k])
    (hxo : Ψ (x o) = circlePoint φ) (hyo : Ψ' (y o) = circlePoint φ')
    (hai : ai ∈ Ioo 0 (2 * Real.pi)) (haj : aj ∈ Ioo 0 (2 * Real.pi))
    (hak : ak ∈ Ioo 0 (2 * Real.pi)) (hbi : bi ∈ Ioo 0 (2 * Real.pi))
    (hbj : bj ∈ Ioo 0 (2 * Real.pi)) (hbk : bk ∈ Ioo 0 (2 * Real.pi))
    (hxi : Ψ (x i) = circlePoint (φ + ai)) (hxj : Ψ (x j) = circlePoint (φ + aj))
    (hxk : Ψ (x k) = circlePoint (φ + ak)) (hyi : Ψ' (y i) = circlePoint (φ' + bi))
    (hyj : Ψ' (y j) = circlePoint (φ' + bj)) (hyk : Ψ' (y k) = circlePoint (φ' + bk))
    (nij : bi ≠ bj) (njk : bj ≠ bk) (hij : ai < aj) (hjk : aj < ak) :
    (bi < bj ∧ bj < bk) ∨ (bk < bj ∧ bj < bi) := by
  have h := chords_meet_of_disjoint_curves Ψ Ψ' hdisj (γ := fun p => γ (![o, i, j, k] p))
    (fun _ => hγ _) (fun _ => hγc _)
    (fun p q hpq => hγd (hσ.ne hpq)) (fun _ => hγ1 _) (fun _ => hγ2 _)
    (x := fun p => x (![o, i, j, k] p)) (y := fun p => y (![o, i, j, k] p))
    (fun _ => hx _) (fun _ => hy _)
    (by
      intro p; fin_cases p
      · change ‖Ψ (x o)‖ = 1; rw [hxo, norm_circlePoint]
      · change ‖Ψ (x i)‖ = 1; rw [hxi, norm_circlePoint]
      · change ‖Ψ (x j)‖ = 1; rw [hxj, norm_circlePoint]
      · change ‖Ψ (x k)‖ = 1; rw [hxk, norm_circlePoint])
    (by
      intro p; fin_cases p
      · change ‖Ψ' (y o)‖ = 1; rw [hyo, norm_circlePoint]
      · change ‖Ψ' (y i)‖ = 1; rw [hyi, norm_circlePoint]
      · change ‖Ψ' (y j)‖ = 1; rw [hyj, norm_circlePoint]
      · change ‖Ψ' (y k)‖ = 1; rw [hyk, norm_circlePoint])
    (by
      change (segment ℝ (Ψ (x o)) (Ψ (x j)) ∩ segment ℝ (Ψ (x i)) (Ψ (x k))).Nonempty
      rw [hxo, hxi, hxj, hxk]
      exact (chords_meet_iff_angle_between hai haj hak hij.ne hjk.ne).2 (Or.inl ⟨hij, hjk⟩))
  replace h : (segment ℝ (Ψ' (y o)) (Ψ' (y j)) ∩
    segment ℝ (Ψ' (y i)) (Ψ' (y k))).Nonempty := h
  rw [hyo, hyi, hyj, hyk] at h
  exact (chords_meet_iff_angle_between hbi hbj hbk nij njk).1 h

/-- A map which preserves betweenness is strictly monotone or strictly antitone. -/
private theorem strict_mono_or_anti_of_between {J : Type*} {a b : J → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) (key : ∀ i j k, a i < a j → a j < a k →
      (b i < b j ∧ b j < b k) ∨ (b k < b j ∧ b j < b i)) :
    (∀ i j, a i < a j → b i < b j) ∨ (∀ i j, a i < a j → b j < b i) := by
  let _ : LinearOrder J := LinearOrder.lift' a ha
  have hle : ∀ i j : J, i ≤ j ↔ a i ≤ a j := fun i j => Iff.rfl
  have hmon : Monotone b ∨ Antitone b := by
    rw [monotone_or_antitone_iff_uIcc]
    intro i k j hj
    rw [mem_uIcc] at hj
    simp only [hle] at hj
    rw [mem_uIcc]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1.eq_or_lt with h1 | h1
      · rw [ha h1]; exact (le_total _ _).imp (fun h => ⟨le_rfl, h⟩) (fun h => ⟨h, le_rfl⟩)
      rcases h2.eq_or_lt with h2 | h2
      · rw [ha h2]; exact (le_total _ _).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨le_rfl, h⟩)
      exact (key i j k h1 h2).imp (fun h => ⟨h.1.le, h.2.le⟩) (fun h => ⟨h.1.le, h.2.le⟩)
    · rcases h1.eq_or_lt with h1 | h1
      · rw [← ha h1]
        exact (le_total _ _).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨le_rfl, h⟩)
      rcases h2.eq_or_lt with h2 | h2
      · rw [ha h2]
        exact (le_total _ _).imp (fun h => ⟨le_rfl, h⟩) (fun h => ⟨h, le_rfl⟩)
      exact (key k j i h1 h2).symm.imp (fun h => ⟨h.1.le, h.2.le⟩) (fun h => ⟨h.1.le, h.2.le⟩)
  refine hmon.imp (fun h i j hij => ?_) (fun h i j hij => ?_)
  · exact lt_of_le_of_ne (h (hij.le : i ≤ j)) fun e => hij.ne (by rw [hb e])
  · exact lt_of_le_of_ne (h (hij.le : i ≤ j)) fun e => hij.ne (by rw [hb e])

/-- **Order of disjoint curves between two disks** (Lemma 9.4, §9.3, in the form in which the proof
of Proposition 9.2 uses it). The angles are measured from the end points of one curve `o`. -/
theorem order_of_disjoint_curves (Ψ Ψ' : Plane ≃ₜ Plane) (hdisj : ∀ z, ‖Ψ z‖ ≤ 1 → 1 < ‖Ψ' z‖)
    {ι : Type*} {γ : ι → Set Plane} (hγ : ∀ i, IsCompact (γ i)) (hγc : ∀ i, IsPreconnected (γ i))
    (hγd : Pairwise fun i j => Disjoint (γ i) (γ j))
    (hγ1 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ z‖) (hγ2 : ∀ i, ∀ z ∈ γ i, 1 ≤ ‖Ψ' z‖) {x y : ι → Plane}
    (hx : ∀ i, x i ∈ γ i) (hy : ∀ i, y i ∈ γ i) (o : ι) {φ φ' : ℝ} {a b : {i // i ≠ o} → ℝ}
    (hxo : Ψ (x o) = circlePoint φ) (hyo : Ψ' (y o) = circlePoint φ')
    (ha : ∀ i, a i ∈ Ioo 0 (2 * Real.pi))
    (hxa : ∀ i : {i // i ≠ o}, Ψ (x i) = circlePoint (φ + a i))
    (hb : ∀ i, b i ∈ Ioo 0 (2 * Real.pi))
    (hyb : ∀ i : {i // i ≠ o}, Ψ' (y i) = circlePoint (φ' + b i)) :
    (∀ i j, a i < a j → b i < b j) ∨ (∀ i j, a i < a j → b j < b i) := by
  have injx : Function.Injective a := by
    intro i j h
    by_contra hij
    have : x i = x j := Ψ.injective (by rw [hxa, hxa, h])
    exact disjoint_left.1 (hγd fun h => hij (Subtype.ext h)) (hx i) (this ▸ hx j)
  have injy : Function.Injective b := by
    intro i j h
    by_contra hij
    have : y i = y j := Ψ'.injective (by rw [hyb, hyb, h])
    exact disjoint_left.1 (hγd fun h => hij (Subtype.ext h)) (hy i) (this ▸ hy j)
  refine strict_mono_or_anti_of_between injx injy fun i j k hij hjk => ?_
  have nij : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have njk : j ≠ k := by rintro rfl; exact lt_irrefl _ hjk
  have nik : i ≠ k := by rintro rfl; exact lt_asymm hij hjk
  exact angle_between_of_disjoint_curves Ψ Ψ' hdisj hγ hγc hγd hγ1 hγ2 hx hy
    (injective_vec_four i.2 j.2 k.2 (fun h => nij (Subtype.ext h)) (fun h => njk (Subtype.ext h))
      (fun h => nik (Subtype.ext h))) hxo hyo (ha i) (ha j) (ha k) (hb i) (hb j) (hb k)
    (hxa i) (hxa j) (hxa k) (hyb i) (hyb j) (hyb k) (injy.ne nij) (injy.ne njk) hij hjk

end PlanarASD
