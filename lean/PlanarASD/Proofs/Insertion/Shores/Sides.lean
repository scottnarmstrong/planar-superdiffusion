module

public import PlanarASD.Proofs.Insertion.Shores.Constant
public import PlanarASD.Proofs.Insertion.Shores.Finite
public import PlanarASD.Proofs.Insertion.Shores.Near
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The two sides of `Γ_v`

Proof of `ShoreSides.Stmt` (`u.shore.sides`, (10.4), proof of Lemma 10.2).
-/

public section

open Set Filter Topology

namespace PlanarASD

namespace Shores

/-- If `O` takes finitely many values on `s` and no value twice with another one in between, in the
order given by `d > 0`, then it is constant where `d` is small. -/
private theorem exists_eventually_const {β : Type*} {s : Set ℝ} {d : ℝ → ℝ} {O : ℝ → β}
    {𝒪 : Set β} (h𝒪 : 𝒪.Finite) (hO : ∀ w ∈ s, O w ∈ 𝒪) (hd : ∀ w ∈ s, 0 < d w)
    (hsmall : ∀ δ > 0, ∃ w ∈ s, d w < δ)
    (hbetween : ∀ w1 ∈ s, ∀ w2 ∈ s, ∀ w3 ∈ s, d w1 < d w2 → d w2 < d w3 → O w1 = O w3 →
      O w2 = O w1) :
    ∃ C, ∃ δ > 0, ∀ w ∈ s, d w < δ → O w = C := by
  have hfreq : ∃ C ∈ 𝒪, ∀ δ > 0, ∃ w ∈ s, d w < δ ∧ O w = C := by
    by_contra h
    push Not at h
    choose! δ hδ hne using h
    rcases 𝒪.eq_empty_or_nonempty with he | hne𝒪
    · obtain ⟨w, hw, -⟩ := hsmall 1 one_pos
      simpa [he] using hO w hw
    obtain ⟨C0, hC0, hmin⟩ := h𝒪.exists_minimalFor δ 𝒪 hne𝒪
    have hle : ∀ C ∈ 𝒪, δ C0 ≤ δ C := fun C hC => by
      rcases le_total (δ C0) (δ C) with h | h
      · exact h
      · exact hmin hC h
    obtain ⟨w, hw, hwd⟩ := hsmall (δ C0) (hδ C0 hC0)
    exact hne (O w) (hO w hw) w hw (hwd.trans_le (hle _ (hO w hw))) rfl
  obtain ⟨C, -, hC⟩ := hfreq
  obtain ⟨w3, hw3, -, h3⟩ := hC 1 one_pos
  refine ⟨C, d w3, hd w3 hw3, fun w2 hw2 h23 => ?_⟩
  obtain ⟨w1, hw1, h12, h1⟩ := hC (d w2) (hd w2 hw2)
  rw [hbetween w1 hw1 w2 hw2 w3 hw3 h12 h23 (h1.trans h3.symm), h1]

variable {a b : Plane} {f U : Plane → ℝ} {A η : ℝ}

/-- One side of (10.4). `s` is a set of values near `v`, on one side of `v`, `d` is the
distance to `v`, and `T` is the region which contains `Γ_w` for `w ∈ s`. -/
private theorem exists_side (H : CarriedData a b f U A η) {v h : ℝ}
    (hf : ∀ x ∈ rectShore a b U v, f x.1 = h)
    (hnear : ∀ x ∈ rectShore a b U v, ∀ Δ ∈ 𝓝 x, ∀ᶠ w in 𝓝 v, (rectShore a b U w ∩ Δ).Nonempty)
    {s : Set ℝ} {d : ℝ → ℝ} {H' : ℝ → ℝ} {T : Set (closedRect a b)}
    (hs : s ⊆ shoreValues a b U) (hd : ∀ w ∈ s, 0 < d w)
    (hsmall : ∀ δ > 0, ∀ P : ℝ → Prop, (∀ᶠ w in 𝓝 v, P w) → ∃ w ∈ s, d w < δ ∧ P w)
    (hsep : ∀ w1 ∈ s, ∀ w2 ∈ s, ∀ w3 ∈ s, d w1 < d w2 → d w2 < d w3 →
      Separates univ (rectShore a b U w2) (rectShore a b U w1) (rectShore a b U w3))
    (hH : ∀ w ∈ s, H' w ≠ h ∧ ∀ x ∈ rectShore a b U w, f x.1 = H' w)
    (hT : ∀ O : Set (closedRect a b), IsPreconnected O →
      Disjoint O (frontier (highRegion a b U v)) →
      (∃ w ∈ s, (O ∩ rectShore a b U w).Nonempty) → O ⊆ T) :
    ∃ O : Set (closedRect a b), (∃ x : closedRect a b, f x.1 ≠ h ∧
      O = connectedComponentIn {y | f y.1 ≠ h} x) ∧ O ⊆ T ∧ rectShore a b U v ⊆ closure O := by
  have hU := continuousOn_carried H
  set E : Set (closedRect a b) := {y | f y.1 ≠ h} with hE
  have hF : ∀ w ∈ s, ShoreFacts a b U w := fun w hw => shoreFacts H.lt hU (hs hw)
  have hne : ∀ w ∈ s, ∃ x, x ∈ rectShore a b U w := fun w hw => (hF w hw).shore_conn.nonempty
  have : Nonempty (closedRect a b) := by
    obtain ⟨x, -⟩ := sideLo_one_nonempty H.lt
    exact ⟨x⟩
  choose! pt hpt using hne
  have hsub : ∀ w ∈ s, rectShore a b U w ⊆ E := fun w hw x hx => by
    change f x.1 ≠ h
    rw [(hH w hw).2 x hx]
    exact (hH w hw).1
  set O : ℝ → Set (closedRect a b) := fun w => connectedComponentIn E (pt w) with hO
  have hΓ : ∀ w ∈ s, rectShore a b U w ⊆ O w := fun w hw =>
    (hF w hw).shore_conn.isPreconnected.subset_connectedComponentIn (hpt w hw) (hsub w hw)
  -- the components are large, so there are finitely many
  obtain ⟨n, hn⟩ := H.components (b 0 - a 0) (sub_pos.2 (H.lt 0))
  have hfin : (largeComponents (fun x : closedRect a b => f x.1) h (b 0 - a 0)).Finite :=
    finite_of_encard_le_coe (hn h)
  have hlarge : ∀ w ∈ s,
      O w ∈ largeComponents (fun x : closedRect a b => f x.1) h (b 0 - a 0) := by
    intro w hw
    have hb : Bornology.IsBounded (O w) :=
      isClosed_closure.isCompact.isBounded.subset subset_closure
    exact ⟨⟨pt w, rfl⟩, (hF w hw).diam.trans (Metric.diam_mono (hΓ w hw) hb)⟩
  have hbetween : ∀ w1 ∈ s, ∀ w2 ∈ s, ∀ w3 ∈ s, d w1 < d w2 → d w2 < d w3 → O w1 = O w3 →
      O w2 = O w1 := by
    intro w1 h1 w2 h2 w3 h3 h12 h23 h13
    have h3' : rectShore a b U w3 ⊆ O w1 := h13 ▸ hΓ w3 h3
    obtain ⟨z, hz1, hz2⟩ := hsep w1 h1 w2 h2 w3 h3 h12 h23 (O w1) (subset_univ _)
      isPreconnected_connectedComponentIn ⟨pt w1, hΓ w1 h1 (hpt w1 h1), hpt w1 h1⟩
      ⟨pt w3, h3' (hpt w3 h3), hpt w3 h3⟩
    exact (connectedComponentIn_eq (hΓ w2 h2 hz2)).trans (connectedComponentIn_eq hz1).symm
  obtain ⟨C, δ, hδ, hC⟩ := exists_eventually_const hfin hlarge hd
    (fun δ hδ => by
      obtain ⟨w, hw, hwd, -⟩ := hsmall δ hδ (fun _ => True) (Eventually.of_forall fun _ => trivial)
      exact ⟨w, hw, hwd⟩) hbetween
  obtain ⟨w0, hw0, hw0d, -⟩ := hsmall δ hδ (fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hC0 : C = O w0 := (hC w0 hw0 hw0d).symm
  have hCc : IsPreconnected C := hC0 ▸ isPreconnected_connectedComponentIn
  have hCE : C ⊆ E := hC0 ▸ connectedComponentIn_subset _ _
  have hCΓ : ∀ w ∈ s, d w < δ → rectShore a b U w ⊆ C := fun w hw hwd =>
    hC w hw hwd ▸ hΓ w hw
  refine ⟨C, ⟨pt w0, hsub w0 hw0 (hpt w0 hw0), hC0⟩, ?_, fun x hx => ?_⟩
  · refine hT C hCc (disjoint_left.2 fun z hz hfz => hCE hz (hf z hfz)) ⟨w0, hw0, ?_⟩
    exact ⟨pt w0, hCΓ w0 hw0 hw0d (hpt w0 hw0), hpt w0 hw0⟩
  · refine mem_closure_iff_nhds.2 fun Δ hΔ => ?_
    obtain ⟨w, hw, hwd, z, hz, hzΔ⟩ := hsmall δ hδ _ (hnear x hx Δ hΔ)
    exact ⟨z, hzΔ, hCΓ w hw hwd hz⟩

end Shores

open Shores

/-- Step `u.shore.sides`, (10.4), proof of Lemma 10.2. -/
theorem ShoreSides.proof : ShoreSides.Stmt := by
  intro a b f U A η H
  have hU := continuousOn_carried H
  have h1 := ShoreConstant.proof a b f U A η H
  have h2 := ShoreNear.proof a b U H.lt hU
  refine (h1.union h2).mono ?_
  rintro v ⟨hv, hbad⟩
  by_contra hex
  rw [mem_union, not_or] at hex
  obtain ⟨⟨h, hf⟩, hnear⟩ : (∃ h : ℝ, ∀ x ∈ rectShore a b U v, f x.1 = h) ∧
      ∀ x ∈ rectShore a b U v, ∀ Δ ∈ 𝓝 x, ∀ᶠ w in 𝓝 v, (rectShore a b U w ∩ Δ).Nonempty :=
    ⟨by_contra fun c => hex.1 ⟨hv, c⟩, by_contra fun c => hex.2 ⟨hv, c⟩⟩
  refine hbad ⟨h, hf, ?_⟩
  -- the values with a constant different from `h` are all but countably many
  set V : Set ℝ := {w ∈ shoreValues a b U | ∃ c : ℝ, c ≠ h ∧ ∀ x ∈ rectShore a b U w, f x.1 = c}
    with hV
  have hcount : (shoreValues a b U \ V).Countable := by
    obtain ⟨n, hn⟩ := H.components (b 0 - a 0) (sub_pos.2 (H.lt 0))
    have hfin := finite_of_encard_le_coe
      (ShoreFinite.proof a b f U A η H h n (hn h) : _ ≤ ((n + 1 : ℕ) : ℕ∞))
    refine (h1.union hfin.countable).mono ?_
    rintro w ⟨hw, hwV⟩
    by_cases hc : ∃ c : ℝ, ∀ x ∈ rectShore a b U w, f x.1 = c
    · obtain ⟨c, hc⟩ := hc
      refine Or.inr ⟨hw, ?_⟩
      by_contra hne
      refine hwV ⟨hw, c, fun e => hne (e ▸ hc), hc⟩
    · exact Or.inl ⟨hw, hc⟩
  choose! H' hH' using fun w (hw : w ∈ V) => hw.2
  have hdense : ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ shoreValues a b U → (W ∩ V).Nonempty := by
    intro W hW hne hWI
    obtain ⟨w, hwW, hw⟩ := (hcount.dense_compl ℝ).inter_open_nonempty W hW hne
    exact ⟨w, hwW, by_contra fun h => hw ⟨hWI hwW, h⟩⟩
  have hsmall : ∀ (J : Set ℝ) (d : ℝ → ℝ), IsOpen J → v ∈ closure J → ContinuousAt d v → d v = 0 →
      ∀ δ > 0, ∀ P : ℝ → Prop, (∀ᶠ w in 𝓝 v, P w) → ∃ w ∈ V ∩ J, d w < δ ∧ P w := by
    intro J d hJ hvJ hdc hd0 δ hδ P hP
    have h3 : ∀ᶠ w in 𝓝 v, d w < δ ∧ P w ∧ w ∈ shoreValues a b U :=
      (hdc.eventually (gt_mem_nhds (hd0 ▸ hδ))).and
        (hP.and ((isOpen_shoreValues H.lt hU).eventually_mem hv))
    obtain ⟨W, hWP, hW, hvW⟩ := mem_nhds_iff.1 h3
    obtain ⟨w, ⟨hwW, hwJ⟩, hwV⟩ := hdense (W ∩ J) (hW.inter hJ)
      (mem_closure_iff.1 hvJ W hW hvW) fun w hw => (hWP hw.1).2.2
    exact ⟨w, ⟨hwV, hwJ⟩, (hWP hwW).1, (hWP hwW).2.1⟩
  have hsub : ∀ J : Set ℝ, V ∩ J ⊆ shoreValues a b U := fun J w hw => hw.1.1
  have hlo : ∀ w ∈ shoreValues a b U, ∀ x ∈ sideLo a b 1, U x.1 ≤ w :=
    fun w hw x hx => (hw.1 x hx).le
  have hord := ShoreOrder.proof a b U H.lt hU
  constructor
  · obtain ⟨O, hO, hOT, hOcl⟩ := exists_side H hf hnear (s := V ∩ Ioi v)
      (d := fun w => w - v) (H' := H') (T := highRegion a b U v) (hsub _)
      (fun w hw => sub_pos.2 hw.2)
      (hsmall _ _ isOpen_Ioi (by rw [closure_Ioi]; exact self_mem_Ici)
        (continuousAt_id.sub continuousAt_const) (sub_self v))
      (fun w1 m1 w2 m2 w3 m3 l12 l23 => (hord w1 m1.1.1 w2 m2.1.1 (by linarith)).2.2.2 w3
        m3.1.1 (by linarith))
      (fun w hw => hH' w hw.1) (fun O hO hd ⟨w, hw, z, hzO, hz⟩ =>
        subset_of_disjoint_frontier hO hd
          ⟨z, hzO, (hord v hv w hw.1.1 hw.2).2.1 hz⟩)
    exact ⟨O, ⟨hO, fun _ => hOT, fun c => absurd trivial c, hOcl⟩⟩
  · obtain ⟨O, hO, hOT, hOcl⟩ := exists_side H hf hnear (s := V ∩ Iio v)
      (d := fun w => v - w) (H' := H') (T := (closure (highRegion a b U v))ᶜ) (hsub _)
      (fun w hw => sub_pos.2 hw.2)
      (hsmall _ _ isOpen_Iio (by rw [closure_Iio]; exact self_mem_Iic)
        (continuousAt_const.sub continuousAt_id) (sub_self v))
      (fun w1 m1 w2 m2 w3 m3 l12 l23 S hS hSc h1' h3' =>
        (hord w3 m3.1.1 w2 m2.1.1 (by linarith)).2.2.2 w1 m1.1.1 (by linarith) S hS hSc h3' h1')
      (fun w hw => hH' w hw.1) (fun O hO hd ⟨w, hw, z, hzO, hz⟩ =>
        subset_compl_closure_of_disjoint_frontier hO hd
          ⟨z, hzO, (hord w hw.1.1 v hv hw.2).2.2.1 hz⟩)
    exact ⟨O, ⟨hO, fun c => c.elim, fun _ => hOT, hOcl⟩⟩

end PlanarASD
