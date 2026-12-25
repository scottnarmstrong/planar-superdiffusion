module

public import PlanarASD.Statements.Crossings.Depth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-! # Two points of a long shallow component

Proof of `TwoPoints.Stmt`, (6.3), proof of Proposition 6.2. The paper removes at each step a short
interval from every interval of `R_k` and adds the lengths. Here only the longer one of the two
remaining intervals is kept; its length is at least `10 θ_k^ε` for every `k`, and no sum is
needed. -/

public section

open Set Filter Topology

namespace PlanarASD

/-- One step: from an interval of length `10 η` remove the points near which `F` is large. -/
private theorem step {G : Set Plane} {f : Plane → ℝ} {k : Fin 2} {c l r η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 10) (hlen : 10 * η ≤ r - l)
    (hno : ∀ u ∈ G, ∀ v ∈ G, l ≤ u k → v k ≤ r → c < f u → c < f v → v k - u k < 4 * η) :
    ∃ l' r', l ≤ l' ∧ r' ≤ r ∧ 10 * η ^ 2 ≤ r' - l' ∧ ∀ x ∈ G, l' ≤ x k → x k ≤ r' → f x ≤ c := by
  have hsq : 10 * η ^ 2 ≤ η := by nlinarith
  by_cases hE : ∃ e ∈ G, l ≤ e k ∧ e k ≤ r ∧ c < f e
  · obtain ⟨e, he, hle, her, hce⟩ := hE
    rcases le_total (e k - l) (r - e k) with h | h
    · refine ⟨e k + 4 * η, r, by linarith, le_rfl, by linarith, fun x hx h1 h2 => ?_⟩
      by_contra! hcx
      linarith [hno e he x hx hle h2 hce hcx]
    · refine ⟨l, e k - 4 * η, le_rfl, by linarith, by linarith, fun x hx h1 h2 => ?_⟩
      by_contra! hcx
      linarith [hno x hx e he h1 her hcx hce]
  · push Not at hE
    exact ⟨l, r, le_rfl, le_rfl, by linarith, fun x hx h1 h2 => hE x hx h1 h2⟩

/-- **Step `u.twopoints`**, proof of Proposition 6.2. -/
theorem TwoPoints.proof : TwoPoints.Stmt := by
  intro d hd
  set m : ℝ := min (1 / 10) (d / 20) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by positivity)
  have hm1 : m ≤ 1 / 10 := min_le_left _ _
  refine ⟨m ^ 16, ⟨by positivity, pow_lt_one₀ hm0.le (by linarith) (by norm_num)⟩, ?_⟩
  intro δ hδ G f b k s hf hs
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2.trans_lt (pow_lt_one₀ hm0.le (by linarith) (by norm_num))
  by_contra! hno
  set η : ℕ → ℝ := fun j => (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) with hηdef
  have hη0 : ∀ j, 0 < η j := fun j => by positivity
  have hηm : η 0 ≤ m := by
    simp only [hηdef, pow_zero, pow_one]
    calc δ ^ (1 / 16 : ℝ) ≤ (m ^ 16) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hδ0.le hδ.2 (by norm_num)
      _ = m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
        norm_num
  have hηs : ∀ j, η (j + 1) = η j ^ 2 := fun j => by
    simp only [hηdef]
    rw [pow_succ, pow_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
  have hη1 : ∀ j, η j ≤ 1 / 10 := fun j => by
    induction j with
    | zero => exact hηm.trans hm1
    | succ j ih =>
      rw [hηs]
      nlinarith [hη0 j]
  -- the intervals
  let Good (j : ℕ) (I : ℝ × ℝ) : Prop := 10 * η j ≤ I.2 - I.1 ∧
    ∀ x ∈ G, I.1 ≤ x k → x k ≤ I.2 → f x ≤ b + δ ^ 2 ^ j
  have hstep : ∀ j I, Good j I → ∃ I', (I.1 ≤ I'.1 ∧ I'.2 ≤ I.2) ∧ Good (j + 1) I' := by
    intro j I hI
    obtain ⟨l, r, h1, h2, h3, h4⟩ := step (G := G) (f := f) (k := k) (c := b + (δ ^ 2 ^ j) ^ 2)
      (hη0 j) (hη1 j) hI.1 fun u hu v hv hul hvr hcu hcv => by
        by_contra! h
        obtain ⟨x, hx, hux, hxv, hfx⟩ := hno j u hu v hv h hcu hcv
        exact absurd (hI.2 x hx (hul.trans hux) (hxv.trans hvr)) (not_le.2 hfx)
    refine ⟨(l, r), ⟨h1, h2⟩, by rwa [hηs], ?_⟩
    rwa [pow_succ, pow_mul]
  have h0 : Good 0 (s, s + d / 2) := by
    refine ⟨?_, fun x hx _ _ => by simpa using (hf x hx).2⟩
    have : m ≤ d / 20 := min_le_right _ _
    simp only
    linarith
  choose! next hnext hgood using hstep
  let I : ℕ → ℝ × ℝ := fun j => Nat.rec (s, s + d / 2) (fun j J => next j J) j
  have hI : ∀ j, Good j (I j) := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => exact hgood j _ ih
  have hne : (⋂ j, Icc (I j).1 (I j).2).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun j => ?_)
      (fun j => nonempty_Icc.2 ?_) isCompact_Icc fun j => isClosed_Icc
    · exact Icc_subset_Icc (hnext j _ (hI j)).1 (hnext j _ (hI j)).2
    · linarith [(hI j).1, hη0 j]
  obtain ⟨p, hp⟩ := hne
  rw [mem_iInter] at hp
  obtain ⟨x, hx, rfl⟩ := hs (hp 0)
  have hlim : Tendsto (fun j : ℕ => b + δ ^ 2 ^ j) atTop (𝓝 (b + 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add b
  have := ge_of_tendsto' hlim fun j => (hI j).2 x hx (hp j).1 (hp j).2
  linarith [(hf x hx).1]

end PlanarASD
