module

public import PlanarASD.Statements.Insertion.Conclusion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The sum over the bands of heights

Proof of `BandSum.Stmt` (step `u.bands`, (10.16), proof of Proposition 3.5).
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarASD

/-- Step `u.bands`, (10.16), proof of Proposition 3.5. -/
theorem BandSum.proof : BandSum.Stmt := by
  intro γ ω A η M c₁ 𝒱 h hγ hA hη hc₁ hω hωγ hvol hM hhold
  -- a set of values whose heights lie in an interval is small
  have hsmall : ∀ (S : Set ℝ) (ℓ : ℝ), S ⊆ 𝒱 → (∀ v ∈ S, ∀ v' ∈ S, |h v - h v'| ≤ ℓ) →
      0 ≤ ℓ → Bornology.IsBounded S ∧ diam S ≤ A * ℓ ^ η := by
    intro S ℓ hS hℓ hℓ0
    have h1 : ∀ v ∈ S, ∀ v' ∈ S, dist v v' ≤ A * ℓ ^ η := fun v hv v' hv' => by
      rw [Real.dist_eq]
      exact (hhold v (hS hv) v' (hS hv')).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hℓ v hv v' hv') hη.le) hA.le)
    have h2 : 0 ≤ A * ℓ ^ η := mul_nonneg hA.le (Real.rpow_nonneg hℓ0 _)
    exact ⟨isBounded_iff.2 ⟨_, fun v hv v' hv' => h1 v hv v' hv'⟩,
      diam_le_of_forall_dist_le h2 h1⟩
  have hne : 𝒱.Nonempty := nonempty_of_measure_ne_zero hvol.ne'
  have hM0 : 0 ≤ M := by
    obtain ⟨v, hv⟩ := hne
    exact (abs_nonneg _).trans (hM v hv)
  have h𝒱b : Bornology.IsBounded 𝒱 := by
    refine (hsmall 𝒱 (2 * M) Subset.rfl (fun v hv v' hv' => ?_) (by linarith)).1
    have h1 := abs_le.1 (hM v hv)
    have h2 := abs_le.1 (hM v' hv')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have htop : volume 𝒱 ≠ ∞ :=
    ((Real.volume_le_diam 𝒱).trans_lt h𝒱b.ediam_ne_top.lt_top).ne
  set V₀ := (volume 𝒱).toReal with hV₀
  have hV0 : 0 < V₀ := ENNReal.toReal_pos hvol.ne' htop
  have hγη : 0 < γ * η - ω := by linarith
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      A * (8 * c₁) ^ η * a ^ (γ * η - ω) ≤ V₀ / 2 ∧ c₁ * a ^ γ ≤ 1 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and ?_ ?_)
    · have h1 := ((Real.continuousAt_rpow_const 0 (γ * η - ω) (Or.inr hγη.le)).tendsto).const_mul
        (A * (8 * c₁) ^ η)
      rw [Real.zero_rpow hγη.ne', mul_zero] at h1
      exact h1.eventually (eventually_le_nhds (half_pos hV0))
    · have h1 := ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto).const_mul c₁
      rw [Real.zero_rpow hγ.ne', mul_zero] at h1
      exact h1.eventually (eventually_le_nhds one_pos)
  obtain ⟨a₀, ha₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨V₀ ^ 2 * c₁ / (4 * (4 * M + 2)), a₀, by positivity, ha₀, fun a ha E hE => ?_⟩
  obtain ⟨hsm, hw1⟩ := hsub ha
  have ha0 : 0 < a := ha.1
  set w := c₁ * a ^ γ with hw
  have hw0 : 0 < w := mul_pos hc₁ (Real.rpow_pos_of_pos ha0 _)
  classical
  set N : ℝ := M / (w / 2) with hN
  have hN0 : 0 ≤ N := div_nonneg hM0 (by positivity)
  set J := (Finset.Icc ⌊-N⌋ ⌊N⌋).filter fun j =>
    ∃ v ∈ bandValues 𝒱 h w j, ∀ t ∈ E, 4 * w < |h v - t| with hJ
  refine ⟨J, fun j hj => (Finset.mem_filter.1 hj).2, ?_⟩
  have hband : ∀ j, Bornology.IsBounded (bandValues 𝒱 h w j) := by
    intro j
    refine (hsmall _ (w / 2) (fun v hv => hv.1) (fun v hv v' hv' => ?_) (by positivity)).1
    have h1 := hv.2
    have h2 := hv'.2
    simp only [heightBand, mem_Ico, add_mul, one_mul] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the values with an exceptional height
  set X : ℝ → Set ℝ := fun t => {v ∈ 𝒱 | |h v - t| ≤ 4 * w} with hX
  have hXvol : ∀ t, volume (X t) ≤ ENNReal.ofReal (A * (8 * w) ^ η) := by
    intro t
    have h1 := hsmall (X t) (8 * w) (fun v hv => hv.1) (fun v hv v' hv' => by
      have h1 := abs_le.1 hv.2
      have h2 := abs_le.1 hv'.2
      exact abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    refine (Real.volume_le_diam _).trans ?_
    rw [← ENNReal.ofReal_toReal h1.1.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal h1.2
  have hcover : 𝒱 ⊆ (⋃ t ∈ E, X t) ∪ ⋃ j ∈ J, bandValues 𝒱 h w j := by
    intro v hv
    by_cases hex : ∃ t ∈ E, |h v - t| ≤ 4 * w
    · obtain ⟨t, ht, hvt⟩ := hex
      exact Or.inl (mem_biUnion ht ⟨hv, hvt⟩)
    push Not at hex
    set j := ⌊h v / (w / 2)⌋ with hj
    have hvj : v ∈ bandValues 𝒱 h w j := by
      refine ⟨hv, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (h v / (w / 2)))
          (by positivity : 0 ≤ w / 2)
        rwa [div_mul_cancel₀ _ (by positivity : w / 2 ≠ 0)] at h1
      · have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (h v / (w / 2)))
          (by positivity : 0 < w / 2)
        rwa [div_mul_cancel₀ _ (by positivity : w / 2 ≠ 0)] at h1
    have hjm : j ∈ Finset.Icc ⌊-N⌋ ⌊N⌋ := by
      have h1 := abs_le.1 (hM v hv)
      refine Finset.mem_Icc.2 ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩
      · rw [hN, ← neg_div]
        exact div_le_div_of_nonneg_right h1.1 (by positivity)
      · exact div_le_div_of_nonneg_right h1.2 (by positivity)
    exact Or.inr (mem_biUnion (Finset.mem_filter.2 ⟨hjm, v, hvj, hex⟩) hvj)
  have hExvol : volume (⋃ t ∈ E, X t) ≤ ENNReal.ofReal (V₀ / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hXvol t).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hsm)
    have h1 : (8 * w) ^ η = (8 * c₁) ^ η * a ^ (γ * η) := by
      rw [hw, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0.le _),
        ← Real.rpow_mul ha0.le]
    have h2 : a ^ (γ * η - ω) = a ^ (-ω) * a ^ (γ * η) := by
      rw [← Real.rpow_add ha0]; congr 1; ring
    rw [h1, h2]
    calc (E.card : ℝ) * (A * ((8 * c₁) ^ η * a ^ (γ * η)))
        ≤ a ^ (-ω) * (A * ((8 * c₁) ^ η * a ^ (γ * η))) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hA.le
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ha0.le _)))
      _ = A * (8 * c₁) ^ η * (a ^ (-ω) * a ^ (γ * η)) := by ring
  -- the sum of the diameters is bounded below
  have hsum : V₀ / 2 ≤ ∑ j ∈ J, diam (bandValues 𝒱 h w j) := by
    have h1 : volume 𝒱 ≤ ENNReal.ofReal (V₀ / 2) +
        ENNReal.ofReal (∑ j ∈ J, diam (bandValues 𝒱 h w j)) := by
      refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hExvol ?_))
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => diam_nonneg]
      refine Finset.sum_le_sum fun j _ => (Real.volume_le_diam _).trans ?_
      rw [diam, ENNReal.ofReal_toReal (hband j).ediam_ne_top]
    have h2 : 0 ≤ ∑ j ∈ J, diam (bandValues 𝒱 h w j) := Finset.sum_nonneg fun j _ => diam_nonneg
    rw [← ENNReal.ofReal_toReal htop, ← hV₀, ← ENNReal.ofReal_add (by positivity) h2,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  have hcard : (J.card : ℝ) ≤ (4 * M + 2) / w := by
    have h1 : J.card ≤ (Finset.Icc ⌊-N⌋ ⌊N⌋).card := Finset.card_filter_le _ _
    rw [Int.card_Icc] at h1
    have h2 : (0 : ℤ) ≤ ⌊N⌋ + 1 - ⌊-N⌋ := by
      have := Int.floor_le_floor (show -N ≤ N by linarith)
      omega
    have h3 : ((J.card : ℕ) : ℤ) ≤ ⌊N⌋ + 1 - ⌊-N⌋ := by
      have := Int.toNat_of_nonneg h2
      omega
    have h4 : (J.card : ℝ) ≤ (⌊N⌋ : ℝ) + 1 - (⌊-N⌋ : ℝ) := by exact_mod_cast h3
    have h5 := Int.floor_le N
    have h6 := Int.lt_floor_add_one (-N)
    have h7 : (4 * M + 2) / w = 2 * N + 2 / w := by
      rw [hN]; field_simp; ring
    have h8 : 2 ≤ 2 / w := by
      rw [le_div_iff₀ hw0]; linarith
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => diam (bandValues 𝒱 h w j))
  have hsq0 : 0 ≤ ∑ j ∈ J, diam (bandValues 𝒱 h w j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : (V₀ / 2) ^ 2 ≤ (4 * M + 2) / w * ∑ j ∈ J, diam (bandValues 𝒱 h w j) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hsum 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hcard hsq0))
  rw [div_mul_eq_mul_div, le_div_iff₀ hw0] at h1
  have e : V₀ ^ 2 * c₁ / (4 * (4 * M + 2)) * a ^ γ = (V₀ / 2) ^ 2 * w / (4 * M + 2) := by
    rw [hw]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity), mul_comm (∑ j ∈ J, _)]
  exact h1

end PlanarASD
