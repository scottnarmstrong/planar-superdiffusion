module

public import PlanarASD.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Geometric decay of the oscillation gives a Hölder continuous version

Tool for `InteriorHolder.Stmt` (§12.1). -/

public section

open MeasureTheory Filter Topology Set

namespace PlanarASD.Interior

/-- If around every point of the disk `B_R(x)` the function `u` is within `M τ^j` of a constant
almost everywhere in the disk of radius `δ^j R`, then `u` has a version in `B_R(x)` that is Hölder
continuous with every exponent `a` such that `τ ≤ δ^a`. -/
theorem exists_holder_version {δ τ R M a : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 < a) (hτa : τ = δ ^ a) {u : Plane → ℝ} {x : Plane}
    (h : ∀ y ∈ Metric.ball x R, ∀ j : ℕ, ∃ c : ℝ,
      ∀ᵐ z ∂volume.restrict (Metric.ball y (δ ^ j * R)), |u z - c| ≤ M * τ ^ j) :
    ∃ v : Plane → ℝ, u =ᵐ[volume.restrict (Metric.ball x R)] v ∧
      ∀ y ∈ Metric.ball x R, ∀ y' ∈ Metric.ball x R,
        |v y - v y'| ≤ 2 * (6 / (1 - τ) * τ⁻¹ * R⁻¹ ^ a) * M * dist y y' ^ a := by
  classical
  have h1τ : 0 < 1 - τ := by linarith
  choose! c hc using h
  -- two constants on overlapping disks
  have overlap {y y' : Plane} {s s' e e' k k' : ℝ}
      (hne : (Metric.ball y s ∩ Metric.ball y' s').Nonempty)
      (h1 : ∀ᵐ z ∂volume.restrict (Metric.ball y s), |u z - k| ≤ e)
      (h2 : ∀ᵐ z ∂volume.restrict (Metric.ball y' s'), |u z - k'| ≤ e') : |k - k'| ≤ e + e' := by
    set O := Metric.ball y s ∩ Metric.ball y' s'
    have hO : volume.restrict O ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact ((Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume hne).ne'
    have hN : NeBot (ae (volume.restrict O)) := ae_neBot.2 hO
    have k1 : ∀ᵐ z ∂volume.restrict O, |u z - k| ≤ e :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_left : O ⊆ _)) h1
    have k2 : ∀ᵐ z ∂volume.restrict O, |u z - k'| ≤ e' :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right : O ⊆ _)) h2
    obtain ⟨z, hz1, hz2⟩ := (Filter.Eventually.and k1 k2).exists
    calc |k - k'| = |(u z - k') - (u z - k)| := by ring_nf
      _ ≤ |u z - k'| + |u z - k| := abs_sub _ _
      _ ≤ _ := by linarith
  have hpos (j : ℕ) : 0 < δ ^ j * R := by positivity
  have step {y : Plane} (hy : y ∈ Metric.ball x R) (j : ℕ) :
      dist (c y j) (c y (j + 1)) ≤ 2 * M * τ ^ j := by
    rw [Real.dist_eq]
    refine (overlap ⟨y, Metric.mem_ball_self (hpos j), Metric.mem_ball_self (hpos (j + 1))⟩
      (hc y hy j) (hc y hy (j + 1))).trans ?_
    have : M * τ ^ (j + 1) ≤ M * τ ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.le hτ1.le (Nat.le_succ j)) hM
    linarith
  have lim (y : Plane) (hy : y ∈ Metric.ball x R) : ∃ l, Tendsto (c y) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric τ (2 * M) hτ1 (step hy))
  choose! v hv using lim
  have near {y : Plane} (hy : y ∈ Metric.ball x R) (j : ℕ) :
      |c y j - v y| ≤ 2 / (1 - τ) * (M * τ ^ j) := by
    have := dist_le_of_le_geometric_of_tendsto τ (2 * M) hτ1 (step hy) (hv y hy) j
    rw [Real.dist_eq] at this
    refine this.trans (le_of_eq ?_)
    ring
  have hB : 2 ≤ 2 / (1 - τ) := by rw [le_div_iff₀ h1τ]; linarith
  have hMj (j : ℕ) : 0 ≤ M * τ ^ j := by positivity
  -- points at distance at most `δ^j R`
  have close {y y' : Plane} (hy : y ∈ Metric.ball x R) (hy' : y' ∈ Metric.ball x R) (j : ℕ)
      (hd : dist y y' ≤ δ ^ j * R) : |v y - v y'| ≤ 6 / (1 - τ) * (M * τ ^ j) := by
    have h1 := overlap ⟨midpoint ℝ y y', by
      rw [Metric.mem_ball, dist_midpoint_left, Real.norm_of_nonneg (by norm_num)]
      linarith [hpos j], by
      rw [Metric.mem_ball, dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]
      linarith [hpos j]⟩
      (hc y hy j) (hc y' hy' j)
    have h2 := near hy j
    have h3 := near hy' j
    have h4 := mul_le_mul_of_nonneg_right hB (hMj j)
    have e : 6 / (1 - τ) * (M * τ ^ j) = 3 * (2 / (1 - τ) * (M * τ ^ j)) := by ring
    rw [e, abs_le]
    rw [abs_le] at h1 h2 h3
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨v, ?_, ?_⟩
  · -- `u = v` almost everywhere
    have small (j : ℕ) : ∀ᵐ z ∂volume.restrict (Metric.ball x R),
        |u z - v z| ≤ 9 / (1 - τ) * (M * τ ^ j) := by
      rw [ae_restrict_iff' measurableSet_ball, ae_iff]
      refine measure_null_of_locally_null _ fun y hy => ?_
      have hyB : y ∈ Metric.ball x R := by
        by_contra hcon
        exact hy fun hz => absurd hz hcon
      refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y (hpos j)), ?_⟩
      have := hc y hyB j
      rw [ae_restrict_iff' measurableSet_ball, ae_iff] at this
      refine measure_mono_null (fun z hz => ?_) this
      obtain ⟨hz1, hz2⟩ := hz
      intro hz3
      refine hz1 fun hzB => ?_
      have h1 := hz3 hz2
      have h2 := near hyB j
      have h3 := close hzB hyB j (Metric.mem_ball.1 hz2).le
      have h4 := mul_le_mul_of_nonneg_right hB (hMj j)
      have e1 : 6 / (1 - τ) * (M * τ ^ j) = 3 * (2 / (1 - τ) * (M * τ ^ j)) := by ring
      have e2 : 9 / (1 - τ) * (M * τ ^ j) = 9 / 2 * (2 / (1 - τ) * (M * τ ^ j)) := by ring
      rw [e1] at h3
      rw [e2, abs_le]
      rw [abs_le] at h1 h2 h3
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hMj j]
    filter_upwards [ae_all_iff.2 small] with z hz
    have t : Tendsto (fun j : ℕ => 9 / (1 - τ) * (M * τ ^ j)) atTop
        (𝓝 (9 / (1 - τ) * (M * 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ.le hτ1).const_mul M).const_mul _
    rw [mul_zero, mul_zero] at t
    have := ge_of_tendsto' t hz
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  · -- the Hölder estimate, first at distance less than `R`
    have near_case {y y' : Plane} (hy : y ∈ Metric.ball x R) (hy' : y' ∈ Metric.ball x R)
        (hd : dist y y' < R) :
        |v y - v y'| ≤ 6 / (1 - τ) * τ⁻¹ * R⁻¹ ^ a * M * dist y y' ^ a := by
      rcases (dist_nonneg (x := y) (y := y')).eq_or_lt with h0 | h0
      · rw [dist_eq_zero.1 h0.symm]; simp only [sub_self, abs_zero]; positivity
      -- `δ^(j+1) < d/R ≤ δ^j`
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (div_pos h0 hR)
        ((div_le_one hR).2 hd.le) hδ hδ1
      have h1 := close hy hy' j ((div_le_iff₀ hR).1 hj2)
      have h2 : τ ^ (j + 1) ≤ R⁻¹ ^ a * dist y y' ^ a := by
        rw [← Real.mul_rpow (by positivity) dist_nonneg, ← div_eq_inv_mul, hτa,
          ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, mul_comm a, Real.rpow_mul hδ.le,
          Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hj1.le ha.le
      have h3 : τ ^ j = τ⁻¹ * τ ^ (j + 1) := by field_simp; ring
      calc |v y - v y'| ≤ 6 / (1 - τ) * (M * τ ^ j) := h1
        _ = 6 / (1 - τ) * τ⁻¹ * M * τ ^ (j + 1) := by rw [h3]; ring
        _ ≤ 6 / (1 - τ) * τ⁻¹ * M * (R⁻¹ ^ a * dist y y' ^ a) := by gcongr
        _ = _ := by ring
    intro y hy y' hy'
    have hx : x ∈ Metric.ball x R := Metric.mem_ball_self hR
    have hC : 0 ≤ 6 / (1 - τ) * τ⁻¹ * R⁻¹ ^ a * M := by positivity
    rcases lt_or_ge (dist y y') R with hd | hd
    · refine (near_case hy hy' hd).trans ?_
      have : 0 ≤ 6 / (1 - τ) * τ⁻¹ * R⁻¹ ^ a * M * dist y y' ^ a := by positivity
      linarith
    · have h1 := near_case hy hx (Metric.mem_ball.1 hy)
      have h2 := near_case hx hy' (Metric.mem_ball'.1 hy')
      have k1 : dist y x ^ a ≤ dist y y' ^ a :=
        Real.rpow_le_rpow dist_nonneg ((Metric.mem_ball.1 hy).le.trans hd) ha.le
      have k2 : dist x y' ^ a ≤ dist y y' ^ a :=
        Real.rpow_le_rpow dist_nonneg ((Metric.mem_ball'.1 hy').le.trans hd) ha.le
      have h3 := mul_le_mul_of_nonneg_left k1 hC
      have h4 := mul_le_mul_of_nonneg_left k2 hC
      have h5 := abs_sub_le (v y) (v x) (v y')
      linarith

end PlanarASD.Interior
