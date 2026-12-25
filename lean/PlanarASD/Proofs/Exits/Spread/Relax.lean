module

public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Exits.Units
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Exits.Spread.Band
import PlanarASD.Proofs.Exits.Spread.RelaxTools
import PlanarASD.Proofs.Inverse.AssemblyMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # Fluctuations on small squares

Proof of `RelaxSquares.Stmt`, Lemma 13.2, §13.1. Here is the
probabilistic part, (13.8): Chebyshev's inequality with a large moment, and a sum over the
mesh squares of side `l ∈ [r, 1]` in the large square. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- The coordinates of a mesh square in `[-M, M]²`. -/
theorem abs_index_le {l M : ℝ} (hl : 0 < l) {k : Fin 2 → ℤ}
    (hk : meshSquare l k ⊆ closedSquare 0 (2 * M)) (i : Fin 2) : |(k i : ℝ)| ≤ M / l := by
  have h : (WithLp.toLp 2 fun a => l * (k a : ℝ) : Plane) ∈ meshSquare l k := by
    rw [mem_meshSquare]
    exact fun a => ⟨le_rfl, by simp only; nlinarith⟩
  have h1 := hk h i
  simp only [PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hl] at h1
  rw [le_div_iff₀ hl]
  linarith

/-- Chebyshev's inequality with a moment of order `q`, for one square. -/
theorem cheb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {q a b : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hb : 0 ≤ b) (h : eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal b) :
    P {ω | a ≤ X ω} ≤ ENNReal.ofReal ((b / a) ^ q) := by
  have h0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have h1 := meas_ge_le_mul_pow_eLpNorm_enorm P h0 ENNReal.ofReal_ne_top (f := X)
    (ε := ENNReal.ofReal a) (by simpa using ha) (fun h => absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hq.le] at h1
  refine (measure_mono fun ω hω => ?_).trans (h1.trans ?_)
  · exact (ENNReal.ofReal_le_ofReal hω).trans (Real.ofReal_le_enorm _)
  · rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
      hq.le]
    refine ENNReal.rpow_le_rpow ?_ hq.le
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ha]
    gcongr

/-- The number of the mesh squares, proof of Lemma 13.2: at most `9 r^{-7}`. -/
theorem card_le (m : ℕ) : (((Finset.range (m + 1)) ×ˢ (Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(27 ^ m : ℤ)) (27 ^ m))).card : ℝ) ≤ 9 * (3 : ℝ) ^ (7 * m) := by
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Fin.prod_univ_two,
    Int.card_Icc]
  have e : ((27 ^ m + 1 - -(27 ^ m) : ℤ).toNat) = 2 * 27 ^ m + 1 := by
    have : (27 ^ m + 1 - -(27 ^ m) : ℤ) = ((2 * 27 ^ m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [e]
  have h1 : m + 1 ≤ 3 ^ m := (Nat.lt_pow_self (by norm_num))
  have h2 : 1 ≤ 27 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h3 : (m + 1) * ((2 * 27 ^ m + 1) * (2 * 27 ^ m + 1)) ≤ 9 * 3 ^ (7 * m) := by
    calc _ ≤ 3 ^ m * ((3 * 27 ^ m) * (3 * 27 ^ m)) := by gcongr <;> omega
      _ = _ := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, show 7 * m = m + 3 * m + 3 * m by ring,
          pow_add, pow_add]
        ring
  exact_mod_cast h3

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **Lemma 13.2**, §13.1. -/
theorem RelaxSquares.proof_of (hB : BandMoments.Stmt) (hD : DimensionGtOne.Stmt) :
    RelaxSquares.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ξ N hξ hξ1 hN
  have hF0 : 0 ≤ max (excess γ α) 0 := le_max_right _ _
  have hFγ := max_excess_lt hγ (hD φ μ hφ hμ γ hγ α hα)
  have hσ0 : 0 < timeGap γ α := sub_pos.2 hFγ
  have hσ1 : timeGap γ α ≤ 1 := by rw [timeGap]; linarith [hγ.2]
  obtain ⟨K, hK⟩ := hB φ μ hφ hμ γ hγ α hα (ξ / 6) (by positivity)
  obtain ⟨c, hc1, hc⟩ := exists_relax_const
  set q := 6 * (N + 8) / ξ with hq
  have hq0 : 0 < q := by positivity
  set M := max (K q) 1 with hM
  have hM0 : 0 < M := by positivity
  have hc0 : 0 < c := by linarith
  refine ⟨min 1 (min (9 * M ^ q)⁻¹ (c ^ (-(3 / ξ)))), by positivity,
    fun Ω _ P _ ψ hψ r hr hr1 ν hν => ?_⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have hrM : r ≤ (9 * M ^ q)⁻¹ := hr1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrc : r ≤ c ^ (-(3 / ξ)) := hr1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : r ≤ 1 := hr1.trans (min_le_left _ _)
  have hν0 : 0 < ν := (Real.rpow_pos_of_pos hr0 γ).trans_le hν.1
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set H := unitTime γ α r with hH
  have hH0 : 0 < H := by rw [hH, unitTime]; positivity
  have hrH : H * r ^ (-timeGap γ α) = r ^ (-γ) := by
    rw [hH, unitTime, ← Real.rpow_add hr0, timeGap]; congr 1; ring
  set σ := timeGap γ α
  set θ := r ^ (-(ξ / 3)) with hθ
  have hθ1 : 1 ≤ θ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have hθ0 : 0 < θ := by linarith
  have hcθ : c ≤ θ := by
    calc c = (c ^ (-(3 / ξ))) ^ (-(ξ / 3)) := by
          rw [← Real.rpow_mul hc0.le, show -(3 / ξ) * -(ξ / 3) = 1 by field_simp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hr0 hrc (by linarith)
  -- the exponent of `r`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = ((3 : ℝ) ^ m)⁻¹ := by
    obtain ⟨n, hn⟩ := hr
    have : n ≤ 0 := by
      by_contra h
      rw [hn] at hr1
      exact absurd hr1 (not_le.2 (one_lt_zpow₀ (by norm_num) (not_le.1 h)))
    refine ⟨(-n).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv, hn]
  set I := (Finset.range (m + 1)) ×ˢ (Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(27 ^ m : ℤ)) (27 ^ m)) with hI
  let side : ℕ → ℝ := fun j => ((3 : ℝ) ^ j)⁻¹
  have hs0 : ∀ j, 0 < side j := fun j => by positivity
  let bad : ℕ × (Fin 2 → ℤ) → Set Ω := fun i =>
    {ω | θ * (H * side i.1 ^ (-σ)) ≤
      coarseNorm (openSquare (meshCentre (side i.1) i.2) (side i.1)) ν (ψ ω)}
  have hbadm : ∀ i, MeasurableSet (bad i) := fun i => measurableSet_le measurable_const
    (InverseAsm.measurable_coarseNorm InverseContinuous.proof hψm _ (hs0 _) hν0)
  have hbad : ∀ i, P (bad i) ≤ ENNReal.ofReal (M ^ q * r ^ (N + 8)) := by
    intro i
    have hsi := hs0 i.1
    have h1 := hK Ω P ψ hψ r hr hr1 ν hν q hq0 (meshCentre (side i.1) i.2) (side i.1)
      ⟨-i.1, by simp [side]⟩ (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have h2 : eLpNorm (fun ω => coarseNorm (openSquare (meshCentre (side i.1) i.2) (side i.1)) ν
        (ψ ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (M * (r ^ (-(ξ / 6)) * H) * side i.1 ^ (-σ)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_max_left _ _
    refine (cheb hq0 (by positivity) (by positivity) h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : M * (r ^ (-(ξ / 6)) * H) * side i.1 ^ (-σ) / (θ * (H * side i.1 ^ (-σ))) =
        M * r ^ (ξ / 6) := by
      have : r ^ (-(ξ / 6)) = θ * r ^ (ξ / 6) := by
        rw [hθ, ← Real.rpow_add hr0]; congr 1; ring
      rw [this]
      have : side i.1 ^ (-σ) ≠ 0 := by positivity
      field_simp
    rw [e1, Real.mul_rpow hM0.le (by positivity), ← Real.rpow_mul hr0.le,
      show ξ / 6 * q = N + 8 by rw [hq]; field_simp]
  refine ⟨⋃ i ∈ I, bad i, Finset.measurableSet_biUnion _ fun i _ => hbadm i, ?_, fun ω hω => ?_⟩
  · refine (measure_biUnion_finset_le I bad).trans ((Finset.sum_le_sum fun i _ => hbad i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e7 : (3 : ℝ) ^ (7 * m) * r ^ (7 : ℕ) = 1 := by
      rw [hm, inv_pow, ← pow_mul, mul_comm m 7]
      exact mul_inv_cancel₀ (by positivity)
    have e8 : r ^ (N + 8) = r ^ N * r * r ^ (7 : ℕ) := by
      rw [Real.rpow_add hr0, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc (I.card : ℝ) * (M ^ q * r ^ (N + 8)) ≤
          9 * (3 : ℝ) ^ (7 * m) * (M ^ q * r ^ (N + 8)) := by gcongr; exact card_le m
      _ = 9 * M ^ q * r * r ^ N * ((3 : ℝ) ^ (7 * m) * r ^ (7 : ℕ)) := by rw [e8]; ring
      _ = 9 * M ^ q * r * r ^ N := by rw [e7, mul_one]
      _ ≤ 9 * M ^ q * (9 * M ^ q)⁻¹ * r ^ N := by gcongr
      _ = r ^ N := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  -- (13.8) outside the exceptional event
  refine hc γ α ξ r ν (ψ ω) hr0 hν0 hσ1 hcθ (ψ ω).continuous fun l k hl hl1 hk => ?_
  change _ ≤ θ * min (r ^ (-γ)) (H * l ^ (-σ))
  have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  rcases lt_or_ge l r with hlr | hlr
  · have h1 : r ^ (-γ) ≤ H * l ^ (-σ) := by
      rw [← hrH]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hl0 hlr.le (by linarith)) hH0.le
    rw [min_eq_left h1]
    calc _ ≤ ν⁻¹ := (CoarseNormBounds.proof _ l ν hl0 hν0 (ψ ω)
          (ψ ω).continuous.continuousOn).2.1
      _ ≤ r ^ (-γ) := by
          rw [Real.rpow_neg hr0.le]; exact inv_anti₀ (by positivity) hν.1
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hθ1
  · have h1 : H * l ^ (-σ) ≤ r ^ (-γ) := by
      rw [← hrH]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr0 hlr (by linarith)) hH0.le
    rw [min_eq_right h1]
    obtain ⟨n, hn⟩ := hl
    have hn0 : n ≤ 0 := by
      by_contra h
      rw [hn] at hl1
      exact absurd hl1 (not_le.2 (one_lt_zpow₀ (by norm_num) (not_le.1 h)))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -j := ⟨(-n).toNat, by omega⟩
    have hlj : l = side j := by rw [hn, zpow_neg, zpow_natCast]
    have hjm : j ≤ m := by
      rw [hlj, hm] at hlr
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
        ((inv_le_inv₀ (by positivity) (by positivity)).1 hlr)
    have hkI : (j, k) ∈ I := by
      rw [hI, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
      refine ⟨by simp only; omega, fun i => ?_⟩
      have h2 := abs_index_le hl0 hk i
      have h3 : (r ^ 2)⁻¹ / l ≤ 27 ^ m := by
        calc (r ^ 2)⁻¹ / l ≤ (r ^ 2)⁻¹ / r := by gcongr
          _ = ((3 : ℝ) ^ 3) ^ m := by
            rw [hm, ← pow_mul, mul_comm 3 m, pow_mul]; field_simp
          _ = _ := by norm_num
      have h4 : |k i| ≤ 27 ^ m := by exact_mod_cast h2.trans h3
      exact Finset.mem_Icc.2 (abs_le.1 h4)
    have h5 : ω ∉ bad (j, k) := fun h => hω (mem_iUnion₂.2 ⟨_, hkI, h⟩)
    rw [hlj]
    exact (not_le.1 h5).le

end PlanarASD
