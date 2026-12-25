module

public import PlanarASD.Proofs.Gauss.Chaining.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Markov estimates and Borel–Cantelli for dyadic increments on a cube

Tool for `FieldExists` (Kolmogorov–Chentsov).
Adapted from an unpublished Lean project of S. Armstrong. Changes: namespace. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Chaining

variable {k : ℕ} {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Ω] {P : Measure Ω}
  {X : (Fin k → ℝ) → Ω → E} {p q M : ℝ}

/-- The moment bound for pairs in the closed cube. -/
abbrev MomentBound (P : Measure Ω) (X : (Fin k → ℝ) → Ω → E) (p q M : ℝ) :=
  ∀ s ∈ Cube k, ∀ t ∈ Cube k,
    ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))

/-- The good samples have all sufficiently fine grid increments below the threshold. -/
@[expose] def Good (X : (Fin k → ℝ) → Ω → E) (r : ℝ) : Set Ω :=
  {ω | ∃ N : ℕ, ∀ n ≥ N, ∀ a : Nearby k n,
    dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω) ≤ mesh n ^ r}

theorem measurableSet_good (hX : ∀ t, Measurable (X t)) (r : ℝ) :
    MeasurableSet (Good X r) := by
  classical
  unfold Good
  simp only [← Set.iUnion_ofPred, ← Set.iInter_ofPred]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  apply MeasurableSet.iInter
  intro a
  exact measurableSet_le ((hX _).dist (hX _)) measurable_const

private theorem measure_large_le (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    {s t : Fin k → ℝ} {d B : ℝ} (hd : 0 < d)
    (hB : ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal B) :
    P {ω | d < dist (X s ω) (X t ω)} ≤ ENNReal.ofReal (B / d ^ p) := by
  have hdp := Real.rpow_pos_of_pos hd p
  have hf : Measurable (fun ω => edist (X s ω) (X t ω) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp ((hX s).edist (hX t))
  rw [ENNReal.ofReal_div_of_pos hdp]
  refine (measure_mono (t := {ω | ENNReal.ofReal (d ^ p) ≤ edist (X s ω) (X t ω) ^ p}) ?_).trans
    ((meas_ge_le_lintegral_div hf.aemeasurable (by simp [hdp]) (by simp)).trans
      (mul_le_mul' hB le_rfl))
  intro ω hω
  change d < dist _ _ at hω
  rw [mem_ofPred_eq, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd.le hω.le hp.le)

theorem mesh_rpow_eq (n : ℕ) (r : ℝ) :
    mesh n ^ r = (((2 : ℝ)⁻¹) ^ r) ^ n := by
  change (((2 : ℝ)⁻¹) ^ n) ^ r = _
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm]

private theorem mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  change ((2 : ℝ)⁻¹) ^ n ≤ 1
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem cube_large_le (hX : ∀ t, Measurable (X t))
    (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M)
    {s t : Fin k → ℝ} (hs : s ∈ Cube k) (ht : t ∈ Cube k)
    (n : ℕ) (hd : dist s t ≤ 3 * mesh n) :
    P {ω | mesh n ^ (q / (2 * p)) < dist (X s ω) (X t ω)} ≤
      ENNReal.ofReal (M * 3 ^ ((k : ℝ) + q) * mesh n ^ ((k : ℝ) + q / 2)) := by
  have he : 0 ≤ (k : ℝ) + q := by positivity
  have hmesh := mesh_pos n
  refine (measure_large_le hX hp (Real.rpow_pos_of_pos hmesh _) (h s hs t ht)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    M * dist s t ^ ((k : ℝ) + q) / (mesh n ^ (q / (2 * p))) ^ p ≤
        M * (3 * mesh n) ^ ((k : ℝ) + q) / (mesh n ^ (q / (2 * p))) ^ p :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd he) hM) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hmesh.le, ← Real.rpow_mul hmesh.le,
        mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hmesh]
      have hexp : (k : ℝ) + q - q / (2 * p) * p = (k : ℝ) + q / 2 := by
        field_simp [hp.ne']
        ring
      rw [hexp, mul_assoc]

private theorem eventually_of_geometric {bad : ℕ → Set Ω} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hbad : ∀ n, P (bad n) ≤ ENNReal.ofReal (C * mesh n ^ r)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n := by
  apply ae_eventually_notMem
  have hb : ((2 : ℝ)⁻¹) ^ r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hsum : Summable (fun n => C * mesh n ^ r) := by
    simp_rw [mesh_rpow_eq]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hb).mul_left _
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbad)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg hC (Real.rpow_nonneg (mesh_pos n).le _)) hsum]
  exact ENNReal.ofReal_ne_top

theorem ae_good (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M) :
    ∀ᵐ ω ∂P, ω ∈ Good X (q / (2 * p)) := by
  classical
  let bad (n : ℕ) : Set Ω := ⋃ a : Nearby k n,
    {ω | mesh n ^ (q / (2 * p)) < dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω)}
  have hbad (n : ℕ) : P (bad n) ≤
      ENNReal.ofReal (((14 : ℝ) ^ k * (M * 3 ^ ((k : ℝ) + q))) * mesh n ^ (q / 2)) := by
    let B := M * 3 ^ ((k : ℝ) + q) * mesh n ^ ((k : ℝ) + q / 2)
    have hcard : (Fintype.card (Nearby k n) : ℝ) ≤ (14 / mesh n) ^ k := by
      have hgrid : (2 : ℝ) ^ n = 1 / mesh n := by
        simp [mesh, inv_pow]
      calc
        (Fintype.card (Nearby k n) : ℝ) ≤ ((((2 : ℕ) ^ n + 1) * 7) ^ k : ℕ) := by
          exact_mod_cast card_nearby_le k n
        _ ≤ _ := by
          push_cast
          rw [hgrid]
          have hm := mesh_pos n
          apply pow_le_pow_left₀ (by positivity)
          rw [add_mul, one_mul, div_mul_eq_mul_div]
          apply (le_div_iff₀ hm).2
          rw [add_mul, div_mul_cancel₀ _ hm.ne']
          linarith only [mesh_le_one n]
    calc
      P (bad n) ≤ ∑' a : Nearby k n,
          P {ω | mesh n ^ (q / (2 * p)) <
            dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω)} :=
        measure_iUnion_le _
      _ ≤ ∑' _ : Nearby k n, ENNReal.ofReal B :=
        ENNReal.tsum_le_tsum fun a =>
          cube_large_le hX hp hq hM h (gridPoint_mem _) (gridPoint_mem _) n (nearby_dist a)
      _ = ENNReal.ofReal ((Fintype.card (Nearby k n) : ℝ) * B) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
      _ ≤ ENNReal.ofReal ((14 / mesh n) ^ k * B) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by positivity) (Real.rpow_nonneg (mesh_pos n).le _)))
      _ = _ := by
        congr 1
        dsimp only [B]
        rw [Real.rpow_add (mesh_pos n), Real.rpow_natCast, div_pow]
        field_simp [ne_of_gt (pow_pos (mesh_pos n) k)]
  have hae := eventually_of_geometric
    (show 0 ≤ (14 : ℝ) ^ k * (M * 3 ^ ((k : ℝ) + q)) by positivity)
    (show 0 < q / 2 by positivity) hbad
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  exact ⟨N, fun n hn a => le_of_not_gt fun ha => hN n hn (mem_iUnion.2 ⟨a, ha⟩)⟩

theorem ae_round_close (hX : ∀ t, Measurable (X t)) (hp : 0 < p)
    (hq : 0 < q) (hM : 0 ≤ M) (h : MomentBound P X p q M)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, dist (X (gridPoint (roundGrid n t ht)) ω) (X t ω) ≤
      mesh n ^ (q / (2 * p)) := by
  let bad (n : ℕ) : Set Ω :=
    {ω | mesh n ^ (q / (2 * p)) < dist (X (gridPoint (roundGrid n t ht)) ω) (X t ω)}
  have hbad (n : ℕ) : P (bad n) ≤ ENNReal.ofReal
      ((M * 3 ^ ((k : ℝ) + q)) * mesh n ^ ((k : ℝ) + q / 2)) :=
    cube_large_le hX hp hq hM h (gridPoint_mem _) ht n
      ((dist_roundGrid_le n t ht).trans (by linarith only [mesh_pos n]))
  filter_upwards [eventually_of_geometric (show 0 ≤ M * 3 ^ ((k : ℝ) + q) by positivity)
    (show 0 < (k : ℝ) + q / 2 by positivity) hbad] with ω hω
  exact hω.mono fun _ hn => le_of_not_gt hn

end PlanarASD.Chaining
