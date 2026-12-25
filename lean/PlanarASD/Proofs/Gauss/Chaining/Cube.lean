module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PlanarASD.Proofs.Gauss.Chaining.Grid
import PlanarASD.Proofs.Gauss.Chaining.Moments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

/-! # Kolmogorov–Chentsov on the closed cube

Tool for `FieldExists`. One measurable event of full measure carries a summable bound of the dyadic
increments; the modification is the limit along rounded points there.
Adapted from an unpublished Lean project of S. Armstrong. Changes: namespace; the statement is
written in the theorem, with arbitrary universes. -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PlanarASD.Chaining

private theorem grid_step {k : ℕ} {E Ω : Type*} [MetricSpace E]
    {X : (Fin k → ℝ) → Ω → E} {r : ℝ} {ω : Ω} {N : ℕ}
    (hN : ∀ n ≥ N, ∀ a : Nearby k n,
      dist (X (gridPoint a.val.1) ω) (X (gridPoint a.val.2) ω) ≤ mesh n ^ r)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) {n : ℕ} (hn : N ≤ n) :
    dist (X (gridPoint (roundGrid n t ht)) ω)
      (X (gridPoint (roundGrid (n + 1) t ht)) ω) ≤ mesh (n + 1) ^ r := by
  let a := refineGrid (roundGrid n t ht)
  let b := roundGrid (n + 1) t ht
  have hd : dist (gridPoint a) (gridPoint b) ≤ 3 * mesh (n + 1) := by
    change dist (gridPoint (refineGrid (roundGrid n t ht)))
      (gridPoint (roundGrid (n + 1) t ht)) ≤ _
    rw [gridPoint_refineGrid]
    have h₁ := dist_roundGrid_le n t ht
    have h₂ := dist_roundGrid_le (n + 1) t ht
    have h₃ := dist_triangle (gridPoint (roundGrid n t ht)) t (gridPoint b)
    rw [dist_comm t] at h₃
    rw [mesh_succ] at h₂ ⊢
    linarith only [h₁, h₂, h₃]
  have h := hN (n + 1) (by omega) ⟨(a, b), nearby_of_dist hd⟩
  change dist (X (gridPoint (refineGrid (roundGrid n t ht))) ω)
    (X (gridPoint b) ω) ≤ _ at h
  rwa [gridPoint_refineGrid] at h

private theorem path_limit {k : ℕ} {E Ω : Type*} [MetricSpace E] [CompleteSpace E]
    {X : (Fin k → ℝ) → Ω → E} {r : ℝ} (hr : 0 < r) {ω : Ω} (hω : ω ∈ Good X r) :
    ∃ f : Cube k → E, Continuous f ∧ ∀ t : Cube k,
      Tendsto (fun n => X (gridPoint (roundGrid n t.val t.property)) ω) atTop (𝓝 (f t)) := by
  classical
  obtain ⟨N, hN⟩ := hω
  let c : ℝ := ((2 : ℝ)⁻¹) ^ r
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc₁ : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hsum : Summable (fun n : ℕ => c ^ n) := summable_geometric_of_lt_one hc hc₁
  let u (t : Cube k) (n : ℕ) := X (gridPoint (roundGrid n t.val t.property)) ω
  have hstep (t : Cube k) (n : ℕ) (hn : N ≤ n) :
      dist (u t n) (u t (n + 1)) ≤ c ^ (n + 1) := by
    rw [← mesh_rpow_eq]
    exact grid_step hN t.val t.property hn
  have hex (t : Cube k) : ∃ a : E, Tendsto (u t) atTop (𝓝 a) := by
    have hs : CauchySeq (fun n => u t (n + N)) :=
      cauchySeq_of_dist_le_of_summable (fun n => c ^ (n + N + 1))
        (fun n => by
          simpa only [Nat.succ_eq_add_one, Nat.add_right_comm n 1 N] using
            hstep t (n + N) (by omega))
        (hsum.comp_injective (fun m n h => by omega))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hs
    exact ⟨a, (tendsto_add_atTop_iff_nat N).1 ha⟩
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  have htail (t : Cube k) (n : ℕ) (hn : N ≤ n) :
      dist (u t n) (f t) ≤ c ^ n * (c / (1 - c)) := by
    have hbound := dist_le_tsum_of_dist_le_of_tendsto₀
      (f := fun m => u t (m + n)) (fun m => c ^ (m + n + 1))
      (fun m => by
        simpa only [Nat.succ_eq_add_one, Nat.add_right_comm m 1 n] using
          hstep t (m + n) (by omega))
      (hsum.comp_injective (fun m l h => by omega))
      ((tendsto_add_atTop_iff_nat n).2 (hf t))
    simp only [zero_add] at hbound
    simp_rw [pow_succ, pow_add] at hbound
    calc
      _ ≤ ∑' m : ℕ, c ^ m * c ^ n * c := hbound
      _ = _ := by
        simp only [tsum_mul_right, tsum_geometric_of_lt_one hc hc₁, div_eq_mul_inv]
        ring
  apply Metric.continuous_iff.2
  intro t ε hε
  have hlim : Tendsto (fun n : ℕ => (2 * (c / (1 - c)) + 1) * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc₁)
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (hlim.eventually (gt_mem_nhds hε)))
  obtain ⟨hnN, hsmall⟩ := hn n le_rfl
  refine ⟨mesh n, mesh_pos n, fun s hs => ?_⟩
  have hab : dist (gridPoint (roundGrid n s.val s.property))
      (gridPoint (roundGrid n t.val t.property)) ≤ 3 * mesh n := by
    have h₁ := dist_roundGrid_le n s.val s.property
    have h₂ := dist_roundGrid_le n t.val t.property
    have h₃ := dist_triangle (gridPoint (roundGrid n s.val s.property)) s.val
      (gridPoint (roundGrid n t.val t.property))
    have h₄ := dist_triangle s.val t.val (gridPoint (roundGrid n t.val t.property))
    rw [dist_comm t.val] at h₄
    change dist s.val t.val < mesh n at hs
    linarith only [h₁, h₂, h₃, h₄, hs]
  have hmid : dist (u s n) (u t n) ≤ c ^ n := by
    rw [← mesh_rpow_eq]
    exact hN n hnN ⟨(_, _), nearby_of_dist hab⟩
  have h₁ := htail s n hnN
  have h₂ := htail t n hnN
  have h₃ := dist_triangle (f s) (u s n) (f t)
  have h₄ := dist_triangle (u s n) (u t n) (f t)
  rw [dist_comm (f s) (u s n)] at h₃
  have hsε : 2 * (c ^ n * (c / (1 - c))) + c ^ n < ε := by
    simpa only [add_mul, one_mul, mul_assoc, mul_comm (c / (1 - c)) (c ^ n)] using hsmall
  linarith only [h₁, h₂, h₃, h₄, hmid, hsε]

/-- **Kolmogorov–Chentsov on the cube `[0,1]^k`.** If `E[d(X_s, X_t)^p] ≤ M ‖s - t‖^(k+q)` on
the cube with `p, q > 0`, then `X` has a measurable modification on the cube whose paths are
continuous on the cube. -/
theorem kolmogorovChentsov_cube (k : ℕ) (E : Type*) [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (Ω : Type*)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (Fin k → ℝ) → Ω → E) (hX : ∀ t, Measurable (X t)) (p q M : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0 : Fin k → ℝ) 1, ∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))) :
    ∃ Y : (Fin k → ℝ) → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ t ∈ Set.Icc (0 : Fin k → ℝ) 1, Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc (0 : Fin k → ℝ) 1) := by
  classical
  let r := q / (2 * p)
  have hr : 0 < r := div_pos hq (mul_pos (by norm_num) hp)
  let G := Good X r
  have hG : MeasurableSet G := measurableSet_good hX r
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_good hX hp hq hM h
  let f (ω : Ω) (hω : ω ∈ G) : Cube k → E := (path_limit hr hω).choose
  have hf (ω : Ω) (hω : ω ∈ G) := (path_limit hr hω).choose_spec
  let Y (t : Fin k → ℝ) (ω : Ω) :=
    if ht : t ∈ Cube k then
      if hω : ω ∈ G then f ω hω ⟨t, ht⟩ else X 0 ω
    else X 0 ω
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Cube k
    · let u (n : ℕ) := G.piecewise (X (gridPoint (roundGrid n t ht))) (X 0)
      apply measurable_of_tendsto_metrizable (f := u)
      · intro n
        exact (hX _).piecewise hG (hX 0)
      · apply tendsto_pi_nhds.2
        intro ω
        by_cases hω : ω ∈ G
        · simpa only [u, Y, dite_eq_left ht, dite_eq_left hω, piecewise_eq_of_mem G _ _ hω] using
            (hf ω hω).2 ⟨t, ht⟩
        · simpa only [u, Y, dite_eq_left ht, dite_eq_right hω,
              piecewise_eq_of_notMem G _ _ hω] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => X 0 ω) atTop (𝓝 (X 0 ω)))
    · simpa only [Y, dite_eq_right ht] using hX 0
  · intro t ht
    filter_upwards [hGae, ae_round_close hX hp hq hM h t ht] with ω hω hclose
    have hlim : Tendsto (fun n => mesh n ^ r) atTop (𝓝 0) := by
      simp_rw [mesh_rpow_eq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hr)
    have hdist : Tendsto (fun n => X (gridPoint (roundGrid n t ht)) ω) atTop (𝓝 (X t ω)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => dist_nonneg) hclose
    simpa only [Y, dite_eq_left ht, dite_eq_left hω] using
      tendsto_nhds_unique ((hf ω hω).2 ⟨t, ht⟩) hdist
  · intro ω
    rw [continuousOn_iff_continuous_domRestrict]
    by_cases hω : ω ∈ G
    · have heq : (Cube k).domRestrict (fun t => Y t ω) = f ω hω := by
        funext t
        simp only [domRestrict, Y, dite_eq_left t.property, dite_eq_left hω, Subtype.coe_eta]
      rw [heq]
      exact (hf ω hω).1
    · have heq : (Cube k).domRestrict (fun t => Y t ω) = fun _ => X 0 ω := by
        funext t
        simp only [domRestrict, Y, dite_eq_left t.property, dite_eq_right hω]
      rw [heq]
      exact continuous_const

end PlanarASD.Chaining
