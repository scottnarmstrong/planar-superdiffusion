module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import PlanarASD.Proofs.Gauss.Chaining.Grid
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dyadic chaining of a continuous function

The deterministic part of `GaussianChaining` ((4.5), proof of Lemma 4.2). If a
continuous function on the unit cube changes by at most `A ρ^n` between grid points of level `n`
that are at most three steps apart, then it changes by at most
`A ρ^n (1 + 2 ρ / (1 - ρ))` between two points at a distance of at most `mesh n`. -/

public section

open Filter Set
open scoped Topology

namespace PlanarASD.Chaining

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ} {A ρ : ℝ}

/-- One step of the chain: from the rounding of level `m` to the rounding of level `m + 1`. -/
private theorem chain_step
    (h : ∀ n, ∀ a : Nearby k n, |F (gridPoint a.val.1) - F (gridPoint a.val.2)| ≤ A * ρ ^ n)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) (m : ℕ) :
    dist (F (gridPoint (roundGrid m t ht))) (F (gridPoint (roundGrid (m + 1) t ht))) ≤
      A * ρ ^ (m + 1) := by
  set a := refineGrid (roundGrid m t ht) with ha
  set b := roundGrid (m + 1) t ht with hb
  have hd : dist (gridPoint a) (gridPoint b) ≤ 3 * mesh (m + 1) := by
    rw [ha, gridPoint_refineGrid]
    have h₁ := dist_roundGrid_le m t ht
    have h₂ := dist_roundGrid_le (m + 1) t ht
    have h₃ := dist_triangle (gridPoint (roundGrid m t ht)) t (gridPoint b)
    rw [dist_comm t] at h₃
    rw [← hb] at h₂
    rw [mesh_succ] at h₂ ⊢
    linarith only [h₁, h₂, h₃]
  have h' := h (m + 1) ⟨(a, b), nearby_of_dist hd⟩
  simp only [ha, gridPoint_refineGrid] at h'
  rwa [Real.dist_eq]

/-- The distance from the rounding of level `n` to the limit of the chain. -/
private theorem chain_tail (hF : ContinuousOn F (Cube k)) (hρ₁ : ρ < 1)
    (h : ∀ n, ∀ a : Nearby k n, |F (gridPoint a.val.1) - F (gridPoint a.val.2)| ≤ A * ρ ^ n)
    (t : Fin k → ℝ) (ht : t ∈ Cube k) (n : ℕ) :
    |F (gridPoint (roundGrid n t ht)) - F t| ≤ A * ρ ^ (n + 1) / (1 - ρ) := by
  have hmesh : Tendsto mesh atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpt : Tendsto (fun m => gridPoint (roundGrid m t ht)) atTop (𝓝[Cube k] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => gridPoint_mem _⟩
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun m => dist_roundGrid_le m t ht) hmesh)
  have hlim : Tendsto (fun m => F (gridPoint (roundGrid (m + n) t ht))) atTop (𝓝 (F t)) :=
    (tendsto_add_atTop_iff_nat (f := fun m => F (gridPoint (roundGrid m t ht))) n).2
      ((hF t ht).tendsto.comp hpt)
  have hbound := dist_le_of_le_geometric_of_tendsto₀ (f := fun m =>
      F (gridPoint (roundGrid (m + n) t ht))) ρ (A * ρ ^ (n + 1)) hρ₁ (fun m => by
    have h' := chain_step h t ht (m + n)
    rw [show m + 1 + n = m + n + 1 by ring]
    refine h'.trans_eq ?_
    ring) hlim
  rwa [zero_add, Real.dist_eq] at hbound

/-- The chaining bound at one scale. -/
theorem abs_sub_le_of_grid (hF : ContinuousOn F (Cube k)) (hρ₁ : ρ < 1)
    (h : ∀ n, ∀ a : Nearby k n, |F (gridPoint a.val.1) - F (gridPoint a.val.2)| ≤ A * ρ ^ n)
    {s t : Fin k → ℝ} (hs : s ∈ Cube k) (ht : t ∈ Cube k) {n : ℕ} (hd : dist s t ≤ mesh n) :
    |F s - F t| ≤ A * ρ ^ n * (1 + 2 * ρ / (1 - ρ)) := by
  have hnear : dist (gridPoint (roundGrid n s hs)) (gridPoint (roundGrid n t ht)) ≤
      3 * mesh n := by
    have h₁ := dist_roundGrid_le n s hs
    have h₂ := dist_roundGrid_le n t ht
    have h₃ := dist_triangle (gridPoint (roundGrid n s hs)) s (gridPoint (roundGrid n t ht))
    have h₄ := dist_triangle s t (gridPoint (roundGrid n t ht))
    rw [dist_comm t] at h₄
    linarith only [h₁, h₂, h₃, h₄, hd]
  have hmid := h n ⟨(_, _), nearby_of_dist hnear⟩
  have h₁ := chain_tail hF hρ₁ h s hs n
  have h₂ := chain_tail hF hρ₁ h t ht n
  rw [abs_sub_comm] at h₁
  have h₃ := abs_sub_le (F s) (F (gridPoint (roundGrid n s hs))) (F t)
  have h₄ := abs_sub_le (F (gridPoint (roundGrid n s hs)))
    (F (gridPoint (roundGrid n t ht))) (F t)
  have e : A * ρ ^ n * (1 + 2 * ρ / (1 - ρ)) =
      A * ρ ^ n + 2 * (A * ρ ^ (n + 1) / (1 - ρ)) := by ring
  rw [e]
  linarith only [hmid, h₁, h₂, h₃, h₄]

/-- A function with the grid bounds of ratio `ρ = 2^(-β)` is Hölder continuous of exponent `β`,
with a constant that is uniform for `β ∈ [b, 1]`. -/
theorem holder_of_grid (hF : ContinuousOn F (Cube k)) {b β : ℝ} (hb : 0 < b) (hbβ : b ≤ β)
    (hβ : β ≤ 1) (hA : 0 ≤ A)
    (h : ∀ n, ∀ a : Nearby k n,
      |F (gridPoint a.val.1) - F (gridPoint a.val.2)| ≤ A * ((2 : ℝ)⁻¹ ^ β) ^ n)
    {s t : Fin k → ℝ} (hs : s ∈ Cube k) (ht : t ∈ Cube k) :
    |F s - F t| ≤ A * (2 * (1 + 2 * ((2 : ℝ)⁻¹ ^ b) / (1 - (2 : ℝ)⁻¹ ^ b))) * dist s t ^ β := by
  have hβ0 : 0 < β := lt_of_lt_of_le hb hbβ
  set ρ := (2 : ℝ)⁻¹ ^ β with hρ
  set σ := (2 : ℝ)⁻¹ ^ b with hσ
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρσ : ρ ≤ σ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hbβ
  have hσ₁ : σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρσ hσ₁
  have hσ₀ : 0 ≤ σ := hρ₀.trans hρσ
  have hK : 0 ≤ 1 + 2 * σ / (1 - σ) :=
    add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith))
  rcases eq_or_ne s t with rfl | hst
  · rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hA (mul_nonneg (by norm_num) hK)) (Real.rpow_nonneg dist_nonneg _)
  have hd0 : 0 < dist s t := dist_pos.2 hst
  have hd1 : dist s t ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
    have h1 : (0 : ℝ) ≤ s i := hs.1 i
    have h2 : s i ≤ (1 : ℝ) := hs.2 i
    have h3 : (0 : ℝ) ≤ t i := ht.1 i
    have h4 : t i ≤ (1 : ℝ) := ht.2 i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hd0 hd1
    (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  have hpow : ρ ^ n ≤ 2 * dist s t ^ β := by
    have h1 : ρ ^ n = ((2 : ℝ)⁻¹ ^ n) ^ β := by
      rw [hρ, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm]
    have h2 : (2 : ℝ)⁻¹ ^ n ≤ 2 * dist s t := by
      rw [pow_succ] at hn1
      linarith
    rw [h1]
    refine (Real.rpow_le_rpow (by positivity) h2 hβ0.le).trans ?_
    rw [Real.mul_rpow (by norm_num) dist_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hβ).trans_eq (Real.rpow_one 2)
  refine (abs_sub_le_of_grid hF hρ₁ h hs ht (n := n) hn2).trans ?_
  have hfac : 1 + 2 * ρ / (1 - ρ) ≤ 1 + 2 * σ / (1 - σ) := by
    have h1 : 0 < 1 - σ := by linarith
    exact add_le_add le_rfl (div_le_div₀ (by linarith) (by linarith) h1 (by linarith))
  have hfac0 : 0 ≤ 1 + 2 * ρ / (1 - ρ) :=
    add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith))
  calc A * ρ ^ n * (1 + 2 * ρ / (1 - ρ))
      ≤ A * (2 * dist s t ^ β) * (1 + 2 * σ / (1 - σ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hfac hfac0
          (mul_nonneg hA (mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg _)))
    _ = _ := by ring

end PlanarASD.Chaining
