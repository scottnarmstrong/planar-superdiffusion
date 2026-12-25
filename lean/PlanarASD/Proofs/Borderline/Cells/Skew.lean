module

public import PlanarASD.Statements.Borderline.Means
public import PlanarASD.Proofs.Borderline.Cells.Norm
import PlanarASD.Proofs.Borderline.Cells.Poincare
import PlanarASD.Proofs.Borderline.Cells.SkewBoundary
import PlanarASD.Proofs.Borderline.Cells.SkewIdentity
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyScaling
import PlanarASD.Proofs.PDE.Spaces.Basic

/-! # Lemma 11.2(ii)

Proof of `CellNormSkew`. After the integration by parts no derivative acts on `w`; the
integral of the product of `f ∇H` and `J∇v` is a telescoping sum over the scales, (11.7). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace BCells

variable {z : Plane} {s : ℝ}

theorem cellMean_rot (hs : 0 < s) (i : ℕ) (q : Plane → Plane) :
    ∀ᵐ x ∂volume.restrict (openSquare z s),
      cellMean z s i (fun y => rot (q y)) x = rot (cellMean z s i q x) := by
  filter_upwards [ae_mem_cell hs i] with x hx
  obtain ⟨k, hk⟩ := hx
  rw [cellMean_of_mem hs _ hk, cellMean_of_mem hs _ hk]
  exact rotIso.toLinearIsometry.integral_comp_comm q

theorem cellNorm_rot (σ : ℝ) (hs : 0 < s) (q : Plane → Plane) :
    cellNorm σ z s (fun y => rot (q y)) = cellNorm σ z s q := by
  unfold cellNorm
  congr 1
  funext i
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [cellMean_rot hs i q] with x hx
  rw [hx, norm_rot]

/-- A function with given values on the squares of `𝒟_i(B)`. -/
theorem exists_cellConst {E : Type*} [NormedAddCommGroup E] (hs : 0 < s) (i : ℕ)
    (c : (Fin 2 → Fin (3 ^ i)) → E) : ∃ G : Plane → E,
      MemLp G 2 (volume.restrict (openSquare z s)) ∧ ∀ k, ∀ x ∈ cell z s i k, G x = c k := by
  have := isFiniteMeasure_square z hs
  refine ⟨fun x => ∑ k, (cell z s i k).indicator (fun _ => c k) x, memLp_finsetSum _ fun k _ =>
    (memLp_const _).indicator (measurableSet_cell k), fun k x hx => ?_⟩
  refine (Finset.sum_eq_single k ?_ ?_).trans (indicator_of_mem hx _)
  · intro k' _ hk
    exact indicator_of_notMem (fun h => Set.disjoint_left.1 (cell_disjoint hs hk) h hx) _
  · simp

theorem norm_le_of_coord {x : Plane} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  simp only [Real.norm_eq_abs]
  nlinarith

/-- The telescoping sum (11.7): the pairing of `g`, whose distance to `Π_n g` decays
faster than the means of `r` grow. -/
theorem abs_integral_le_telescope {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) (hs : 0 < s)
    {g r : Plane → Plane} (hg : MemLp g 2 (volume.restrict (openSquare z s)))
    (hr : MemLp r 2 (volume.restrict (openSquare z s))) {D : ℝ}
    (hD : ∀ n : ℕ, sqN z s (fun x => g x - cellMean z s n g x) ≤
      D * (3 : ℝ) ^ (-((1 - σ) * n))) :
    |∫ x in openSquare z s, ⟪g x, r x⟫| ≤
      (sqN z s g + D * (6 / (1 - (3 : ℝ) ^ (2 * σ - 1)))) * cellNorm σ z s r := by
  set N := cellNorm σ z s r with hN
  have N0 : 0 ≤ N := cellNorm_nonneg _ _ _ _
  have D0 : 0 ≤ D := by have := (sqN_nonneg _ _ _).trans (hD 0); simpa using this
  set ρ : ℝ := (3 : ℝ) ^ (2 * σ - 1) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσ.2])
  let P : ℕ → Plane → Plane := fun n => cellMean z s n g
  have hP : ∀ n, MemLp (P n) 2 (volume.restrict (openSquare z s)) := fun n => memLp_cellMean hs n g
  have hc : ∀ n, IsCellConst z s n (P n) := fun n => isCellConst_cellMean hs n g
  let a : ℕ → ℝ := fun n => ∫ x in openSquare z s, ⟪P n x, r x⟫
  have hrn := fun n => sqN_cellMean_le_cellNorm hσ.1.le hs hr n
  -- one step
  have step : ∀ n, |a (n + 1) - a n| ≤ 6 * D * N * ρ ^ n := by
    intro n
    have hm := (hP (n + 1)).sub (hP n)
    have hcc : IsCellConst z s (n + 1) (fun x => P (n + 1) x - P n x) := fun k => by
      obtain ⟨c, h1⟩ := hc (n + 1) k
      obtain ⟨d, h2⟩ := (hc n).succ hs k
      exact ⟨c - d, fun x hx => by simp only [h1 x hx, h2 x hx]⟩
    have e1 : a (n + 1) - a n =
        ∫ x in openSquare z s, ⟪P (n + 1) x - P n x, cellMean z s (n + 1) r x⟫ := by
      rw [integral_inner_cellMean hs hcc hm hr]
      simp only [inner_sub_left]
      exact (integral_sub (integrable_inner (hP _) hr) (integrable_inner (hP _) hr)).symm
    have h3 : sqN z s (fun x => P (n + 1) x - P n x) ≤ 2 * D * (3 : ℝ) ^ (-((1 - σ) * n)) := by
      have e2 : (fun x => P (n + 1) x - P n x) =
          fun x => (g x - P n x) - (g x - P (n + 1) x) := by funext x; abel
      rw [e2]
      refine (sqN_sub_le (hg.sub (hP n)) (hg.sub (hP (n + 1)))).trans ?_
      have h4 : (3 : ℝ) ^ (-((1 - σ) * (n + 1 : ℕ))) ≤ (3 : ℝ) ^ (-((1 - σ) * n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith [hσ.2])
      have h5 := (hD (n + 1)).trans (mul_le_mul_of_nonneg_left h4 D0)
      have h6 := hD n
      calc _ ≤ D * (3 : ℝ) ^ (-((1 - σ) * n)) + D * (3 : ℝ) ^ (-((1 - σ) * n)) := add_le_add h6 h5
        _ = _ := by ring
    rw [e1]
    refine (abs_integral_inner_le_sqN hm (memLp_cellMean hs _ r)).trans ?_
    have e3 : (3 : ℝ) ^ (σ * (n + 1 : ℕ)) = (3 : ℝ) ^ (σ * n) * (3 : ℝ) ^ σ := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have e4 : (3 : ℝ) ^ (-((1 - σ) * n)) * (3 : ℝ) ^ (σ * n) = ρ ^ n := by
      rw [← Real.rpow_add (by norm_num), hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h7 : (3 : ℝ) ^ σ ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num)
        (show σ ≤ 1 by linarith [hσ.2])
    calc _ ≤ 2 * D * (3 : ℝ) ^ (-((1 - σ) * n)) * ((3 : ℝ) ^ (σ * (n + 1 : ℕ)) * N) :=
          mul_le_mul h3 (hrn _) (sqN_nonneg _ _ _) (by positivity)
      _ = 2 * D * N * ((3 : ℝ) ^ (-((1 - σ) * n)) * (3 : ℝ) ^ (σ * n)) * (3 : ℝ) ^ σ := by
          rw [e3]; ring
      _ ≤ 2 * D * N * ρ ^ n * 3 := by rw [e4]; gcongr
      _ = _ := by ring
  have h0 : |a 0| ≤ sqN z s g * N := by
    have e1 : a 0 = ∫ x in openSquare z s, ⟪P 0 x, cellMean z s 0 r x⟫ :=
      (integral_inner_cellMean hs (hc 0) (hP 0) hr).symm
    rw [e1]
    refine (abs_integral_inner_le_sqN (hP 0) (memLp_cellMean hs _ r)).trans ?_
    have h1 := hrn 0
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul] at h1
    exact mul_le_mul (sqN_cellMean_le hs 0 hg) h1 (sqN_nonneg _ _ _) (sqN_nonneg _ _ _)
  have hsum : ∀ n, |a n| ≤ sqN z s g * N + 6 * D * N * ∑ m ∈ Finset.range n, ρ ^ m := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := abs_add_le (a n) (a (n + 1) - a n)
      rw [add_sub_cancel] at this
      linarith [step n]
  have hb : ∀ n, |a n| ≤ (sqN z s g + D * (6 / (1 - ρ))) * N := fun n => by
    refine (hsum n).trans ?_
    have h1 : ∑ m ∈ Finset.range n, ρ ^ m ≤ 1 / (1 - ρ) := by
      rw [geom_sum_eq ρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have := pow_nonneg ρ0.le n
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc _ ≤ sqN z s g * N + 6 * D * N * (1 / (1 - ρ)) := by gcongr
      _ = _ := by ring
  -- the limit
  have hd : ∀ n, |a n - ∫ x in openSquare z s, ⟪g x, r x⟫| ≤
      D * (3 : ℝ) ^ (-((1 - σ) * n)) * sqN z s r := fun n => by
    have e1 : (∫ x in openSquare z s, ⟪g x, r x⟫) - a n =
        ∫ x in openSquare z s, ⟪g x - P n x, r x⟫ := by
      simp only [inner_sub_left]
      exact (integral_sub (integrable_inner hg hr) (integrable_inner (hP _) hr)).symm
    rw [abs_sub_comm, e1]
    exact (abs_integral_inner_le_sqN (hg.sub (hP n)) hr).trans
      (mul_le_mul_of_nonneg_right (hD n) (sqN_nonneg _ _ _))
  have ht : Tendsto (fun n : ℕ => D * (3 : ℝ) ^ (-((1 - σ) * n)) * sqN z s r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((3 : ℝ) ^ (-(1 - σ))) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσ.2]))
    have h2 := (h1.const_mul D).mul_const (sqN z s r)
    rw [mul_zero, zero_mul] at h2
    refine h2.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
  have hl : Tendsto a atTop (𝓝 (∫ x in openSquare z s, ⟪g x, r x⟫)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hd n) ht
  exact le_of_tendsto hl.abs (.of_forall hb)

end BCells

open BCells

/-- **Lemma 11.2(ii)**. -/
theorem CellNormSkew.proof : CellNormSkew.Stmt := by
  intro σ hσ
  obtain ⟨C, hC, hP⟩ := CellNormPoincare.proof σ hσ
  set ρ : ℝ := (3 : ℝ) ^ (2 * σ - 1) with hρ
  have ρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσ.2])
  have hR : 0 < 6 / (1 - ρ) := div_pos (by norm_num) (by linarith)
  refine ⟨C * (1 + 3 * (6 / (1 - ρ))), by positivity, ?_⟩
  intro z s hs w v p q hw hv H A hH hA hbd
  obtain ⟨g1, g2, g3⟩ := weight_bounds hs hH hA
  have hOo := isOpen_openSquare z s
  have hOm := hOo.measurableSet
  have hzO : z ∈ openSquare z s := fun i => by simpa using hs
  have A0 : 0 ≤ A := le_trans (by positivity) (hA z (openSquare_subset_closed z s hzO)).1
  have L0 : 0 ≤ A / s := by positivity
  have hO : ContDiffOn ℝ 1 H (openSquare z s) :=
    (hH.mono (openSquare_subset_closed z s)).of_le one_le_two
  set N := cellNorm σ z s p with hN
  have N0 : 0 ≤ N := cellNorm_nonneg _ _ _ _
  -- the mean is subtracted
  set c := ⨍ x in openSquare z s, w x with hc
  let f : Plane → ℝ := fun x => w x - c
  have := isFiniteMeasure_square z hs
  have hf : IsH1 (openSquare z s) f p := by
    have h := hw.sub (IsH1.const (U := openSquare z s) c)
    simpa using! h
  have hfN : sqN z s f ≤ C * s * N := by
    have h := hP z s hs w p hw 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h
    refine le_trans (le_of_eq ?_) h
    unfold sqN
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cell hs 0] with x hx
    obtain ⟨k, hk⟩ := hx
    rw [cellMean_of_mem hs w hk, cell_zero, Real.norm_eq_abs, sq_abs]
  -- integration by parts
  have hparts : ∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫ =
      ∫ x in openSquare z s, ⟪f x • ∇ H x, rot (q x)⟫ := by
    simp only [real_inner_smul_left]
    rcases hbd with h0 | h0
    · exact skew_parts_boundary hs hf hv hO L0 g1 h0 g3
    · obtain ⟨c₀, hc₀⟩ := (isCompact_closedSquare z s).exists_bound_of_continuousOn hH.continuousOn
      exact skew_parts_H10 hOo (isBounded_openSquare z s) hf h0 hO
        (fun x hx => hc₀ x (openSquare_subset_closed z s hx)) g1
  have hgm : AEStronglyMeasurable (∇ H) (volume.restrict (openSquare z s)) :=
    (continuousOn_gradient hOo hO).aestronglyMeasurable hOm
  have hle : ∀ᵐ x ∂volume.restrict (openSquare z s), ‖f x • ∇ H x‖ ≤ A / s * ‖f x‖ := by
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (g1 x hx) (norm_nonneg _)
  have hg : MemLp (fun x => f x • ∇ H x) 2 (volume.restrict (openSquare z s)) :=
    hf.memLp.of_le_mul (hf.memLp.aestronglyMeasurable.smul hgm) hle
  have hg0 : sqN z s (fun x => f x • ∇ H x) ≤ C * A * N := by
    refine (sqN_le_mul L0 hf.memLp hle).trans ?_
    calc A / s * sqN z s f ≤ A / s * (C * s * N) := by gcongr
      _ = _ := by field_simp
  -- approximation by functions constant on the squares
  have hD : ∀ n : ℕ, sqN z s (fun x => f x • ∇ H x - cellMean z s n (fun y => f y • ∇ H y) x) ≤
      3 * C * A * N * (3 : ℝ) ^ (-((1 - σ) * n)) := by
    intro n
    set F := cellMean z s n f with hF
    have hFm : MemLp F 2 (volume.restrict (openSquare z s)) := memLp_cellMean hs n f
    obtain ⟨G, hGm, hG⟩ := exists_cellConst (z := z) hs n
      fun k => (⨍ y in cell z s n k, f y) • ∇ H (subCentre z s (3 ^ n) k)
    refine (sqN_sub_cellMean_le hs (fun k => ⟨_, hG k⟩) hGm hg).trans ?_
    have m1 : MemLp (fun x => A / s * ‖f x - F x‖) 2 (volume.restrict (openSquare z s)) :=
      (hf.memLp.sub hFm).norm.const_mul _
    have m2 : MemLp (fun x => 2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * ‖F x‖) 2
        (volume.restrict (openSquare z s)) := hFm.norm.const_mul _
    have h3 : ((3 : ℝ) ^ n)⁻¹ ≤ (3 : ℝ) ^ (-((1 - σ) * n)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [hσ.1]
    have h1 : ∀ᵐ x ∂volume.restrict (openSquare z s), ‖f x • ∇ H x - G x‖ ≤
        1 * ‖A / s * ‖f x - F x‖ + 2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * ‖F x‖‖ := by
      filter_upwards [ae_restrict_mem hOm, ae_mem_cell hs n] with x hx hx'
      obtain ⟨k, hk⟩ := hx'
      have hpos := side_pos hs n
      have hz : subCentre z s (3 ^ n) k ∈ cell z s n k := fun i => by simpa using hpos
      have hdist : ‖x - subCentre z s (3 ^ n) k‖ ≤ s * ((3 : ℝ) ^ n)⁻¹ := by
        have h4 : ∀ i, |(x - subCentre z s (3 ^ n) k) i| ≤ s / 3 ^ n / 2 := fun i => (hk i).le
        refine (norm_le_of_coord h4).trans (le_of_eq ?_)
        rw [div_eq_mul_inv]; ring
      have hlip := g2 x hx _ (cell_subset hs k hz)
      rw [hG k x hk, ← cellMean_of_mem hs f hk, ← hF, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have e : ∀ (a b : ℝ) (u v : Plane), a • u - b • v = (a - b) • u + b • (u - v) :=
        fun a b u v => by rw [sub_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (g1 x hx) (norm_nonneg _)
      · rw [norm_smul, mul_comm]
        refine mul_le_mul_of_nonneg_right (hlip.trans ?_) (norm_nonneg _)
        calc A / s ^ 2 * ‖x - subCentre z s (3 ^ n) k‖
            ≤ A / s ^ 2 * (s * (3 : ℝ) ^ (-((1 - σ) * n))) := by
              gcongr; exact hdist.trans (by gcongr)
          _ = 1 * (A / s * (3 : ℝ) ^ (-((1 - σ) * n))) := by field_simp
          _ ≤ 2 * (A / s * (3 : ℝ) ^ (-((1 - σ) * n))) := by gcongr; norm_num
          _ = _ := by ring
    have h2 := sqN_le_mul zero_le_one (m1.add m2) h1
    have h5 := sqN_add_le m1 m2
    have h6 : sqN z s (fun x => A / s * ‖f x - F x‖) ≤ A / s * sqN z s (fun x => f x - F x) :=
      sqN_le_mul L0 (hf.memLp.sub hFm) (.of_forall fun x => by
        rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg L0])
    have h7 : sqN z s (fun x => 2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * ‖F x‖) ≤
        2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * sqN z s F :=
      sqN_le_mul (by positivity) hFm (.of_forall fun x => by
        rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have h8 : sqN z s (fun x => f x - F x) ≤ C * s * (3 : ℝ) ^ (-((1 - σ) * n)) * N := by
      have h := hP z s hs f p hf n
      refine le_trans (le_of_eq ?_) h
      simp only [sqN, Real.norm_eq_abs, sq_abs, hF]
    have h9 : sqN z s F ≤ C * s * N := (sqN_cellMean_le hs n hf.memLp).trans hfN
    rw [one_mul] at h2
    calc _ ≤ A / s * sqN z s (fun x => f x - F x) +
          2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * sqN z s F :=
              h2.trans (h5.trans (add_le_add h6 h7))
      _ ≤ A / s * (C * s * (3 : ℝ) ^ (-((1 - σ) * n)) * N) +
          2 * A / s * (3 : ℝ) ^ (-((1 - σ) * n)) * (C * s * N) := by gcongr
      _ = _ := by field_simp; ring
  have h := abs_integral_le_telescope hσ hs hg (memLp_rot hv.gradMemLp) hD
  rw [cellNorm_rot σ hs q, ← hρ] at h
  rw [hparts]
  refine h.trans ?_
  have := cellNorm_nonneg σ z s q
  calc _ ≤ (C * A * N + 3 * C * A * N * (6 / (1 - ρ))) * cellNorm σ z s q := by gcongr
    _ = _ := by ring

end PlanarASD
