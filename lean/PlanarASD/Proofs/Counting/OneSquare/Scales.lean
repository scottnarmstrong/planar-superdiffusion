module

public import PlanarASD.Statements.Counting.Dimension
public import PlanarASD.Proofs.Counting.OneSquare.Scale
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proof of `ManyScales` ("Many scales", proof of Proposition 7.1), from `OneScale`,
`ProductAnnuli` with `a = 1` and the lemma of Borel and Cantelli. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

namespace OneSquare

/-- `ℒ_δ(y,3^i)` depends on the increments in `{3^i ≤ |x - y| ≤ 3^{i+1}}`, proof of Proposition 7.1.
-/
theorem dependsOnInc_alignedLevel {k : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / (k + 1)) (y : Plane) (i : ℤ) :
    DependsOnInc y {x | (3 : ℝ) ^ i ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (3 : ℝ) ^ (i + (1 : ℕ))}
      (· ∈ alignedLevel k δ y ((3 : ℝ) ^ i)) := by
  intro f g hfg
  set s : ℝ := (3 : ℝ) ^ i with hs
  have hs0 : 0 < s := by positivity
  have h3s : (3 : ℝ) ^ (i + (1 : ℕ)) = 3 * s := by
    rw [zpow_add₀ (by norm_num), Nat.cast_one, zpow_one, mul_comm]
  have key : ∀ (e x : Plane) (j : Fin k), ‖e‖ = 1 → ‖x - (y + (alignNode k j * s) • e)‖ ≤ δ * s →
      s ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (3 : ℝ) ^ (i + (1 : ℕ)) := by
    intro e x j he hx
    have hpos := alignNode_pos k j
    have hlo : 1 + 1 / (k + 1) ≤ alignNode k j := by
      unfold alignNode
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hhi : alignNode k j + 1 / (k + 1) ≤ 2 := by
      have h : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
      have h2 : (((j : ℕ) : ℝ) + 1) / (k + 1) + 1 / (k + 1) ≤ 1 := by
        rw [← add_div, div_le_one (by positivity)]
        linarith
      unfold alignNode
      linarith
    have hn : ‖(alignNode k j * s) • e‖ = alignNode k j * s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    have e1 : x - y = (alignNode k j * s) • e + (x - (y + (alignNode k j * s) • e)) := by abel
    have h1 := norm_add_le ((alignNode k j * s) • e) (x - (y + (alignNode k j * s) • e))
    have h2 := norm_sub_norm_le ((alignNode k j * s) • e) (-(x - (y + (alignNode k j * s) • e)))
    rw [sub_neg_eq_add, norm_neg, ← e1, hn] at h2
    rw [← e1, hn] at h1
    have h4 : δ * s ≤ 1 / (k + 1) * s := mul_le_mul_of_nonneg_right hδ hs0.le
    have h5 := mul_le_mul_of_nonneg_right hlo hs0.le
    have h6 := mul_le_mul_of_nonneg_right hhi hs0.le
    rw [h3s]
    constructor <;> linarith
  refine propext (exists_congr fun e => exists_congr fun x => and_congr_right fun he =>
    and_congr_right fun hx => forall_congr' fun a => forall_congr' fun b => ?_)
  have ha := hfg (x a) (key e (x a) a he (hx a))
  have hb := hfg (x b) (key e (x b) b he (hx b))
  constructor <;> intro h <;> linarith

/-- The point `3^{-n} m` of the grid. -/
noncomputable def gridPt (n : ℕ) (m : Fin 2 → ℤ) : Plane :=
  ((3 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 fun i => (m i : ℝ)

/-- The indices of the grid points in `[-R,R]²`. -/
def gridBox (R n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R * 3 ^ n : ℤ)) (R * 3 ^ n : ℤ)

theorem card_gridBox_le (R n : ℕ) : ((gridBox R n).card : ℝ) ≤ ((2 * R + 1) * 3 ^ n) ^ 2 := by
  have h : (gridBox R n).card = (2 * (R * 3 ^ n) + 1) ^ 2 := by
    rw [gridBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have e : ((R : ℤ) * 3 ^ n + 1 - -(R * 3 ^ n)) = ((2 * (R * 3 ^ n) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, Int.toNat_natCast]
  rw [h, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
  push_cast
  have : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

theorem mem_gridBox {R n : ℕ} {m : Fin 2 → ℤ} (h : ‖gridPt n m‖ ≤ R) : m ∈ gridBox R n := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
  have h1 := (PiLp.norm_apply_le (gridPt n m) i).trans h
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  simp only [gridPt, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow,
    Real.norm_ofNat, Real.norm_eq_abs] at h1
  rw [inv_mul_le_iff₀ h3, mul_comm] at h1
  exact_mod_cast h1

end OneSquare

open OneSquare

/-- "Many scales", proof of Proposition 7.1. -/
theorem ManyScales.proof : ManyScales.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  set k : ℕ := ⌈1 / γ⌉₊ + 2 with hk
  have hkγ : 1 < ((k : ℝ) - 1) * γ := by
    have h1 := Nat.le_ceil (1 / γ)
    rw [div_le_iff₀ hγ.1] at h1
    have h2 : (k : ℝ) - 1 = ⌈1 / γ⌉₊ + 1 := by rw [hk]; push_cast; ring
    rw [h2, add_mul, one_mul]
    linarith [hγ.1]
  have hb : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
  obtain ⟨q, hq, hprod⟩ := ProductAnnuli.proof φ μ hφ hμ _ hb 1
  have hq0 : 0 < q := by linarith
  set ε : ℝ := ((3 : ℝ) ^ (-12 : ℤ)) ^ q with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hone⟩ := OneScale.proof φ μ hφ hμ γ hγ k hkγ ε hε0
  refine ⟨k, δ, hδ.1, by lia, fun Ω _ P _ ψ hψ => ae_all_iff.2 fun R => ?_⟩
  have hψm : Measurable ψ := by
    obtain ⟨W, -, hF⟩ := hψ
    exact hF.measurable
  set J : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) (2 * n / 3) with hJ
  set B : ℕ → (Fin 2 → ℤ) → Set Ω := fun n m =>
    ⋂ j ∈ J n, {ω | ψ ω ∈ alignedLevel k δ (gridPt n m) ((3 : ℝ) ^ j)⁻¹} with hBd
  set E : ℕ → Set Ω := fun n => ⋃ m ∈ gridBox R n, B n m with hEd
  have hB : ∀ n m, 4 ≤ n → P (B n m) ≤ ENNReal.ofReal (((3 : ℝ) ^ n)⁻¹ ^ 3) := by
    intro n m hn
    set y := gridPt n m with hy
    set J' : Finset ℤ := (J n).image fun j : ℕ => -(j : ℤ) with hJ'
    have hinj : Set.InjOn (fun j : ℕ => -(j : ℤ)) (J n) := fun a _ b _ h => by
      exact_mod_cast neg_inj.1 h
    set F : ℤ → C(Plane, ℝ) → ℝ≥0∞ := fun i =>
      (alignedLevel k δ y ((3 : ℝ) ^ i)).indicator 1 with hF
    have hclosed : ∀ i : ℤ, MeasurableSet (alignedLevel k δ y ((3 : ℝ) ^ i)) :=
      fun i => (isClosed_alignedLevel _ _ _ _).measurableSet
    have h1 := hprod γ ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩ Ω P ψ hψ y J' F
      (fun i _ => measurable_one.indicator (hclosed i)) (fun i _ f g hfg => by
        have h := dependsOnInc_alignedLevel hδ.2.le y i f g hfg
        change (alignedLevel k δ y ((3 : ℝ) ^ i)).indicator 1 f =
          (alignedLevel k δ y ((3 : ℝ) ^ i)).indicator 1 g
        have h' : f ∈ alignedLevel k δ y ((3 : ℝ) ^ i) ↔ g ∈ alignedLevel k δ y ((3 : ℝ) ^ i) :=
          Iff.of_eq h
        by_cases hf : f ∈ alignedLevel k δ y ((3 : ℝ) ^ i)
        · rw [indicator_of_mem hf, indicator_of_mem (h'.1 hf)]
          rfl
        · rw [indicator_of_notMem hf, indicator_of_notMem (mt h'.2 hf)])
    have e3 : ∀ j : ℕ, ((3 : ℝ) ^ j)⁻¹ = (3 : ℝ) ^ (-(j : ℤ)) := fun j => by
      rw [zpow_neg, zpow_natCast]
    have hBm : MeasurableSet (B n m) :=
      (J n).measurableSet_biInter fun j _ => hψm (isClosed_alignedLevel _ _ _ _).measurableSet
    have hL : ∫⁻ ω, ∏ i ∈ J', F i (ψ ω) ∂P = P (B n m) := by
      rw [← lintegral_indicator_one hBm]
      refine lintegral_congr fun ω => ?_
      rw [hJ', Finset.prod_image hinj]
      by_cases hω : ω ∈ B n m
      · rw [indicator_of_mem hω, Pi.one_apply]
        refine Finset.prod_eq_one fun j hj => ?_
        have h2 := mem_iInter₂.1 hω j hj
        change ψ ω ∈ alignedLevel k δ y ((3 : ℝ) ^ j)⁻¹ at h2
        rw [e3] at h2
        exact indicator_of_mem h2 _
      · rw [indicator_of_notMem hω]
        simp only [hBd, mem_iInter, not_forall] at hω
        obtain ⟨j, hj, hj'⟩ := hω
        refine Finset.prod_eq_zero hj (indicator_of_notMem (fun h => hj' ?_) _)
        change ψ ω ∈ alignedLevel k δ y ((3 : ℝ) ^ j)⁻¹
        rwa [e3]
    have hR : ∀ i ∈ J', (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-12 : ℤ)) := by
      intro i _
      have h2 : ∀ ω, F i (ψ ω) ^ q = (ψ ⁻¹' alignedLevel k δ y ((3 : ℝ) ^ i)).indicator 1 ω := by
        intro ω
        by_cases hω : ψ ω ∈ alignedLevel k δ y ((3 : ℝ) ^ i)
        · rw [indicator_of_mem (show ω ∈ ψ ⁻¹' alignedLevel k δ y ((3 : ℝ) ^ i) from hω),
            Pi.one_apply]
          change (indicator _ 1 (ψ ω)) ^ q = 1
          rw [indicator_of_mem hω, Pi.one_apply, ENNReal.one_rpow]
        · rw [indicator_of_notMem (show ω ∉ ψ ⁻¹' alignedLevel k δ y ((3 : ℝ) ^ i) from hω)]
          change (indicator _ 1 (ψ ω)) ^ q = 0
          rw [indicator_of_notMem hω, ENNReal.zero_rpow_of_pos hq0]
      simp_rw [h2]
      rw [lintegral_indicator_one (hψm (hclosed i))]
      have h3 := (hone Ω P ψ hψ y ((3 : ℝ) ^ i) ⟨i, rfl⟩).2
      refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg hε0.le (by positivity), hε,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    rw [hL] at h1
    refine h1.trans ((Finset.prod_le_prod hR).trans ?_)
    rw [Finset.prod_const, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : n ≤ 4 * J'.card := by
      rw [hJ', Finset.card_image_of_injOn hinj, hJ]
      simp only [Nat.card_Icc]
      lia
    have e4 : (3 : ℝ) ^ (-12 : ℤ) = ((3 : ℝ)⁻¹) ^ 12 := by norm_num
    have e5 : ((3 : ℝ) ^ n)⁻¹ ^ 3 = ((3 : ℝ)⁻¹) ^ (3 * n) := by
      rw [← inv_pow, ← pow_mul, mul_comm]
    rw [e4, e5, ← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by lia)
  set C : ℝ := (2 * R + 1) ^ 2 + 81 with hC
  have hE : ∀ n, P (E n) ≤ ENNReal.ofReal (C * (1 / 3) ^ n) := by
    intro n
    rcases lt_or_ge n 4 with hn | hn
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have h1 : (1 / 3 : ℝ) ^ 3 ≤ (1 / 3) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
      have h2 : 81 ≤ C := by
        rw [hC]
        linarith [sq_nonneg (2 * (R : ℝ) + 1)]
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity : (0 : ℝ) ≤ C)
      norm_num at h3 ⊢
      linarith
    · refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun m _ => hB n m hn).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (card_gridBox_le R n) (by positivity)).trans ?_
      have e : ((2 * (R : ℝ) + 1) * 3 ^ n) ^ 2 * ((3 : ℝ) ^ n)⁻¹ ^ 3 =
          (2 * R + 1) ^ 2 * (1 / 3) ^ n := by
        have h3 : (3 : ℝ) ^ n * (1 / 3) ^ n = 1 := by
          rw [← mul_pow]
          norm_num
        rw [one_div, inv_pow]
        field_simp
        exact h3.symm
      rw [e]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
  have hsum : ∑' n, P (E n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    have hs : Summable fun n : ℕ => C * (1 / 3 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn m hm
  have h1 : ω ∉ B n m := fun h => hn (mem_iUnion₂.2 ⟨m, mem_gridBox hm, h⟩)
  simp only [hBd, mem_iInter, not_forall] at h1
  obtain ⟨j, hj, hj'⟩ := h1
  have hj2 := Finset.mem_Icc.1 hj
  exact ⟨j, by lia, by lia, hj'⟩

end PlanarASD
