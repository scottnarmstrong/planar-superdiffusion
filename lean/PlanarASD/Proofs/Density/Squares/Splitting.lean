module

public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Defs.Shells
public import PlanarASD.Proofs.Gauss.Kernels.NoiseInt
import PlanarASD.Statements.Field.Shells
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.Shells.ShellSmooth
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Gauss.Kernels.LongShells
import PlanarASD.Proofs.Gauss.Kernels.HolderTail
import PlanarASD.Proofs.Gauss.Kernels.HolderMoment
import Mathlib.Topology.ContinuousMap.Compact

/-! `LocalSplitting.Stmt`, Lemma 12.5 and §12.2: the splitting of
the stream in a square of side one into the short shells and a smooth part, with all moments of the
constant. The supremum of the short part on a small square is that of one field on the unit disk,
by the scaling of the shells. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Gradient

namespace PlanarASD

open Kernels

namespace Squares

/-- A point of a square lies in one of the `N²` closed subsquares. -/
theorem exists_mem_subsquare {z x : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    (hx : x ∈ closedSquare z l) :
    ∃ k : Fin 2 → Fin N, x ∈ closedSquare (subCentre z l N k) (l / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ i : Fin 2, ∃ a : Fin N, |x i - (z i - l / 2 + l / N * ((a : ℝ) + 1 / 2))| ≤
      l / N / 2 := by
    intro i
    have h := abs_le.1 (hx i)
    set t : ℝ := (x i - (z i - l / 2)) / (l / N) with ht
    have hs : (0 : ℝ) < l / N := div_pos hl hN'
    have ht0 : 0 ≤ t := div_nonneg (by linarith [h.1]) hs.le
    have htN : t ≤ N := by
      rw [ht, div_le_iff₀ hs, mul_div_cancel₀ _ hN'.ne']
      linarith [h.2]
    have hxt : x i = z i - l / 2 + l / N * t := by
      rw [ht, mul_div_cancel₀ _ hs.ne']; ring
    obtain ⟨a, haN, ha1, ha2⟩ : ∃ a : ℕ, a < N ∧ (a : ℝ) ≤ t ∧ t ≤ a + 1 := by
      by_cases hc : ⌊t⌋₊ < N
      · exact ⟨_, hc, Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
      · have h1 : (N : ℝ) ≤ t := (Nat.cast_le.2 (not_lt.1 hc)).trans (Nat.floor_le ht0)
        have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN.ne'), Nat.cast_one]
        exact ⟨N - 1, by omega, by rw [h2]; linarith, by rw [h2]; linarith⟩
    refine ⟨⟨a, haN⟩, abs_le.2 ?_⟩
    have e : x i - (z i - l / 2 + l / N * ((a : ℝ) + 1 / 2)) = l / N * (t - a - 1 / 2) := by
      rw [hxt]; ring
    change -(l / N / 2) ≤ x i - (z i - l / 2 + l / N * ((a : ℝ) + 1 / 2)) ∧
      x i - (z i - l / 2 + l / N * ((a : ℝ) + 1 / 2)) ≤ l / N / 2
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (show -(1 / 2) ≤ t - a - 1 / 2 by linarith) hs.le
    have h2 := mul_le_mul_of_nonneg_left (show t - a - 1 / 2 ≤ 1 / 2 by linarith) hs.le
    constructor <;> linarith
  choose k hk using key
  exact ⟨k, fun i => hk i⟩

/-- A closed square of side `r` lies in the disk of radius `r` about its centre. -/
theorem norm_sub_le_of_mem_closedSquare {c x : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ closedSquare c r) : ‖x - c‖ ≤ r := by
  have h : ∀ i, (x - c) i ^ 2 ≤ (r / 2) ^ 2 := fun i => by
    have h1 := hx i
    rw [PiLp.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2 : ‖x - c‖ ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [h 0, h 1]
  exact abs_le_of_sq_le_sq' h2 hr |>.2

/-- A variable under the sum of `p`-th powers with geometric weights. -/
theorem le_of_weighted {S : ℝ≥0∞} (hS : S ≠ ∞) {a ζ : ℝ} (ha : 0 ≤ a) {p n : ℕ} (hp : 0 < p)
    (h : ENNReal.ofReal a ^ p * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) ≤ S) :
    a ≤ max 1 (S.toReal ^ (p : ℝ)⁻¹) * (3 : ℝ) ^ (n * ζ) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (n * ζ) := by positivity
  have e : (3 : ℝ) ^ (-(n * ζ * p)) = (((3 : ℝ) ^ (n * ζ))⁻¹) ^ p := by
    rw [Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (n * ζ)),
      ← Real.rpow_mul (by norm_num)]
  rw [e, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity), ← mul_pow] at h
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hS).1 h
  have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 (Nat.cast_nonneg p))
  rw [Real.pow_rpow_inv_natCast (by positivity) hp.ne'] at h2
  rw [← div_le_iff₀ h3, div_eq_mul_inv]
  exact h2.trans (le_max_right _ _)

/-- The moment of a series over the levels, `9 ^ n` terms at the level `n`. -/
theorem lintegral_levels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ C : ℝ} {p : ℕ}
    (hpζ : 3 ≤ ζ * p) (hC : 0 ≤ C) (x : (n : ℕ) → (Fin 2 → Fin (3 ^ n)) → Ω → ℝ≥0∞)
    (hx : ∀ n k, Measurable (x n k)) (h : ∀ n k, ∫⁻ ω, x n k ω ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ∑' n : ℕ, ∑ k, x n k ω * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) ∂P ≤
      ENNReal.ofReal (C * (3 / 2)) := by
  have hm : ∀ n : ℕ, Measurable fun ω =>
      ∑ k, x n k ω * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) := fun n =>
    Finset.measurable_sum _ fun k _ => (hx n k).mul_const _
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  have hlevel : ∀ n : ℕ, ∫⁻ ω, ∑ k, x n k ω * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) ∂P ≤
      ENNReal.ofReal (C * (1 / 3) ^ n) := by
    intro n
    rw [lintegral_finsetSum (f := fun k ω => x n k ω * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))))
      _ fun k _ => (hx n k).mul_const _]
    have h1 : ∀ k : Fin 2 → Fin (3 ^ n),
        ∫⁻ ω, x n k ω * ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) ∂P ≤
          ENNReal.ofReal (C * ((3 : ℝ) ^ (3 * n))⁻¹) := fun k => by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC]
      refine mul_le_mul' (h n k) (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.rpow_natCast 3 (3 * n), ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left hpζ (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      linarith
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    have hcard : ((Finset.univ : Finset (Fin 2 → Fin (3 ^ n))).card : ℝ) = (3 : ℝ) ^ (2 * n) := by
      simp [pow_mul']
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show 3 * n = 2 * n + n by ring, pow_add, one_div, inv_pow]
    field_simp
  refine (ENNReal.tsum_le_tsum hlevel).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (by positivity))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C), tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Two variables with the integral of the same kernel agree almost surely. -/
theorem noiseInt_unique {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : NoiseSpace μ → Ω → ℝ} {f : NoisePoint → ℝ} {Y Y' : Ω → ℝ} (h : NoiseInt W P f Y)
    (h' : NoiseInt W P f Y') : Y =ᵐ[P] Y' := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  have e : g = g' := Lp.ext (h1.trans h1'.symm)
  exact h2.trans (e ▸ h2'.symm)

/-- The shells split `ψ` into the long ones, finitely many between, and the short ones. -/
theorem streamKernel_split (γ : ℝ) (φ : Plane → ℝ) (j : ℕ) (x : Plane) (p : NoisePoint) :
    streamKernel γ φ x p - (partKernel (shells (Iic (-(j : ℤ)))) (shellKernel γ φ) x p -
          partKernel (shells (Iic (-(j : ℤ)))) (shellKernel γ φ) 0 p) -
        ∑ i : Fin j, (partKernel (shells {-(i : ℤ)}) (shellKernel γ φ) x p -
          partKernel (shells {-(i : ℤ)}) (shellKernel γ φ) 0 p) =
      partKernel (shells (Ioi 0)) (streamKernel γ φ) x p := by
  have hm : ∀ J : Set ℤ, p ∈ shells J ↔ p.1 ∈ J := fun _ => Iff.rfl
  set d := shellKernel γ φ x p - shellKernel γ φ 0 p with hd
  have e1 : streamKernel γ φ x p = d := rfl
  have e2 : ∀ J : Set ℤ, partKernel (shells J) (shellKernel γ φ) x p -
      partKernel (shells J) (shellKernel γ φ) 0 p = (shells J).indicator (fun _ => d) p := by
    intro J
    by_cases h : p ∈ shells J
    · simp only [partKernel, indicator_of_mem h, hd]
    · simp only [partKernel, indicator_of_notMem h, sub_self]
  have e3 : partKernel (shells (Ioi 0)) (streamKernel γ φ) x p =
      (shells (Ioi 0)).indicator (fun _ => d) p := by
    by_cases h : p ∈ shells (Ioi 0)
    · simp only [partKernel, indicator_of_mem h, e1]
    · simp only [partKernel, indicator_of_notMem h]
  simp only [e1, e2, e3]
  rcases lt_or_ge 0 p.1 with h0 | h0
  · rw [indicator_of_notMem (by rw [hm, mem_Iic]; omega), Finset.sum_eq_zero, sub_zero, sub_zero,
      indicator_of_mem (by rw [hm]; exact h0)]
    intro i _
    exact indicator_of_notMem (by rw [hm, mem_singleton_iff]; omega) _
  rw [indicator_of_notMem (s := shells (Ioi 0)) (by rw [hm, mem_Ioi]; omega)]
  rcases le_or_gt p.1 (-(j : ℤ)) with h1 | h1
  · rw [indicator_of_mem (by rw [hm]; exact h1), Finset.sum_eq_zero, sub_zero, sub_self]
    intro i _
    have := i.2
    exact indicator_of_notMem (by rw [hm, mem_singleton_iff]; omega) _
  · rw [indicator_of_notMem (by rw [hm, mem_Iic]; omega), sub_zero]
    have hi : (-p.1).toNat < j := by omega
    rw [Finset.sum_eq_single ⟨_, hi⟩, indicator_of_mem, sub_self]
    · rw [hm, mem_singleton_iff]; simp only; omega
    · intro i _ hne
      refine indicator_of_notMem ?_ _
      rw [hm, mem_singleton_iff]
      intro h
      exact hne (Fin.ext (by simp only; omega))
    · simp

theorem sum_geom_le {r : ℝ} (hr : 1 < r) (j : ℕ) :
    1 + ∑ i ∈ Finset.range j, r ^ i ≤ (1 + (r - 1)⁻¹) * r ^ j := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr.le
  rw [geom_sum_eq hr.ne', add_mul, one_mul, inv_mul_eq_div]
  exact add_le_add h2 (div_le_div_of_nonneg_right (by linarith) h1.le)

end Squares

open Squares

/-- **The splitting of the stream**, Lemma 12.5, §12.2. -/
theorem LocalSplitting.proof : LocalSplitting.Stmt := by
  intro φ μ _ hφ hμ γ hγ q hq
  set ζ := localGap γ with hζ
  have hb0 : 0 < min γ (1 - γ) / 2 := by
    have : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
    positivity
  set b := min γ (1 - γ) / 2 with hb
  have h2b : 2 * b ≤ γ ∧ 2 * b ≤ 1 - γ := by
    constructor
    · have := min_le_left γ (1 - γ); linarith
    · have := min_le_right γ (1 - γ); linarith
  have hζ0 : 0 < ζ := by
    rw [hζ, localGap]
    have : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
    positivity
  have hγb : γ ∈ Icc b (1 - b) := ⟨by linarith [h2b.1], by linarith [h2b.2]⟩
  obtain ⟨p, hp⟩ := exists_nat_ge (max q (3 / ζ))
  have hqp : q ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := by exact_mod_cast hq.trans_le hqp
  have hpζ : 3 ≤ ζ * p := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right q (3 / ζ)).trans hp) hζ0.le
    rwa [mul_div_cancel₀ _ hζ0.ne'] at h
  obtain ⟨cH, CH, hcH, hH⟩ := FieldHolderTail.proof φ μ hφ hμ b hb0
  obtain ⟨CL, hL⟩ := LongShells.proof φ μ hφ hμ b hb0 1 p 0 1
  obtain ⟨CS, hS⟩ := ShellSmooth.proof φ μ hφ hμ b hb0 1 p
  set C0 : ℝ := (1 + p.factorial / cH ^ p) * max CH 0 with hC0
  have hC00 : 0 ≤ C0 := mul_nonneg (by positivity) (le_max_right _ _)
  set r : ℝ := (3 : ℝ) ^ (1 - γ + ζ) with hr
  have hr1 : 1 < r := by
    refine Real.one_lt_rpow (by norm_num) ?_
    linarith [hγ.2]
  set G : ℝ := 1 + (r - 1)⁻¹ with hG
  have hG1 : 1 ≤ G := le_add_of_nonneg_right (inv_nonneg.2 (by linarith))
  have hG0 : 0 < G := by linarith
  set Ct : ℝ := 1 + max CL 0 + max CS 0 * (3 / 2) + C0 * (3 / 2) with hCt
  have hCt0 : 0 < Ct := by
    have h1 : 0 ≤ max CL 0 := le_max_right _ _
    have h2 : 0 ≤ max CS 0 := le_max_right _ _
    rw [hCt]; positivity
  refine ⟨G ^ q * Ct, mul_pos (Real.rpow_pos_of_pos hG0 _) hCt0, fun Ω _ P _ ψ hψ => ?_⟩
  obtain ⟨W, hW, hψ⟩ := hψ
  have field := PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ
  have hZ := (field _ (measurableSet_shells (Ioi 0))).1
  have hY : ∀ j : ℕ, ∃ Y : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (shells (Iic (-(j : ℤ)))) (shellKernel γ φ)) W P Y := fun j =>
    (field _ (measurableSet_shells _)).2.2 _ subset_rfl
  have hX : ∀ i : ℕ, ∃ X : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (shells {-(i : ℤ)}) (shellKernel γ φ)) W P X := fun i =>
    (field _ (measurableSet_shells _)).2.2 (-(i : ℤ)) fun p hp => (le_of_eq hp : p.1 ≤ -(i : ℤ))
  obtain ⟨Z, hZ⟩ := hZ
  choose Y hY using hY
  choose X hX using hX
  refine ⟨Y, fun z => ?_⟩
  -- the long shells
  have hLZ := hL γ hγb Ω P W hW 0 Z (by simp) hZ
  obtain ⟨hZd, hLZ⟩ := hLZ
  obtain ⟨NZ, hNZm, hNZ, hNZq⟩ := hLZ z
  -- the shells between
  have hSX := fun i : ℕ => hS γ hγb Ω P W hW (-(i : ℤ)) (X i) (hX i)
  have hXd : ∀ i : ℕ, ∀ᵐ ω ∂P, ContDiff ℝ (1 : ℕ) (X i ω) := fun i => (hSX i).1
  have hNX : ∀ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)), ∃ N : Ω → ℝ, Measurable N ∧
      (∀ᵐ ω ∂P, ∀ j ≤ 1,
        ∀ x ∈ Metric.closedBall (subCentre z 1 (3 ^ i) k) ((3 : ℝ) ^ (-(i : ℤ))),
          ‖iteratedFDeriv ℝ j (X i ω) x‖ ≤ N ω * (3 : ℝ) ^ ((γ - j) * ((-(i : ℤ) : ℤ) : ℝ))) ∧
      ∫⁻ ω, ‖N ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal CS := fun i k => (hSX i).2 (subCentre z 1 (3 ^ i) k)
  choose NX hNXm hNX hNXq using hNX
  -- the short shells, seen at the unit scale
  set B : Set Plane := Metric.closedBall 0 1 with hB
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set Φ : C(Plane, ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal ‖f.restrict B‖ ^ p with hΦ
  have hΦm : Measurable Φ :=
    ((ContinuousMap.continuous_restrict B).norm.measurable.ennreal_ofReal).pow_const p
  set g : (j : ℕ) → (Fin 2 → Fin (3 ^ j)) → C(Plane, Plane) := fun j k =>
    ⟨fun x => subCentre z 1 (3 ^ j) k + (3 : ℝ) ^ (-(j : ℤ)) • x, by fun_prop⟩ with hg
  set U : (j : ℕ) → (Fin 2 → Fin (3 ^ j)) → Ω → C(Plane, ℝ) := fun j k ω =>
    (3 : ℝ) ^ (-(γ * ((-(j : ℤ) : ℤ) : ℝ))) • (Y j ω).comp (g j k) with hU
  have hUm : ∀ j k, Measurable (U j k) := by
    intro j k
    have h := (ContinuousMap.continuous_precomp (Z := ℝ) (g j k)).measurable.comp (hY j).measurable
    exact Measurable.const_smul h ((3 : ℝ) ^ (-(γ * ((-(j : ℤ) : ℤ) : ℝ))))
  have h0 : ∫⁻ ω, Φ (Y 0 ω) ∂P ≤ ENNReal.ofReal C0 := by
    have e : partKernel (shells (Iic (-((0 : ℕ) : ℤ)))) (shellKernel γ φ) =
        partKernel (shells (Iic 0)) (tildeKernel γ φ) := by
      funext x pt
      rw [Nat.cast_zero, neg_zero]
      by_cases h : pt ∈ shells (Iic 0)
      · have h' : ¬ 0 < pt.1 := not_lt.2 h
        simp only [partKernel, indicator_of_mem h, tildeKernel, ite_eq_right h', sub_zero]
      · simp only [partKernel, indicator_of_notMem h]
    obtain ⟨N, hNm, hN, hNq⟩ := hH b γ le_rfl (by linarith [h2b.1]) (by linarith [h2b.2])
      (tildeKernel γ φ) (by simp) (shells (Iic 0)) (measurableSet_shells _) Ω P W (Y 0) hW
      (e ▸ hY 0)
    have h1 : ∀ᵐ ω ∂P, Φ (Y 0 ω) ≤
        ENNReal.ofReal (1 + p.factorial / cH ^ p) * ENNReal.ofReal (Real.exp (cH * N ω ^ 2)) := by
      filter_upwards [hN] with ω hω
      have hN0 : 0 ≤ N ω := (abs_nonneg _).trans
        (hω 0 (Metric.mem_closedBall_self zero_le_one)
          0 (Metric.mem_closedBall_self zero_le_one)).1
      have h2 : ‖(Y 0 ω).restrict B‖ ≤ N ω :=
        (ContinuousMap.norm_le _ hN0).2 fun x => (hω x.1 x.2 x.1 x.2).1
      simp only [hΦ]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ (norm_nonneg _) h2 p).trans (pow_le_exp_sq hcH p (N ω)))
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hC0,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hNq.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  have hUq : ∀ j k, ∫⁻ ω, Φ (U j k ω) ∂P ≤ ENNReal.ofReal C0 := by
    intro j k
    have e : {i : ℤ | i + -(j : ℤ) ∈ Iic (-(j : ℤ))} = Iic (-((0 : ℕ) : ℤ)) := by
      ext i
      simp only [mem_ofPred_eq, mem_Iic, Nat.cast_zero, neg_zero]
      omega
    have h := ShellsLaw.proof φ μ hφ hμ γ Ω Ω P P W W hW hW (Iic (-(j : ℤ))) (-(j : ℤ))
      (subCentre z 1 (3 ^ j) k) (Y j) (Y 0) (hY j) (e ▸ hY 0)
    rw [← lintegral_map hΦm (hUm j k)]
    change ∫⁻ f, Φ f ∂(P.map (U j k)) ≤ _
    rw [show P.map (U j k) = P.map (Y 0) from h, lintegral_map hΦm (hY 0).measurable]
    exact h0
  -- one variable above all of them
  set w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((3 : ℝ) ^ (-(n * ζ * p))) with hw
  set SX : Ω → ℝ≥0∞ := fun ω => ∑' i : ℕ, ∑ k, ‖NX i k ω‖ₑ ^ p * w i with hSXd
  set SU : Ω → ℝ≥0∞ := fun ω => ∑' j : ℕ, ∑ k, Φ (U j k ω) * w j with hSU
  set S : Ω → ℝ≥0∞ := fun ω => 1 + ‖NZ ω‖ₑ ^ p + SX ω + SU ω with hSd
  have hNXm' : ∀ i k, Measurable fun ω => ‖NX i k ω‖ₑ ^ p := fun i k =>
    (hNXm i k).enorm.pow_const p
  have hUm' : ∀ j k, Measurable fun ω => Φ (U j k ω) := fun j k => hΦm.comp (hUm j k)
  have hSXm : Measurable SX := Measurable.tsum fun i =>
    Finset.measurable_sum _ fun k _ => (hNXm' i k).mul_const _
  have hSUm : Measurable SU := Measurable.tsum fun j =>
    Finset.measurable_sum _ fun k _ => (hUm' j k).mul_const _
  have hNZm' : Measurable fun ω => ‖NZ ω‖ₑ ^ p := hNZm.enorm.pow_const p
  have hSm : Measurable S := ((measurable_const.add hNZm').add hSXm).add hSUm
  have hSq : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal Ct := by
    have h1 : ∫⁻ ω, ‖NZ ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (max CL 0) := by
      refine hNZq.trans (ENNReal.ofReal_le_ofReal ?_)
      simp
    have h2 : ∫⁻ ω, SX ω ∂P ≤ ENNReal.ofReal (max CS 0 * (3 / 2)) :=
      lintegral_levels hpζ (le_max_right _ _) _ hNXm' fun i k =>
        (hNXq i k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h3 : ∫⁻ ω, SU ω ∂P ≤ ENNReal.ofReal (C0 * (3 / 2)) :=
      lintegral_levels hpζ hC00 _ hUm' hUq
    have h4 : 0 ≤ max CL 0 := le_max_right _ _
    have h5 : 0 ≤ max CS 0 := le_max_right _ _
    rw [show (fun ω => S ω) = fun ω => 1 + ‖NZ ω‖ₑ ^ p + SX ω + SU ω from rfl,
      lintegral_add_right _ hSUm, lintegral_add_right _ hSXm, lintegral_add_right _ hNZm',
      lintegral_const, measure_univ, mul_one, hCt, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add zero_le_one h4, ENNReal.ofReal_one]
    exact add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3
  set R : Ω → ℝ := fun ω => max 1 ((S ω).toReal ^ (p : ℝ)⁻¹) with hR
  have hR1 : ∀ ω, 1 ≤ R ω := fun ω => le_max_left _ _
  have hRm : Measurable R := measurable_const.max (hSm.ennreal_toReal.pow_const _)
  refine ⟨fun ω => G * R ω, hRm.const_mul _, fun ω => one_le_mul_of_one_le_of_one_le hG1 (hR1 ω),
    ?_, ?_⟩
  swap
  · have h1 : ∀ ω, ENNReal.ofReal ((G * R ω) ^ q) ≤ ENNReal.ofReal (G ^ q) * S ω := by
      intro ω
      have hR0 : 0 ≤ R ω := zero_le_one.trans (hR1 ω)
      rw [Real.mul_rpow hG0.le hR0, ENNReal.ofReal_mul (Real.rpow_nonneg hG0.le _)]
      refine mul_le_mul_right ?_ _
      have hS1 : 1 ≤ S ω := le_add_right (le_add_right (le_add_right le_rfl))
      rcases eq_or_ne (S ω) ∞ with h | h
      · rw [h]; exact le_top
      have hs1 : 1 ≤ (S ω).toReal := by
        have := ENNReal.toReal_mono h hS1
        rwa [ENNReal.toReal_one] at this
      have e : R ω = (S ω).toReal ^ (p : ℝ)⁻¹ :=
        max_eq_right (Real.one_le_rpow hs1 (inv_nonneg.2 (Nat.cast_nonneg p)))
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [e, ← Real.rpow_mul (zero_le_one.trans hs1)]
      refine (Real.rpow_le_rpow_of_exponent_le hs1 ?_).trans_eq (Real.rpow_one _)
      rw [inv_mul_le_one₀ (by exact_mod_cast hp0)]
      exact hqp
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (Real.rpow_nonneg hG0.le _)]
    exact mul_le_mul_right hSq _
  -- the bounds
  have hSf : ∀ᵐ ω ∂P, S ω < ∞ :=
    ae_lt_top hSm (hSq.trans_lt ENNReal.ofReal_lt_top).ne
  have hsplit : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ x, ψ ω x - Y j ω x =
      Z ω x + ∑ i : Fin j, (X i ω x - X i ω 0) - Y j ω 0 := by
    intro j
    have h1 : ∀ x : Plane, ∀ᵐ ω ∂P, ψ ω x - (Y j ω x - Y j ω 0) -
        ∑ i : Fin j, (X i ω x - X i ω 0) = Z ω x := by
      intro x
      have hs := NoiseInt.sum hW (fun _ : Fin j => (1 : ℝ))
        (f := fun i pt => partKernel (shells {-(i : ℤ)}) (shellKernel γ φ) x pt -
          partKernel (shells {-(i : ℤ)}) (shellKernel γ φ) 0 pt)
        (Y := fun i ω => X i ω x - X i ω 0) fun i =>
          (NoiseInt.of_field (hX i) x).sub hW (NoiseInt.of_field (hX i) 0)
      have h := ((NoiseInt.of_field hψ x).sub hW
        ((NoiseInt.of_field (hY j) x).sub hW (NoiseInt.of_field (hY j) 0))).sub hW hs
      simp only [one_mul, streamKernel_split] at h
      exact noiseInt_unique h (NoiseInt.of_field hZ x)
    have h2 := ae_all_iff.2 fun n => h1 (TopologicalSpace.denseSeq Plane n)
    filter_upwards [h2] with ω hω
    have h3 : (fun x => ψ ω x - (Y j ω x - Y j ω 0) - ∑ i : Fin j, (X i ω x - X i ω 0)) =
        Z ω := by
      refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq Plane) (by fun_prop)
        (Z ω).continuous ?_
      rintro _ ⟨n, rfl⟩
      exact hω n
    intro x
    have h4 := congrFun h3 x
    linarith
  filter_upwards [hSf, hZd, ae_all_iff.2 hXd, hNZ, ae_all_iff.2 hsplit,
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => hNX i k] with ω hSω hZω hXω hNZω hsω hNXω
  have hR0 : 0 ≤ R ω := zero_le_one.trans (hR1 ω)
  have hfun : ∀ j : ℕ, (fun x => ψ ω x - Y j ω x) =
      fun x => Z ω x + ∑ i : Fin j, (X i ω x - X i ω 0) - Y j ω 0 := fun j => funext (hsω j)
  have hXd' : ∀ i : ℕ, ContDiff ℝ 1 (X i ω) := fun i => by simpa using hXω i
  have hZd' : ContDiff ℝ 1 (Z ω) := by simpa using hZω
  refine ⟨fun j => ?_, fun j x hx => ?_, fun j x hx => ?_⟩
  · rw [hfun j]
    exact (hZd'.add (ContDiff.sum fun (i : Fin j) _ =>
      (hXd' i).sub (contDiff_const (c := X i ω 0)))).sub (contDiff_const (c := Y j ω 0))
  · obtain ⟨k, hk⟩ := exists_mem_subsquare one_pos (N := 3 ^ j) (by positivity) hx
    have e3 : (3 : ℝ) ^ (-(j : ℤ)) = 1 / ((3 ^ j : ℕ) : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div]; norm_cast
    set c := subCentre z 1 (3 ^ j) k with hc
    set y : Plane := (3 : ℝ) ^ (j : ℤ) • (x - c) with hy
    have h30 : (0 : ℝ) < (3 : ℝ) ^ (j : ℤ) := by positivity
    have hyB : y ∈ B := by
      have h1 := norm_sub_le_of_mem_closedSquare (by positivity) hk
      rw [← e3, zpow_neg] at h1
      rw [hB, mem_closedBall_zero_iff, hy, norm_smul, Real.norm_of_nonneg h30.le]
      exact (mul_le_mul_of_nonneg_left h1 h30.le).trans_eq (mul_inv_cancel₀ h30.ne')
    have hxy : g j k y = x := by
      change c + (3 : ℝ) ^ (-(j : ℤ)) • y = x
      rw [hy, smul_smul, zpow_neg, inv_mul_cancel₀ h30.ne', one_smul, add_sub_cancel]
    have hle : ‖(U j k ω).restrict B‖ ≤ R ω * (3 : ℝ) ^ ((j : ℝ) * ζ) := by
      refine le_of_weighted hSω.ne (norm_nonneg _) hp0 ?_
      have h1 : Φ (U j k ω) * w j ≤ SU ω :=
        (Finset.single_le_sum (f := fun k => Φ (U j k ω) * w j) (fun _ _ => zero_le)
          (Finset.mem_univ k)).trans (ENNReal.le_tsum (f := fun j => ∑ k, Φ (U j k ω) * w j) j)
      exact h1.trans le_add_self
    have h1 := (ContinuousMap.norm_coe_le_norm ((U j k ω).restrict B) ⟨y, hyB⟩).trans hle
    have h2 : (U j k ω).restrict B ⟨y, hyB⟩ = (3 : ℝ) ^ (γ * j) * Y j ω x := by
      change (3 : ℝ) ^ (-(γ * ((-(j : ℤ) : ℤ) : ℝ))) * Y j ω (g j k y) = _
      rw [hxy]
      push_cast
      ring_nf
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * j) := by positivity
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos h3] at h1
    have h4 : ((3 : ℝ) ^ j) ^ (-(γ - ζ)) * (3 : ℝ) ^ (γ * j) = (3 : ℝ) ^ ((j : ℝ) * ζ) := by
      rw [← Real.rpow_natCast 3 j, ← Real.rpow_mul (by norm_num), ← Real.rpow_add three_pos]
      congr 1; ring
    have h5 : |Y j ω x| ≤ R ω * ((3 : ℝ) ^ j) ^ (-(γ - ζ)) := by
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) h3
      rw [← h4]; ring
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_left hR0 hG1
  · have hxz : x ∈ Metric.closedBall z 1 :=
      mem_closedBall_iff_norm.2 (norm_sub_le_of_mem_closedSquare zero_le_one hx)
    have hZb : ‖fderiv ℝ (Z ω) x‖ ≤ R ω := by
      have h1 := hNZω 1 le_rfl x hxz
      rw [norm_iteratedFDeriv_one, fderiv_sub_const] at h1
      have h2 : |NZ ω| ≤ R ω * (3 : ℝ) ^ (((0 : ℕ) : ℝ) * ζ) := by
        refine le_of_weighted hSω.ne (abs_nonneg _) hp0 ?_
        rw [← Real.enorm_eq_ofReal_abs]
        simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
        exact le_add_right (le_add_right le_add_self)
      rw [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one] at h2
      exact h1.trans ((le_abs_self _).trans h2)
    have hXb : ∀ i : ℕ, ‖fderiv ℝ (X i ω) x‖ ≤ R ω * r ^ i := by
      intro i
      obtain ⟨k, hk⟩ := exists_mem_subsquare one_pos (N := 3 ^ i) (by positivity) hx
      have e3 : (3 : ℝ) ^ (-(i : ℤ)) = 1 / ((3 ^ i : ℕ) : ℝ) := by
        rw [zpow_neg, zpow_natCast, one_div]; norm_cast
      have hxB : x ∈ Metric.closedBall (subCentre z 1 (3 ^ i) k) ((3 : ℝ) ^ (-(i : ℤ))) := by
        rw [mem_closedBall_iff_norm, e3]
        exact norm_sub_le_of_mem_closedSquare (by positivity) hk
      have h1 := hNXω i k 1 le_rfl x hxB
      rw [norm_iteratedFDeriv_one] at h1
      have h2 : |NX i k ω| ≤ R ω * (3 : ℝ) ^ ((i : ℝ) * ζ) := by
        refine le_of_weighted hSω.ne (abs_nonneg _) hp0 ?_
        rw [← Real.enorm_eq_ofReal_abs]
        have h3 : ‖NX i k ω‖ₑ ^ p * w i ≤ SX ω :=
          (Finset.single_le_sum (f := fun k => ‖NX i k ω‖ₑ ^ p * w i) (fun _ _ => zero_le)
            (Finset.mem_univ k)).trans
            (ENNReal.le_tsum (f := fun i => ∑ k, ‖NX i k ω‖ₑ ^ p * w i) i)
        exact h3.trans (le_add_right le_add_self)
      have h4 : (3 : ℝ) ^ ((γ - (1 : ℕ)) * ((-(i : ℤ) : ℤ) : ℝ)) = (3 : ℝ) ^ ((1 - γ) * i) := by
        congr 1; push_cast; ring
      have h5 : (3 : ℝ) ^ ((i : ℝ) * ζ) * (3 : ℝ) ^ ((1 - γ) * i) = r ^ i := by
        rw [hr, ← Real.rpow_natCast (_ ^ _) i, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add three_pos]
        congr 1; ring
      rw [h4] at h1
      refine h1.trans ?_
      rw [← h5, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) (by positivity)
    have hd : HasFDerivAt (fun y => ψ ω y - Y j ω y)
        (fderiv ℝ (Z ω) x + ∑ i : Fin j, fderiv ℝ (X i ω) x) x := by
      rw [hfun j]
      exact (((hZd'.differentiable one_ne_zero) x).hasFDerivAt.add
        (HasFDerivAt.fun_sum fun (i : Fin j) _ =>
          (((hXd' i).differentiable one_ne_zero x).hasFDerivAt.sub_const _))).sub_const _
    have h1 : ‖∇ (fun y => ψ ω y - Y j ω y) x‖ ≤ R ω * (1 + ∑ i ∈ Finset.range j, r ^ i) := by
      rw [gradient, LinearIsometryEquiv.norm_map, hd.fderiv, mul_add, mul_one, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range fun i => R ω * r ^ i]
      exact (norm_add_le _ _).trans
        (add_le_add hZb ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hXb i)))
    have h2 : ((3 : ℝ) ^ j) ^ (1 - γ + ζ) = r ^ j := by
      rw [hr, ← Real.rpow_natCast 3 j, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    refine h1.trans ((mul_le_mul_of_nonneg_left (sum_geom_le hr1 j) hR0).trans_eq ?_)
    rw [h2, ← hG]; ring

end PlanarASD
