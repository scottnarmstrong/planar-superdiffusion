module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Density.Squares.Cells
import PlanarASD.Proofs.Density.Squares.CutOff
import PlanarASD.Proofs.Density.Squares.Splitting
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.PDE.Spaces.Skew
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.Inverse.AssemblyFixed
import PlanarASD.Proofs.Inverse.AssemblySources

/-! `ExitAbsorb.Stmt`, Lemma 12.7. The squares of
side one do not need the means `Π_l` as operators: the sums over the squares of each level of
`|S| ⨍_S G · ⨍_S p` converge to `∫ G · p`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

namespace Squares

theorem exists_triadic_le {x : ℝ} (hx : 0 < x) :
    ∃ j : ℕ, ((3 : ℝ) ^ j)⁻¹ ≤ x ∧ (3 : ℝ) ^ j ≤ 3 * max 1 x⁻¹ := by
  classical
  have h : ∃ j : ℕ, x⁻¹ ≤ (3 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt x⁻¹ (by norm_num : (1 : ℝ) < 3)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find h, inv_le_of_inv_le₀ hx (Nat.find_spec h), ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, pow_zero]
    linarith [le_max_left 1 x⁻¹]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h1 := Nat.find_min h (m := n) (by omega)
    rw [hn, pow_succ']
    exact mul_le_mul_of_nonneg_left ((not_le.1 h1).le.trans (le_max_right _ _)) (by norm_num)

theorem convex_closedSquare (z : Plane) (l : ℝ) : Convex ℝ (closedSquare z l) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  have e : (a • x + b • y) i - z i = a * (x i - z i) + b * (y i - z i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (z i) * hab
  rw [e, abs_le]
  have u1 := mul_le_mul_of_nonneg_left h1.1 ha
  have u2 := mul_le_mul_of_nonneg_left h1.2 ha
  have v1 := mul_le_mul_of_nonneg_left h2.1 hb
  have v2 := mul_le_mul_of_nonneg_left h2.2 hb
  have e1 : a * (l / 2) + b * (l / 2) = l / 2 := by rw [← add_mul, hab, one_mul]
  constructor <;> linarith

/-- A square of the mesh `3 ^ (-n)` in `[-m, m]²` is a square of level `n` of a square of side
one in `[-m, m]²`. -/
theorem exists_unit_of_mesh {m n : ℕ} {t : Fin 2 → ℤ}
    (h : closedSquare (meshCentre (1 / 3 ^ n) t) (1 / 3 ^ n) ⊆ closedSquare 0 (2 * m)) :
    ∃ (k : Fin 2 → ℤ) (r : Fin 2 → Fin (3 ^ n)),
      meshSquare 1 k ⊆ closedSquare 0 (2 * m) ∧
        meshCentre (1 / 3 ^ n) t = subCentre (meshCentre 1 k) 1 (3 ^ n) r := by
  have h3 : (0 : ℤ) < 3 ^ n := by positivity
  have h3' : (0 : ℝ) < 3 ^ n := by positivity
  have hr : ∀ i, (t i % 3 ^ n).toNat < 3 ^ n := fun i => by
    have h1 := Int.emod_nonneg (t i) h3.ne'
    have h2 := Int.emod_lt_of_pos (t i) h3
    exact (Int.toNat_lt h1).2 (by exact_mod_cast h2)
  have htr : ∀ i, (t i : ℝ) = 3 ^ n * (t i / 3 ^ n : ℤ) + ((t i % 3 ^ n).toNat : ℝ) := fun i => by
    have h1 := Int.emod_nonneg (t i) h3.ne'
    have h2 : ((t i % 3 ^ n).toNat : ℤ) = t i % 3 ^ n := Int.toNat_of_nonneg h1
    have h4 : t i = 3 ^ n * (t i / 3 ^ n) + ((t i % 3 ^ n).toNat : ℤ) := by
      rw [h2, Int.mul_ediv_add_emod]
    exact_mod_cast h4
  refine ⟨fun i => t i / 3 ^ n, fun i => ⟨_, hr i⟩, ?_, ?_⟩
  · -- the unit square lies in the large one
    have hb : ∀ i, -(m : ℤ) ≤ t i / 3 ^ n ∧ t i / 3 ^ n + 1 ≤ m := by
      intro i
      have corner : ∀ s : ℝ, |s| ≤ 1 / 3 ^ n / 2 →
          |(meshCentre (1 / 3 ^ n) t) i + s| ≤ m := by
        intro s hs
        have hx : WithLp.toLp 2 (fun j => meshCentre (1 / 3 ^ n) t j + s) ∈
            closedSquare (meshCentre (1 / 3 ^ n) t) (1 / 3 ^ n) := by
          intro j
          simpa using hs
        have := h hx i
        simpa using this
      have hs0 : (0 : ℝ) ≤ 1 / 3 ^ n / 2 := by positivity
      have u1 := (abs_le.1 (corner (1 / 3 ^ n / 2) (abs_of_nonneg hs0).le)).2
      have u2 := (abs_le.1 (corner (-(1 / 3 ^ n / 2)) (by rw [abs_neg, abs_of_nonneg hs0]))).1
      have e1 : (meshCentre (1 / 3 ^ n) t) i + 1 / 3 ^ n / 2 = (t i + 1) / 3 ^ n := by
        simp only [meshCentre]; ring
      have e2 : (meshCentre (1 / 3 ^ n) t) i + -(1 / 3 ^ n / 2) = t i / 3 ^ n := by
        simp only [meshCentre]; ring
      rw [e1, div_le_iff₀ h3'] at u1
      rw [e2, le_div_iff₀ h3'] at u2
      have v1 : t i + 1 ≤ (m : ℤ) * 3 ^ n := by
        have : ((t i + 1 : ℤ) : ℝ) ≤ (((m : ℤ) * 3 ^ n : ℤ) : ℝ) := by
          push_cast; exact u1
        exact Int.cast_le.1 this
      have v2 : -(m : ℤ) * 3 ^ n ≤ t i := by
        have : ((-(m : ℤ) * 3 ^ n : ℤ) : ℝ) ≤ ((t i : ℤ) : ℝ) := by
          push_cast; exact u2
        exact Int.cast_le.1 this
      refine ⟨(Int.le_ediv_iff_mul_le h3).2 v2, ?_⟩
      have v3 : t i / 3 ^ n < m := (Int.ediv_lt_iff_lt_mul h3).2 (by omega)
      omega
    intro x hx i
    have h1 := abs_le.1 (hx i)
    simp only [meshCentre] at h1
    have h2 : (-(m : ℝ)) ≤ (t i / 3 ^ n : ℤ) := by exact_mod_cast (hb i).1
    have h4 : ((t i / 3 ^ n : ℤ) : ℝ) + 1 ≤ m := by exact_mod_cast (hb i).2
    rw [PiLp.zero_apply, sub_zero, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · ext i
    rw [subCentre_apply']
    simp only [meshCentre]
    push_cast
    rw [htr i]
    field_simp
    ring

theorem exists_unit_mem {m : ℕ} (hm : 1 ≤ m) {x : Plane} (hx : x ∈ closedSquare 0 (2 * m)) :
    ∃ k : Fin 2 → ℤ, meshSquare 1 k ⊆ closedSquare 0 (2 * m) ∧ x ∈ meshSquare 1 k := by
  have key : ∀ i, ∃ k : ℤ, -(m : ℤ) ≤ k ∧ k + 1 ≤ m ∧ (k : ℝ) ≤ x i ∧ x i ≤ k + 1 := by
    intro i
    have h := abs_le.1 (hx i)
    rw [PiLp.zero_apply, sub_zero] at h
    have h1 : -(m : ℝ) ≤ x i := by linarith [h.1]
    have h2 : x i ≤ m := by linarith [h.2]
    by_cases hc : x i < m
    · refine ⟨⌊x i⌋, Int.le_floor.2 (by exact_mod_cast h1), ?_, Int.floor_le _,
        (Int.lt_floor_add_one _).le⟩
      have : ⌊x i⌋ < (m : ℤ) := Int.floor_lt.2 (by exact_mod_cast hc)
      omega
    · have e : x i = m := le_antisymm h2 (not_lt.1 hc)
      refine ⟨m - 1, by omega, by omega, ?_, ?_⟩ <;> rw [e] <;> push_cast <;> linarith
  choose k h1 h2 h3 h4 using key
  refine ⟨k, fun y hy i => ?_, ?_⟩
  · have u := mem_meshSquare.1 hy i
    rw [one_mul, one_mul] at u
    have v1 : (-(m : ℝ)) ≤ k i := by exact_mod_cast h1 i
    have v2 : (k i : ℝ) + 1 ≤ m := by exact_mod_cast h2 i
    rw [PiLp.zero_apply, sub_zero, abs_le]
    constructor <;> linarith [u.1, u.2]
  · rw [mem_meshSquare]
    intro i
    rw [one_mul, one_mul]
    exact ⟨h3 i, h4 i⟩

/-- The means of `∇w` and the oscillation of `w` on one small square, (12.19), proof of Lemma 12.7.
Here `l = 3 ^ (-n)` and `e = H⁻¹ w² + ν |∇w|²`. -/
theorem square_means {Cg Co : ℝ} (hCg : 0 < Cg) (hCo : 0 < Co)
    (hG : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
        ‖⨍ x in openSquare z l, p x‖ ≤
          Cg * √(coarseNorm (openSquare z l) ν ψ) * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
          Cg * √(coarseNorm (openSquare z l) ν ψ) * l * cellSumB z l ν ψ *
            √(⨍ x in openSquare z l, f x ^ 2))
    (hO : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
        √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) ≤
          Co * l * cellSumK z l ν ψ * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
          Co * l ^ 2 * cellSumK z l ν ψ ^ 2 * √(⨍ x in openSquare z l, f x ^ 2))
    {ν H A α : ℝ} (hν : 0 < ν) (hH : 0 < H) (hA : 1 ≤ A) (hα : α ≤ 1) (ψ : C(Plane, ℝ))
    (c : Plane) (n : ℕ)
    (hK : cellSumK c (1 / 3 ^ n) ν ψ ≤ A * √H * ((3 : ℝ) ^ n) ^ α)
    (w : Plane → ℝ) (p : Plane → Plane)
    (hw : IsWeakSolution (openSquare c (1 / 3 ^ n)) ν ψ (fun x => -(H⁻¹ * w x)) w p) :
    (volume.real (openSquare c (1 / 3 ^ n)) * ‖⨍ x in openSquare c (1 / 3 ^ n), p x‖ ^ 2 ≤
      2 * Cg ^ 2 * A ^ 4 * H * (((3 : ℝ) ^ n) ^ α) ^ 2 *
        ∫ x in openSquare c (1 / 3 ^ n), (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2)) ∧
    ∫ x in openSquare c (1 / 3 ^ n), (w x - ⨍ y in openSquare c (1 / 3 ^ n), w y) ^ 2 ≤
      2 * Co ^ 2 * A ^ 4 * H * (((3 : ℝ) ^ n) ^ α / 3 ^ n) ^ 2 *
        ∫ x in openSquare c (1 / 3 ^ n), (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) := by
  set l : ℝ := 1 / 3 ^ n with hl
  have hl0 : 0 < l := by positivity
  set S := openSquare c l with hS
  set T : ℝ := ((3 : ℝ) ^ n) ^ α with hT
  set κ : ℝ := A * √H * T with hκ
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hsH : 0 < √H := Real.sqrt_pos.2 hH
  have hκ0 : 0 < κ := by positivity
  have hψ : ContinuousOn ψ (closedSquare c l) := ψ.continuous.continuousOn
  have hf : MemLp (fun x => -(H⁻¹ * w x)) 2 (volume.restrict S) := (hw.memLp.const_mul H⁻¹).neg
  obtain ⟨-, -, hb1, hb2, -⟩ := BKBounds.proof c l ν hl0 hν ψ hψ
  have hbB : cellSumB c l ν ψ ≤ κ := hb2.trans hK
  have hbC : √(coarseNorm S ν ψ) ≤ κ := hb1.trans hbB
  have hB0 : 0 ≤ cellSumB c l ν ψ := (Real.sqrt_nonneg _).trans hb1
  have hK0 : 0 ≤ cellSumK c l ν ψ := hB0.trans hb2
  have hI1 : IntegrableOn (fun x => w x ^ 2) S := hw.memLp.integrable_sq
  have hI2 : IntegrableOn (fun x => ‖p x‖ ^ 2) S := hw.gradMemLp.integrable_norm_pow two_ne_zero
  set a : ℝ := √(ν * ⨍ x in S, ‖p x‖ ^ 2) with ha
  set b : ℝ := √(H⁻¹ * ⨍ x in S, w x ^ 2) with hb
  have av : ∀ g : Plane → ℝ, ⨍ x in S, g x = (l ^ 2)⁻¹ * ∫ x in S, g x := fun g => by
    rw [hS, InverseAsm.setAverage_square c hl0, smul_eq_mul]
  have hP0 : 0 ≤ ν * ⨍ x in S, ‖p x‖ ^ 2 := by
    rw [av]
    exact mul_nonneg hν.le (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
  have hQ0 : 0 ≤ H⁻¹ * ⨍ x in S, w x ^ 2 := by
    rw [av]
    exact mul_nonneg (inv_nonneg.2 hH.le)
      (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
  have hab : (a + b) ^ 2 ≤ 2 * ((l ^ 2)⁻¹ * ∫ x in S, (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2)) := by
    have e : (l ^ 2)⁻¹ * ∫ x in S, (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) = b ^ 2 + a ^ 2 := by
      rw [ha, hb, Real.sq_sqrt hP0, Real.sq_sqrt hQ0, av, av,
        integral_add (hI1.const_mul H⁻¹) (hI2.const_mul ν), integral_const_mul,
        integral_const_mul]
      ring
    rw [e]
    nlinarith [sq_nonneg (a - b)]
  have hfq : √(⨍ x in S, (-(H⁻¹ * w x)) ^ 2) = √H⁻¹ * b := by
    have e : ⨍ x in S, (-(H⁻¹ * w x)) ^ 2 = H⁻¹ * (H⁻¹ * ⨍ x in S, w x ^ 2) := by
      rw [av, av]
      have : ∫ x in S, (-(H⁻¹ * w x)) ^ 2 = H⁻¹ * H⁻¹ * ∫ x in S, w x ^ 2 := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [this]; ring
    rw [e, Real.sqrt_mul (inv_nonneg.2 hH.le), hb]
  have hlκ : l * κ * √H⁻¹ ≤ A := by
    have e : l * κ * √H⁻¹ = A * (T / 3 ^ n) := by
      rw [Real.sqrt_inv, hκ, hl]
      field_simp
    have h1 : T ≤ 3 ^ n := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ) ^ n)
        (one_le_pow₀ (by norm_num)) hα
      rwa [Real.rpow_one] at this
    rw [e]
    exact mul_le_of_le_one_right (zero_le_one.trans hA) ((div_le_one (by positivity)).2 h1)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hA0 : 0 < A := by linarith
  have hsum : ∀ t : ℝ, 0 ≤ t → t ≤ A → a + t * b ≤ A * (a + b) := by
    intro t ht htA
    have h1 := le_mul_of_one_le_left ha0 hA
    have h2 := mul_le_mul_of_nonneg_right htA hb0
    linarith
  have hlκ0 : 0 ≤ l * κ * √H⁻¹ := by positivity
  have hvol : volume.real S = l ^ 2 := InverseAsm.volume_real_openSquare c hl0
  have hl2 : (0 : ℝ) < l ^ 2 := by positivity
  set E := ∫ x in S, (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) with hE
  refine ⟨?_, ?_⟩
  · have h1 := hG c l ν hl0 hν ψ _ hψ hf w p hw
    rw [← hS, hfq, ← ha] at h1
    have h2 : ‖⨍ x in S, p x‖ ≤ Cg * κ * (A * (a + b)) := by
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hsum _ hlκ0 hlκ)
        (by positivity)))
      have h3 : Cg * √(coarseNorm S ν ψ) * a ≤ Cg * κ * a := by gcongr
      have h4 : Cg * √(coarseNorm S ν ψ) * l * cellSumB c l ν ψ * (√H⁻¹ * b) ≤
          Cg * κ * l * κ * (√H⁻¹ * b) := by gcongr
      exact (add_le_add h3 h4).trans_eq (by ring)
    have h3 : ‖⨍ x in S, p x‖ ^ 2 ≤ (Cg * κ * A) ^ 2 * (2 * ((l ^ 2)⁻¹ * E)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      have e : (Cg * κ * (A * (a + b))) ^ 2 = (Cg * κ * A) ^ 2 * (a + b) ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    rw [hvol]
    refine (mul_le_mul_of_nonneg_left h3 hl2.le).trans_eq ?_
    have e : √H ^ 2 = H := Real.sq_sqrt hH.le
    rw [hκ]
    calc l ^ 2 * ((Cg * (A * √H * T) * A) ^ 2 * (2 * ((l ^ 2)⁻¹ * E)))
        = 2 * Cg ^ 2 * A ^ 4 * √H ^ 2 * T ^ 2 * E * (l ^ 2 * (l ^ 2)⁻¹) := by ring
      _ = _ := by rw [e, mul_inv_cancel₀ hl2.ne', mul_one]
  · have h1 := hO c l ν hl0 hν ψ _ hψ hf w p hw
    rw [← hS, hfq, ← ha] at h1
    have h2 : √(⨍ x in S, (w x - ⨍ y in S, w y) ^ 2) ≤ Co * l * κ * (A * (a + b)) := by
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hsum _ hlκ0 hlκ)
        (by positivity)))
      have h3 : Co * l * cellSumK c l ν ψ * a ≤ Co * l * κ * a := by gcongr
      have h4 : Co * l ^ 2 * cellSumK c l ν ψ ^ 2 * (√H⁻¹ * b) ≤
          Co * l ^ 2 * κ ^ 2 * (√H⁻¹ * b) := by gcongr
      exact (add_le_add h3 h4).trans_eq (by ring)
    have h3 : ⨍ x in S, (w x - ⨍ y in S, w y) ^ 2 ≤
        (Co * l * κ * A) ^ 2 * (2 * ((l ^ 2)⁻¹ * E)) := by
      have h4 := (Real.sqrt_le_iff.1 h2).2
      refine h4.trans ?_
      have e : (Co * l * κ * (A * (a + b))) ^ 2 = (Co * l * κ * A) ^ 2 * (a + b) ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    have h4 : ∫ x in S, (w x - ⨍ y in S, w y) ^ 2 =
        l ^ 2 * ⨍ x in S, (w x - ⨍ y in S, w y) ^ 2 := by
      rw [av (fun x => (w x - ⨍ y in S, w y) ^ 2), mul_inv_cancel_left₀ hl2.ne']
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 hl2.le).trans_eq ?_
    have e : √H ^ 2 = H := Real.sq_sqrt hH.le
    have e2 : T / 3 ^ n = T * l := by rw [hl]; ring
    rw [hκ, e2]
    calc l ^ 2 * ((Co * l * (A * √H * T) * A) ^ 2 * (2 * ((l ^ 2)⁻¹ * E)))
        = 2 * Co ^ 2 * A ^ 4 * √H ^ 2 * (T * l) ^ 2 * E * (l ^ 2 * (l ^ 2)⁻¹) := by ring
      _ = _ := by rw [e, mul_inv_cancel₀ hl2.ne', mul_one]

/-- The oscillation of the short part `Y` of the stream on a square of side `3 ^ (-n)`,
proof of Lemma 12.7. -/
theorem osc_short {γ ζ A : ℝ} {f : Plane → ℝ} {Y : ℕ → Plane → ℝ} {z : Plane} {j n : ℕ}
    (hA : 0 ≤ A) (hex : γ - 1 - ζ ≤ 0) (hsplit : IsSplitBound γ ζ A z f Y) (hjn : j ≤ n)
    {c x y : Plane} (hsub : closedSquare c (1 / 3 ^ n) ⊆ closedSquare z 1)
    (hx : x ∈ closedSquare c (1 / 3 ^ n)) (hy : y ∈ closedSquare c (1 / 3 ^ n)) :
    |Y j x - Y j y| ≤ 6 * A * ((3 : ℝ) ^ n) ^ (-(γ - ζ)) := by
  set l : ℝ := 1 / 3 ^ n with hl
  have hl0 : 0 ≤ l := by positivity
  set L : ℝ := ((3 : ℝ) ^ n) ^ (-(γ - ζ)) with hL
  have h3n : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hdist : ‖x - y‖ ≤ 2 * l := by
    have u := norm_sub_le_of_mem_closedSquare hl0 hx
    have v := norm_sub_le_of_mem_closedSquare hl0 hy
    rw [norm_sub_rev] at v
    have := norm_sub_le_norm_sub_add_norm_sub x c y
    linarith
  have hgrad : ∀ i ≤ n, |(f x - Y i x) - (f y - Y i y)| ≤ 2 * A * L := by
    intro i hi
    have hb : ∀ u ∈ closedSquare z 1,
        ‖fderiv ℝ (fun v => f v - Y i v) u‖ ≤ A * ((3 : ℝ) ^ n) ^ (1 - γ + ζ) := by
      intro u hu
      have h := hsplit.smooth i u hu
      rw [gradient, LinearIsometryEquiv.norm_map] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (pow_le_pow_right₀ (by norm_num) hi) (by linarith)) hA)
    have hmv := (convex_closedSquare z 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun v => f v - Y i v)
      (fun u _ => ((hsplit.contDiff i).differentiable one_ne_zero) u) hb (hsub hy) (hsub hx)
    rw [Real.norm_eq_abs] at hmv
    refine hmv.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
    have e : ((3 : ℝ) ^ n) ^ (1 - γ + ζ) * l = L := by
      have h0 : (0 : ℝ) < 3 ^ n := by positivity
      rw [hL, hl, one_div, ← Real.rpow_neg_one ((3 : ℝ) ^ n), ← Real.rpow_add h0]
      congr 1; ring
    rw [← e]; ring
  have h1 := hsplit.small n x (hsub hx)
  have h2 := hsplit.small n y (hsub hy)
  have h3 := hgrad n le_rfl
  have h4 := hgrad j hjn
  have e : Y j x - Y j y =
      (Y n x - Y n y) + ((f x - Y n x) - (f y - Y n y)) - ((f x - Y j x) - (f y - Y j y)) := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  rw [← hL] at h1 h2
  linarith

/-- A geometric series of powers of `s 3 ^ (-i)`. -/
theorem hasSum_scales {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) :
    HasSum (fun i : ℕ => (s / 3 ^ i) ^ b) (s ^ b * (1 - (3 : ℝ) ^ (-b))⁻¹) := by
  have hr1 : (3 : ℝ) ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-b))
    hr1).mul_left (s ^ b)
  refine h.congr_fun fun i => ?_
  rw [Real.div_rpow hs (by positivity), div_eq_mul_inv, ← Real.rpow_natCast 3 i,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (_ ^ (-b)), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 2; ring

theorem inv_one_sub_rpow_le {b β : ℝ} (hβ : 0 < β) (h : β ≤ b) :
    (1 - (3 : ℝ) ^ (-b))⁻¹ ≤ (1 - (3 : ℝ) ^ (-β))⁻¹ := by
  have h1 : (3 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (3 : ℝ) ^ (-b) ≤ (3 : ℝ) ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact inv_anti₀ (by linarith) (by linarith)

end Squares

end PlanarASD
