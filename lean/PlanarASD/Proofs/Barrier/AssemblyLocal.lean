module

public import PlanarASD.Proofs.Barrier.AssemblyLocalTools
public import PlanarASD.Statements.Crossings.Quasi
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proposition 3.3(ii), (3.9), from the deterministic bounds `TrialLocal`, the
dependence on the stream `TrialStream`, and the second moment of the counts. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

namespace BarrierAsm

/-- The triadic number `3^{-n}`. -/
noncomputable def tri (n : ℕ) : ℝ := ((3 : ℝ) ^ n)⁻¹

theorem tri_pos (n : ℕ) : 0 < tri n := by unfold tri; positivity

theorem tri_le_one (n : ℕ) : tri n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem isTriadic_tri (n : ℕ) : IsTriadic (tri n) := ⟨-n, by simp [tri]⟩

theorem tri_le_tri {m n : ℕ} : tri n ≤ tri m ↔ m ≤ n := by
  unfold tri
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_iff_right₀ (by norm_num)

theorem tri_rpow (n : ℕ) (s : ℝ) : tri n ^ s = ((3 : ℝ) ^ (-s)) ^ n := by
  rw [tri, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- The indices of all mesh squares of side `3^{-n}` that meet the disk of radius `2`. -/
def outerIndices (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(2 * 3 ^ n) - 1) (2 * 3 ^ n)

theorem card_outerIndices (n : ℕ) : (outerIndices n).card ≤ 36 * 9 ^ n := by
  rw [outerIndices, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc]
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have : ((2 * 3 ^ n : ℤ) + 1 - (-(2 * 3 ^ n) - 1)).toNat = 4 * 3 ^ n + 2 := by
    rw [show (2 * 3 ^ n : ℤ) + 1 - (-(2 * 3 ^ n) - 1) = ((4 * 3 ^ n + 2 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  rw [this]
  calc _ ≤ (6 * 3 ^ n) * (6 * 3 ^ n) := Nat.mul_le_mul (by omega) (by omega)
    _ = 36 * (3 ^ 2) ^ n := by rw [← pow_mul]; ring
    _ = _ := by norm_num

theorem mem_outerIndices {n : ℕ} {k : Fin 2 → ℤ} {x : Plane} (hx : ‖x‖ < 2)
    (hk : x ∈ meshSquare (tri n) k) : k ∈ outerIndices n := by
  rw [outerIndices, Fintype.mem_piFinset]
  intro i
  have h := abs_lt.1 ((PiLp.norm_apply_le x i).trans_lt hx)
  obtain ⟨h1, h2⟩ := mem_meshSquare.1 hk i
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have e : (3 : ℝ) ^ n * tri n = 1 := mul_inv_cancel₀ h3.ne'
  have h4 : (k i : ℝ) < 2 * 3 ^ n := by
    have := mul_lt_mul_of_pos_left (h1.trans_lt h.2) h3
    rw [← mul_assoc, e] at this; linarith
  have h5 : -(2 * 3 ^ n) < (k i : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_left (h.1.trans_le h2) h3
    rw [← mul_assoc, e] at this; linarith
  have h4' : k i < 2 * 3 ^ n := by exact_mod_cast h4
  have h5' : -(2 * 3 ^ n) < k i + 1 := by exact_mod_cast h5
  rw [Finset.mem_Icc]; omega

/-- One of the two ends of the band. -/
noncomputable def bandEnd (γ r : ℝ) (e : Bool) : ℝ := if e then r ^ γ else (3 * r) ^ γ

theorem bandEnd_mem {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (e : Bool) :
    bandEnd γ r e ∈ Icc (r ^ γ) ((3 * r) ^ γ) := by
  have h : r ^ γ ≤ (3 * r) ^ γ := Real.rpow_le_rpow hr.le (by linarith) hγ.le
  cases e
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

theorem bandEnd_pos {γ r : ℝ} (hr : 0 < r) (e : Bool) : 0 < bandEnd γ r e := by
  cases e <;> simp only [bandEnd, ite_true, Bool.false_eq_true, ite_false] <;> positivity

/-- The functions for which the cost on one mesh square is small. -/
def goodSet (η : Plane → ℝ) (γ s β : ℝ) (n m : ℕ) (j : Fin 2 → ℤ) (e : Bool) :
    Set C(Plane, ℝ) :=
  {f | f ∈ ringEvent ∧ ∫⁻ x in meshSquare (tri m) j, ENNReal.ofReal
    (trialCost η (tri n) (bandEnd γ (tri n) e) f x) ≤ ENNReal.ofReal (tri n ^ s * tri m ^ β)}

/-- The event `ℛ'` of the proof of Proposition 3.3, for the radii `3^{-n}`, `n ≥ n₀`. -/
def localEvent (η : Plane → ℝ) (γ s β M : ℝ) (n₀ : ℕ) : Set C(Plane, ℝ) :=
  {f | f ∈ ringEvent ∧ f ∈ holderSet β M ∧ ∀ (i m : ℕ), m ≤ n₀ + i → ∀ j ∈ outerIndices m,
    ∀ e : Bool, f ∈ goodSet η γ s β (n₀ + i) m j e}

theorem measurableSet_localEvent (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η)
    (γ s β M : ℝ) {n₀ : ℕ} (hn : 3 ≤ n₀) : MeasurableSet (localEvent η γ s β M n₀) := by
  have e : localEvent η γ s β M n₀ = ringEvent ∩ (holderSet β M ∩ ⋂ (i : ℕ) (m : ℕ)
      (_ : m ≤ n₀ + i) (j ∈ outerIndices m) (e : Bool), goodSet η γ s β (n₀ + i) m j e) := by
    ext f
    simp only [localEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine isClosed_ringEvent.measurableSet.inter ((isClosed_holderSet β M).measurableSet.inter ?_)
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun e => ?_
  refine measurableSet_cost_le hS hη (tri_pos _) ?_ _ _ _
  calc tri (n₀ + i) ≤ tri 3 := tri_le_tri.2 (by omega)
    _ = 1 / 27 := by norm_num [tri]

theorem localEvent_of_inc (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η)
    {γ s β M : ℝ} {n₀ : ℕ} (hn : 3 ≤ n₀) {f g : C(Plane, ℝ)} {z : Plane}
    (h : ∀ x ∈ wideRing, f x - f z = g x - g z) (hf : f ∈ localEvent η γ s β M n₀) :
    g ∈ localEvent η γ s β M n₀ := by
  have hd : ∀ x ∈ wideRing, ∀ y ∈ wideRing, f x - f y = g x - g y := fun x hx y hy => by
    linarith [h x hx, h y hy]
  obtain ⟨h1, h2, h3⟩ := hf
  have hg : g ∈ ringEvent := fun x y hx hy => by
    have := hd x ⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩ y
      ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩
    linarith [h1 x y hx hy]
  refine ⟨hg, fun x hx y hy => by rw [← hd x hx y hy]; exact h2 x hx y hy,
    fun i m hm j hj e => ⟨hg, ?_⟩⟩
  have hr : tri (n₀ + i) ≤ 1 / 27 := (tri_le_tri.2 (by omega : 3 ≤ n₀ + i)).trans
    (by norm_num [tri])
  refine le_trans (le_of_eq ?_) (h3 i m hm j hj e).2
  refine lintegral_congr fun x => ?_
  rw [trialCost, trialCost, ((hS η hη _ (tri_pos _) hr).2 f h1 g z h).2 _
    (bandEnd_pos (tri_pos _) e)]

/-- One mesh square in the proof of Proposition 3.3: the second moment and Chebyshev's
inequality. -/
theorem measure_bad_le {C K r l γ β ξ D : ℝ} (hC : 0 < C) (hK : 0 < K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hl : 0 < l) (hξ : 6 * (γ - β) ≤ ξ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {B : Set Ω} {I : Ω → ℝ≥0∞} (hI : Measurable I)
    (h : ∀ ω ∈ B, ENNReal.ofReal (r ^ (2 * γ - D - ξ) * l ^ β) ≤
      ENNReal.ofReal (C * r ^ (3 * β - γ) * l ^ (β / 2)) * I ω ^ (1 / 2 : ℝ))
    (hE : ∫⁻ ω, I ω ∂P ≤ ENNReal.ofReal (K * r ^ (-(2 * D)) * l ^ (2 + D))) :
    P B ≤ ENNReal.ofReal (C ^ 2 * K * r ^ ξ * (l ^ (2 : ℝ) * l ^ (D - β))) := by
  refine (measure_le_of_sqrt P hI (by positivity) (by positivity) h hE).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity)]
  have sq : ∀ {a : ℝ} (t : ℝ), 0 < a → (a ^ t) ^ 2 = a ^ (2 * t) := fun {a} t ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
  have e1 : r ^ (2 * (3 * β - γ)) * r ^ (-(2 * D)) ≤ r ^ ξ * r ^ (2 * (2 * γ - D - ξ)) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have e2 : l ^ (2 * (β / 2)) * l ^ (2 + D) = l ^ (2 : ℝ) * l ^ (D - β) * l ^ (2 * β) := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]; congr 1; ring
  simp only [mul_pow, sq _ hr, sq _ hl]
  calc _ = C ^ 2 * K * (r ^ (2 * (3 * β - γ)) * r ^ (-(2 * D))) *
        (l ^ (2 * (β / 2)) * l ^ (2 + D)) := by ring
    _ ≤ C ^ 2 * K * (r ^ ξ * r ^ (2 * (2 * γ - D - ξ))) *
        (l ^ (2 * (β / 2)) * l ^ (2 + D)) := by gcongr
    _ = _ := by rw [e2]; ring

/-- All squares in the proof of Proposition 3.3: the union bound over the radii, the sides, the
squares and the ends. -/
theorem measure_iUnion_bad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n₀ : ℕ)
    (B : ℕ → ℕ → (Fin 2 → ℤ) → Bool → Set Ω) {K ξ σ : ℝ} (hK : 0 ≤ K) (hξ : 0 < ξ) (hσ : 0 < σ)
    (h : ∀ i m j e, P (B i m j e) ≤
      ENNReal.ofReal (K * tri (n₀ + i) ^ ξ * (tri m ^ (2 : ℝ) * tri m ^ σ))) :
    P (⋃ i, ⋃ m, ⋃ j ∈ outerIndices m, ⋃ e, B i m j e) ≤
      ENNReal.ofReal (72 * K * (1 - (3 : ℝ) ^ (-ξ))⁻¹ * (1 - (3 : ℝ) ^ (-σ))⁻¹ *
        ((3 : ℝ) ^ (-ξ)) ^ n₀) := by
  set u : ℝ := (3 : ℝ) ^ (-ξ)
  set v : ℝ := (3 : ℝ) ^ (-σ)
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hv1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : ∀ {q : ℝ}, 0 < q → q < 1 →
      ∑' j : ℕ, ENNReal.ofReal (q ^ j) = ENNReal.ofReal (1 - q)⁻¹ := fun {q} h0 h1 => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one h0.le h1), tsum_geometric_of_lt_one h0.le h1]
  have one : ∀ i m, P (⋃ j ∈ outerIndices m, ⋃ e, B i m j e) ≤
      ENNReal.ofReal (72 * K * u ^ n₀) * ENNReal.ofReal (u ^ i) * ENNReal.ofReal (v ^ m) := by
    intro i m
    calc _ ≤ ∑ j ∈ outerIndices m, ∑ e : Bool, P (B i m j e) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _j ∈ outerIndices m, ∑ _e : Bool,
            ENNReal.ofReal (K * tri (n₀ + i) ^ ξ * (tri m ^ (2 : ℝ) * tri m ^ σ)) := by
          gcongr; exact h _ _ _ _
      _ = ENNReal.ofReal (((outerIndices m).card : ℝ) * (2 *
            (K * tri (n₀ + i) ^ ξ * (tri m ^ (2 : ℝ) * tri m ^ σ)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
            Nat.cast_ofNat]
      _ ≤ _ := by
          have hc : ((outerIndices m).card : ℝ) ≤ 36 * 9 ^ m := by
            exact_mod_cast card_outerIndices m
          have h9 : (9 : ℝ) ^ m * tri m ^ (2 : ℝ) = 1 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, tri, inv_pow,
              ← pow_mul, mul_comm m 2, pow_mul]
            norm_num
          have := tri_pos m
          have := tri_pos (n₀ + i)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ 36 * 9 ^ m * (2 * (K * tri (n₀ + i) ^ ξ * (tri m ^ (2 : ℝ) * tri m ^ σ))) := by
                gcongr
            _ = 72 * K * tri (n₀ + i) ^ ξ * tri m ^ σ * (9 ^ m * tri m ^ (2 : ℝ)) := by ring
            _ = _ := by rw [h9, tri_rpow, tri_rpow, pow_add]; ring
  calc _ ≤ ∑' i, ∑' m, P (⋃ j ∈ outerIndices m, ⋃ e, B i m j e) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => measure_iUnion_le _)
    _ ≤ ∑' i, ∑' m, ENNReal.ofReal (72 * K * u ^ n₀) * ENNReal.ofReal (u ^ i) *
          ENNReal.ofReal (v ^ m) :=
        ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun m => one i m
    _ = _ := by
        have h1u : 0 < 1 - u := by linarith
        have h1v : 0 < 1 - v := by linarith
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hgeo hu0 hu1, hgeo hv0 hv1]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The smallest triadic number that is not less than `l`. -/
theorem exists_tri_ge {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) : ∃ m : ℕ, l ≤ tri m ∧ tri m ≤ 3 * l := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hl (by norm_num : (1 : ℝ) < 3)
  have h3 : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hn : (3 : ℝ) ^ (n + 1) ≤ 1 := by
    have : n < 0 := by
      by_contra hc
      exact absurd (h1.trans_le hl1) (not_lt.2 (one_le_zpow₀ (by norm_num) (not_lt.1 hc)))
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  obtain ⟨m, hm⟩ := exists_nat_of_triadic ⟨n + 1, rfl⟩ hn
  refine ⟨m, ?_, ?_⟩ <;> rw [tri, ← hm]
  · exact h2
  · rw [h3]; linarith

/-- (3.9) for an arbitrary square, proof of Proposition 3.3. -/
theorem lintegral_square_le (hP : TrialPointwise.Stmt) (hV : FloodHeightValues.Stmt)
    (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η) {γ s β M : ℝ} (hγ : 0 < γ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) {n₀ : ℕ} (hn : 3 ≤ n₀) {f : C(Plane, ℝ)}
    (hf : f ∈ localEvent η γ s β M n₀) (i : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (tri (n₀ + i) ^ γ) ((3 * tri (n₀ + i)) ^ γ)) (z : Plane) {l : ℝ}
    (hl : tri (n₀ + i) ≤ l) (hl1 : l ≤ 1) :
    ∫⁻ x in closedSquare z l, ENNReal.ofReal (trialCost η (tri (n₀ + i)) ν f x) ≤
      ENNReal.ofReal (24 * tri (n₀ + i) ^ s * l ^ β) := by
  set r := tri (n₀ + i)
  have hr : 0 < r := tri_pos _
  have hr1 : r ≤ 1 / 27 := (tri_le_tri.2 (by omega : 3 ≤ n₀ + i)).trans (by norm_num [tri])
  have hl0 : 0 < l := hr.trans_le hl
  obtain ⟨m, hm1, hm2⟩ := exists_tri_ge hl0 hl1
  have hmn : m ≤ n₀ + i := tri_le_tri.1 (hl.trans hm1)
  obtain ⟨T, hT, hcov⟩ := exists_four_squares (tri_pos m) hm1 z
  have each : ∀ (e : Bool) (k : Fin 2 → ℤ), ∫⁻ x in meshSquare (tri m) k,
      ENNReal.ofReal (trialCost η r (bandEnd γ r e) f x) ≤ ENNReal.ofReal (r ^ s * tri m ^ β) := by
    intro e k
    by_cases hk : k ∈ outerIndices m
    · exact (hf.2.2 i m hmn k hk e).2
    · refine (setLIntegral_mono measurable_const fun x hx => ?_).trans (by simp : ∫⁻ _ in
        meshSquare (tri m) k, (0 : ℝ≥0∞) ≤ _)
      rw [trialCost, cost_eq_zero hP hV hη hr hr1 hf.1 (bandEnd_pos hr e), ENNReal.ofReal_zero]
      by_contra hlt
      exact hk (mem_outerIndices (not_le.1 hlt) hx)
  have both : ∀ k : Fin 2 → ℤ, ∫⁻ x in meshSquare (tri m) k,
      ENNReal.ofReal (trialCost η r ν f x) ≤ ENNReal.ofReal (2 * (r ^ s * tri m ^ β)) := by
    intro k
    have hme := measurable_trialCost hS hη hr hr1 (bandEnd γ r true) hf.1
    calc _ ≤ ∫⁻ x in meshSquare (tri m) k, (ENNReal.ofReal (trialCost η r (bandEnd γ r true) f x) +
          ENNReal.ofReal (trialCost η r (bandEnd γ r false) f x)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add
            (trialCost_nonneg _ _ ((by positivity : 0 ≤ r ^ γ).trans (bandEnd_mem hγ hr _).1) _ _)
            (trialCost_nonneg _ _ ((by positivity : 0 ≤ r ^ γ).trans (bandEnd_mem hγ hr _).1) _ _)]
          exact ENNReal.ofReal_le_ofReal
            (trialCost_le_ends η r (by positivity : 0 < r ^ γ) hν.1 hν.2 f x)
      _ ≤ _ := by
          rw [lintegral_add_left hme.ennreal_ofReal, two_mul,
            ENNReal.ofReal_add (by have := tri_pos m; positivity)
              (by have := tri_pos m; positivity)]
          exact add_le_add (each _ k) (each _ k)
  have hm3 : tri m ^ β ≤ 3 * l ^ β := by
    calc tri m ^ β ≤ (3 * l) ^ β := Real.rpow_le_rpow (tri_pos m).le hm2 hβ.1.le
      _ = 3 ^ β * l ^ β := Real.mul_rpow (by norm_num) hl0.le
      _ ≤ 3 ^ (1 : ℝ) * l ^ β := by gcongr; exacts [by norm_num, hβ.2.le]
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ ∑ k ∈ T, ∫⁻ x in meshSquare (tri m) k, ENNReal.ofReal (trialCost η r ν f x) :=
        (lintegral_mono_set hcov).trans (lintegral_biUnion_finset_le' _ _ _)
    _ ≤ ∑ _k ∈ T, ENNReal.ofReal (2 * (r ^ s * tri m ^ β)) := Finset.sum_le_sum fun k _ => both k
    _ = ENNReal.ofReal (T.card * (2 * (r ^ s * tri m ^ β))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hT' : (T.card : ℝ) ≤ 4 := by exact_mod_cast hT
        have := tri_pos m
        calc _ ≤ 4 * (2 * (r ^ s * (3 * l ^ β))) := by gcongr
          _ = _ := by ring

end BarrierAsm

open BarrierAsm

/-- **Proposition 3.3(ii)**. -/
theorem BarrierLocal.proof_of (hB : BarrierValues.Stmt) (hP : TrialPointwise.Stmt)
    (hV : FloodHeightValues.Stmt) (hT : TrialLocal.Stmt) (hS : TrialStream.Stmt)
    (hR : RingPositive.Stmt) (hH : StreamHolder.Stmt) (hN : CountMoments.Stmt)
    (hD : DimensionGtOne.Stmt) : BarrierLocal.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα η hη β₀ hβ₀ ξ hξ
  -- a larger exponent
  let β : ℝ := max β₀ (γ - ξ / 6)
  have hβ : β ∈ Ioo 0 γ := ⟨hβ₀.1.trans_le (le_max_left _ _), max_lt hβ₀.2 (by linarith)⟩
  have hβ1 : β ∈ Ioo (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans hγ.2⟩
  have hβξ : 6 * (γ - β) ≤ ξ := by have := le_max_right β₀ (γ - ξ / 6); simp only [β]; linarith
  have hββ : β₀ ≤ β := le_max_left _ _
  have hαγ := hD φ μ hφ hμ γ hγ α hα
  have hσ : 0 < 2 - γ - α - β := by linarith [hβ1.2]
  obtain ⟨p, hp, hring⟩ := hR φ μ hφ hμ γ hγ
  obtain ⟨M, hM, hhol⟩ := exists_holder hH hφ hμ hγ hβ (by positivity : 0 < p / 4)
  obtain ⟨C, hC, hloc⟩ := hT η hη γ hγ β hβ M hM
  obtain ⟨K, hK, hmom⟩ := hN φ μ hφ hμ γ hγ α hα (3 / 4) ⟨by norm_num, by norm_num⟩ 2 (by norm_num)
  -- the choice of `r₀`
  let u : ℝ := (3 : ℝ) ^ (-ξ)
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A : ℝ := 72 * (C ^ 2 * K) * (1 - u)⁻¹ * (1 - (3 : ℝ) ^ (-(2 - γ - α - β)))⁻¹
  obtain ⟨n₀, hn, hnp⟩ : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ A * u ^ n₀ ≤ p / 4 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ u) hu1).const_mul A
    rw [mul_zero] at h
    obtain ⟨n, h1, h2⟩ := ((h.eventually_le_const (by positivity : 0 < p / 4)).and
      (Filter.eventually_ge_atTop 3)).exists
    exact ⟨n, h2, h1⟩
  have hF : 2 * γ - (2 - γ - α) - ξ = excess γ α - ξ := by unfold excess; ring
  have h27 : ∀ i, tri (n₀ + i) ≤ 1 / 27 := fun i =>
    (tri_le_tri.2 (by omega : 3 ≤ n₀ + i)).trans (by norm_num [tri])
  let R := localEvent η γ (excess γ α - ξ) β M n₀
  refine ⟨C + 24, tri n₀, R, by positivity, tri_pos _, h27 0, fun f hf => hf.1,
    measurableSet_localEvent hS hη _ _ _ _ hn, fun z f g hfg => propext
      ⟨localEvent_of_inc hS hη hn hfg, localEvent_of_inc hS hη hn fun x hx => (hfg x hx).symm⟩,
    fun Ω _ P _ ψ hψ => ?_, fun f hf r hr hr0 => ?_⟩
  · -- the probability
    have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
    let B : ℕ → ℕ → (Fin 2 → ℤ) → Bool → Set Ω := fun i m j e =>
      {ω | m ≤ n₀ + i ∧ ψ ω ∈ ringEvent ∧ ψ ω ∈ holderSet β M ∧
        ψ ω ∉ goodSet η γ (excess γ α - ξ) β (n₀ + i) m j e}
    have hBle : ∀ i m j e, P (B i m j e) ≤ ENNReal.ofReal (C ^ 2 * K * tri (n₀ + i) ^ ξ *
        (tri m ^ (2 : ℝ) * tri m ^ (2 - γ - α - β))) := by
      intro i m j e
      by_cases hmn : m ≤ n₀ + i
      swap
      · rw [show B i m j e = ∅ from eq_empty_of_forall_notMem fun ω hω => hmn hω.1,
          measure_empty]
        exact bot_le
      refine measure_bad_le hC hK (tri_pos _) (tri_le_one _) (tri_pos m) hβξ P
        (I := fun ω => ∫⁻ h : ℝ,
          (armCount (ψ ω) (tri (n₀ + i)) (3 / 4) (meshSquare (tri m) j) h h : ℝ≥0∞) ^ 2)
        ((measurable_count _ _ _).comp hψm) (fun ω hω => ?_) ?_
      · obtain ⟨-, h1, h2, h3⟩ := hω
        have h4 := ((hloc _ h1 h2 _ (isTriadic_tri _) (h27 i)).2 _
          (bandEnd_mem hγ.1 (tri_pos _) e)).2 _ (isTriadic_tri m) (tri_le_tri.2 hmn)
          (tri_le_one m) j
        rw [hF]
        refine le_trans ?_ h4
        by_contra hlt
        exact h3 ⟨h1, (not_le.1 hlt).le⟩
      · refine (hmom Ω P ψ hψ _ (isTriadic_tri _) ((h27 i).trans (by norm_num)) _ _
          (tri_le_tri.2 hmn) (tri_le_one m)).trans (le_of_eq ?_)
        congr 1; push_cast; congr 2; ring
    have hU := measure_iUnion_bad P n₀ B (by positivity) hξ hσ hBle
    have hcov : {ω | ψ ω ∈ ringEvent} ⊆ {ω | ψ ω ∈ R} ∪ ({ω | ψ ω ∉ holderSet β M} ∪
        ⋃ i, ⋃ m, ⋃ j ∈ outerIndices m, ⋃ e, B i m j e) := by
      intro ω hω
      by_cases h1 : ψ ω ∈ holderSet β M
      swap
      · exact Or.inr (Or.inl h1)
      by_cases h2 : ψ ω ∈ R
      · exact Or.inl h2
      refine Or.inr (Or.inr ?_)
      by_contra hno
      simp only [mem_iUnion, not_exists] at hno
      refine h2 ⟨hω, h1, fun i m hm j hj e => ?_⟩
      by_contra h3
      exact hno i m j hj e ⟨hm, hω, h1, h3⟩
    have hsum : P {ω | ψ ω ∈ ringEvent} ≤
        P {ω | ψ ω ∈ R} + 2⁻¹ * P {ω | ψ ω ∈ ringEvent} := by
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
      gcongr
      refine (measure_union_le _ _).trans ((add_le_add (hhol Ω P ψ hψ)
        (hU.trans (ENNReal.ofReal_le_ofReal hnp))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show p / 4 + p / 4 = 2⁻¹ * p by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      gcongr
      exact hring Ω P ψ hψ
    have hhalf : 2⁻¹ * P {ω | ψ ω ∈ ringEvent} + 2⁻¹ * P {ω | ψ ω ∈ ringEvent} =
        P {ω | ψ ω ∈ ringEvent} := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    change 2⁻¹ * P {ω | ψ ω ∈ ringEvent} ≤ P {ω | ψ ω ∈ R}
    rw [← ENNReal.add_le_add_iff_right (a := 2⁻¹ * P {ω | ψ ω ∈ ringEvent})
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), hhalf]
    exact hsum
  · -- the bounds on the event
    obtain ⟨n, rfl⟩ := exists_nat_of_triadic hr (hr0.trans (tri_le_one _))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (tri_le_tri.1 hr0)
    change HasLocalCost γ (excess γ α) β₀ ξ (C + 24) f (tri (n₀ + i)) _ _
    have hr1 := h27 i
    have hrp := tri_pos (n₀ + i)
    obtain ⟨h1, h2⟩ := hloc f hf.1 hf.2.1 _ (isTriadic_tri _) hr1
    have hpair := hB η hη _ hrp hr1 f hf.1
    have hband : ∀ ν ∈ band γ (tri (n₀ + i)), ν ∈ Icc (tri (n₀ + i) ^ γ)
        ((3 * tri (n₀ + i)) ^ γ) := fun ν hν => ⟨hν.1, hν.2.le⟩
    refine ⟨fun x y => ?_, fun ν hν z l hl hl1 => ?_, fun ν hν x => ?_⟩
    · rcases le_total ‖x - y‖ 1 with h | h
      · refine (h1 x y).trans ?_
        have h3 : ‖x - y‖ ^ β ≤ ‖x - y‖ ^ β₀ :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hβ₀.1.le hββ
        gcongr
        linarith
      · have h3 : 1 ≤ ‖x - y‖ ^ β₀ := Real.one_le_rpow h hβ₀.1.le
        have h4 : |trialV η (tri (n₀ + i)) f x - trialV η (tri (n₀ + i)) f y| ≤ 1 := by
          have h5 := hpair.mem_Icc x
          have h6 := hpair.mem_Icc y
          rw [abs_le]
          exact ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
        calc _ ≤ (1 : ℝ) := h4
          _ ≤ (C + 24) * 1 := by linarith
          _ ≤ _ := by gcongr
    · have hl0 := hrp.trans_le hl
      have h3 := lintegral_square_le hP hV hS hη hγ.1 hβ1 hn hf i (hband ν hν) z hl hl1
      have hν0 : 0 ≤ ν := (by positivity : (0 : ℝ) ≤ tri (n₀ + i) ^ γ).trans hν.1
      refine (setIntegral_le_of_lintegral (trialCost_nonneg _ _ hν0 f) (by positivity) h3).trans ?_
      have h4 : l ^ β ≤ l ^ β₀ := Real.rpow_le_rpow_of_exponent_ge hl0 hl1 hββ
      gcongr
      linarith
    · refine ((h2 ν (hband ν hν)).1 x).trans ?_
      have h3 : tri (n₀ + i) ^ (4 * β - γ - 2) ≤ tri (n₀ + i) ^ (3 * γ - 2 - ξ) :=
        Real.rpow_le_rpow_of_exponent_ge hrp (tri_le_one _) (by linarith [hβ.2])
      gcongr
      linarith

end PlanarASD
