module

public import PlanarASD.Statements.Counting.Several
public import PlanarASD.Statements.Crossings.Quasi
import PlanarASD.Proofs.Counting.Several.Trees
import PlanarASD.Proofs.Counting.Several.Crossed
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Algebra.Order.Chebyshev

/-! # The moments of the larger count (`CountStar.Stmt`), proof of Proposition 3.2

The mesh squares are divided into classes of squares which are far from each other. The `m`-th
power of the number in one class is a sum over tuples of distinct squares, `ManySquares` bounds each
term, and the sum over a tree is taken leaf by leaf. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Several

/-- The product over the edges of a tree, with the weights of pairs of distinct squares. -/
private theorem treeWeight_edges {n : ℕ} {ι : Type*} [DecidableEq ι] (τ : SimpleGraph (Fin n))
    [DecidableRel τ.Adj] (q : Fin n → ι) (inj : Function.Injective q) (v : ι → ι → ℝ)
    (v0 : ∀ x y, 0 ≤ v x y) (W : ι → ι → ℝ≥0∞)
    (hW : ∀ x y, x ≠ y → W x y = ENNReal.ofReal (v x y)) (symm : ∀ x y, W x y = W y x) :
    ENNReal.ofReal (treeWeight τ fun i j => v (q i) (q j)) =
      ∏ e ∈ τ.edgeFinset, Sym2.lift ⟨fun i j => W (q i) (q j), fun _ _ => symm _ _⟩ e := by
  have tw : (treeWeight τ fun i j => v (q i) (q j)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ τ.Adj p.1 p.2),
        v (q p.1) (q p.2) := by
    unfold treeWeight
    congr 1
    exact Finset.ext fun p => by simp
  rw [tw, ENNReal.ofReal_prod_of_nonneg fun _ _ => v0 _ _]
  refine Finset.prod_nbij (fun p => s(p.1, p.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    (fun e he => ?_) fun p hp => ?_
  · rw [SimpleGraph.mem_edgeFinset]
    exact (Finset.mem_filter.1 hp).2.2
  · have h1 := (Finset.mem_filter.1 hp).2.1
    have h2 := (Finset.mem_filter.1 hp').2.1
    rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext a b
    · rw [a, b] at h1
      exact absurd h1 h2.asymm
  · induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with h | h
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, he⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, he.symm⟩, Sym2.eq_swap⟩
  · have h := (Finset.mem_filter.1 hp).2.1
    exact (hW _ _ (inj.ne h.ne)).symm

/-- The centres of two mesh squares are at least as far apart as their indices. -/
private theorem le_norm_centre {r : ℝ} (hr : 0 ≤ r) (x y : Fin 2 → ℤ) (i : Fin 2) :
    r * (y i - x i).natAbs ≤ ‖meshCentre r x - meshCentre r y‖ := by
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (meshCentre r x - meshCentre r y) i)
  have e : (meshCentre r x - meshCentre r y) i = r * ((x i : ℝ) - y i) := by
    simp only [meshCentre, PiLp.sub_apply]
    ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr, abs_sub_comm, Nat.cast_natAbs,
    Int.cast_abs, Int.cast_sub]

/-- A mesh square inside a square of side `l` has its index in a box, and its centre near the
centre. -/
private theorem inside_square {r l : ℝ} (hr : 0 < r) {z : Plane} {k : Fin 2 → ℤ}
    (h : meshSquare r k ⊆ closedSquare z l) (i : Fin 2) :
    ⌈(z i - l / 2) / r⌉ ≤ k i ∧ k i < ⌈(z i - l / 2) / r⌉ + ⌊l / r⌋₊ ∧
      |meshCentre r k i - z i| ≤ l / 2 := by
  have corner : ∀ c : ℝ, (c = 0 ∨ c = 1) →
      |r * (k i + c) - z i| ≤ l / 2 := by
    intro c hc
    have mem : (WithLp.toLp 2 fun j => r * (k j + c) : Plane) ∈ meshSquare r k := by
      intro j
      change |r * (k j + c) - r * (k j + 1 / 2)| ≤ r / 2
      rw [← mul_sub, abs_mul, abs_of_pos hr]
      have : |(k j : ℝ) + c - (k j + 1 / 2)| = 1 / 2 := by
        rcases hc with rfl | rfl
        · rw [show (k j : ℝ) + 0 - (k j + 1 / 2) = -(1 / 2) by ring, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        · rw [show (k j : ℝ) + 1 - (k j + 1 / 2) = 1 / 2 by ring,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [this]
      linarith
    exact h mem i
  have h0 := abs_le.1 (corner 0 (Or.inl rfl))
  have h1 := abs_le.1 (corner 1 (Or.inr rfl))
  rw [add_zero] at h0
  have low : ⌈(z i - l / 2) / r⌉ ≤ k i := by
    rw [Int.ceil_le, div_le_iff₀ hr]
    linarith [h0.1]
  refine ⟨low, ?_, ?_⟩
  · have c := Int.le_ceil ((z i - l / 2) / r)
    have l0 : 0 ≤ l / r := by
      refine div_nonneg ?_ hr.le
      linarith [h0.1, h1.2, mul_add r (k i : ℝ) 1]
    have m : ((k i - ⌈(z i - l / 2) / r⌉ + 1 : ℤ) : ℝ) ≤ l / r := by
      rw [le_div_iff₀ hr]
      rw [div_le_iff₀ hr] at c
      push_cast
      nlinarith [h1.2]
    have : (k i - ⌈(z i - l / 2) / r⌉ + 1 : ℤ) ≤ ⌊l / r⌋ := Int.le_floor.2 m
    rw [← Int.natCast_floor_eq_floor l0] at this
    omega
  · have : meshCentre r k i = r * (k i + 1 / 2) := rfl
    rw [this, abs_le]
    constructor <;> linarith [h0.1, h1.2, mul_add r (k i : ℝ) 1, mul_add r (k i : ℝ) (1 / 2)]

/-- The class of a square: the residues of its index. -/
private def cls {K : ℕ} (K0 : 0 < K) (k : Fin 2 → ℤ) : Fin 2 → Fin K := fun i =>
  ⟨(k i % (K : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (k i) (b := (K : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos (k i) (b := (K : ℤ)) (by omega)
    omega⟩

private theorem far_of_cls {K : ℕ} (K0 : 0 < K) {x y : Fin 2 → ℤ} (h : cls K0 x = cls K0 y)
    (ne : x ≠ y) : ∃ i, K ≤ (y i - x i).natAbs := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨i, ?_⟩
  have e := congrArg Fin.val (congrFun h i)
  change (x i % (K : ℤ)).toNat = (y i % (K : ℤ)).toNat at e
  have h1 := Int.emod_nonneg (x i) (b := (K : ℤ)) (by omega)
  have h2 := Int.emod_nonneg (y i) (b := (K : ℤ)) (by omega)
  have e' : x i % (K : ℤ) = y i % (K : ℤ) := by omega
  have d : (K : ℤ) ∣ y i - x i := Int.ModEq.dvd e'
  have := Int.natAbs_dvd_natAbs.2 d
  rw [Int.natAbs_natCast] at this
  exact Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 (Ne.symm hi))) this

/-- The sum of `|z_x - z_y|^{-s}` over the squares `y ≠ x` of a box, proof of Proposition 3.2. -/
private theorem row_sum {r l s : ℝ} (hr : 0 < r) (hl : r ≤ l) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (S : Finset (Fin 2 → ℤ)) (x : Fin 2 → ℤ)
    (box : ∀ y ∈ S, ∀ i, (y i - x i).natAbs ≤ ⌊l / r⌋₊) :
    ∑ y ∈ S.erase x, ENNReal.ofReal (‖meshCentre r x - meshCentre r y‖ ^ (-s)) ≤
      ENNReal.ofReal (8 * r ^ (-s) * (l / r) ^ (2 - s)) := by
  set M := ⌊l / r⌋₊ with hM
  have l0 : 0 < l := hr.trans_le hl
  have Ml : (M : ℝ) ≤ l / r := Nat.floor_le (div_nonneg l0.le hr.le)
  set g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((r * j) ^ (-s)) with hg
  set f : (Fin 2 → ℤ) → ℤ × ℤ := fun k => (k 0, k 1) with hf
  have finj : Function.Injective f := fun a b h => by
    funext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  have step : ∀ y ∈ S.erase x,
      ENNReal.ofReal (‖meshCentre r x - meshCentre r y‖ ^ (-s)) ≤
        g (max ((f y).1 - (f x).1).natAbs ((f y).2 - (f x).2).natAbs) := by
    intro y hy
    have ne := (Finset.mem_erase.1 hy).1
    refine ENNReal.ofReal_le_ofReal ?_
    set j := max ((f y).1 - (f x).1).natAbs ((f y).2 - (f x).2).natAbs with hj
    have le : r * j ≤ ‖meshCentre r x - meshCentre r y‖ := by
      rcases max_choice ((f y).1 - (f x).1).natAbs ((f y).2 - (f x).2).natAbs with e | e
      · rw [hj, e]
        exact le_norm_centre hr.le x y 0
      · rw [hj, e]
        exact le_norm_centre hr.le x y 1
    have j0 : 0 < j := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      have : 0 < (y i - x i).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hi)
      fin_cases i
      · exact lt_of_lt_of_le this (le_max_left _ _)
      · exact lt_of_lt_of_le this (le_max_right _ _)
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hr (Nat.cast_pos.2 j0)) le (neg_nonpos.2 s0)
  refine (Finset.sum_le_sum step).trans ?_
  have img : (S.erase x).image f = (S.image f).erase (f x) := Finset.image_erase finj S x
  rw [← Finset.sum_image (g := f) (f := fun y : ℤ × ℤ =>
    g (max (y.1 - (f x).1).natAbs (y.2 - (f x).2).natAbs)) finj.injOn, img]
  refine (lattice_sum (S.image f) (f x) M g fun y hy _ => ?_).trans ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨box k hk 0, box k hk 1⟩
  have term : ∀ j ∈ Finset.Icc 1 M, ((8 * j : ℕ) : ℝ≥0∞) * g j ≤
      ENNReal.ofReal (8 * r ^ (-s) * (M : ℝ) ^ (1 - s)) := by
    intro j hj
    obtain ⟨j1, jM⟩ := Finset.mem_Icc.1 hj
    have j0 : (0 : ℝ) < j := Nat.cast_pos.2 j1
    rw [hg, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((8 * j : ℕ) : ℝ) * (r * j) ^ (-s) = 8 * r ^ (-s) * (j : ℝ) ^ (1 - s) := by
      rw [Real.mul_rpow hr.le j0.le, sub_eq_add_neg, Real.rpow_add j0, Real.rpow_one]
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow j0.le (Nat.cast_le.2 jM) (sub_nonneg.2 s1))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have M1 : 1 ≤ M := Nat.le_floor (by rwa [Nat.cast_one, one_le_div hr])
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 M1
  have e : (M : ℝ) * (8 * r ^ (-s) * (M : ℝ) ^ (1 - s)) = 8 * r ^ (-s) * (M : ℝ) ^ (2 - s) := by
    rw [show (2 : ℝ) - s = 1 + (1 - s) by ring, Real.rpow_add M0 1, Real.rpow_one]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow M0.le Ml (by linarith))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))

/-- The integrals over the stream and the height of a sum of indicators. -/
private theorem integral_sum {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Finset J) (c : ℝ≥0∞) (E : J → Set (Ω × ℝ)) (hE : ∀ x, MeasurableSet (E x))
    (F : Ω → ℝ → ℝ≥0∞) (hF : ∀ ω h, F ω h ≤ c * ∑ x ∈ T, (E x).indicator 1 (ω, h)) :
    ∫⁻ ω, ∫⁻ h : ℝ, F ω h ∂volume ∂P ≤
      c * ∑ x ∈ T, ∫⁻ ω, volume (Prod.mk ω ⁻¹' E x) ∂P := by
  have inner : ∀ ω, ∫⁻ h : ℝ, F ω h ≤ c * ∑ x ∈ T, volume (Prod.mk ω ⁻¹' E x) := by
    intro ω
    have m : ∀ x, Measurable fun h : ℝ => (E x).indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, h) :=
      fun x => (measurable_one.indicator (hE x)).comp measurable_prodMk_left
    refine (lintegral_mono (hF ω)).trans_eq ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun x _ => m x),
      lintegral_finsetSum _ fun x _ => m x]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    exact lintegral_indicator_one (measurable_prodMk_left (hE x))
  refine (lintegral_mono inner).trans_eq ?_
  have m : ∀ x, Measurable fun ω => volume (Prod.mk ω ⁻¹' E x) :=
    fun x => measurable_measure_prodMk_left (hE x)
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun x _ => m x),
    lintegral_finsetSum _ fun x _ => m x]

end Several

open Several

/-- Step `u.countstar`, proof of Proposition 3.2: the moments of the larger count. -/
theorem CountStar.proof_of (hM : ManySquares.Stmt) (hD : DimensionGtOne.Stmt) :
    CountStar.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ α hα ρ hρ m hm
  have αlt : α < 1 - γ := hD φ μ hφ hμ γ hγ α hα
  choose K₁ C₁ K1 C10 many using fun (n : ℕ) (hn : 1 ≤ n) =>
    hM φ μ hφ hμ γ hγ α hα n hn ρ hρ
  set K₂ : ℕ → ℝ := fun n => if h : 1 ≤ n then K₁ n h else 0 with hK₂
  set C₂ : ℕ → ℝ := fun n => if h : 1 ≤ n then C₁ n h else 0 with hC₂
  have K20 : ∀ n, 0 ≤ K₂ n := fun n => by
    simp only [hK₂]
    split_ifs with h
    exacts [le_trans zero_le_one (K1 n h), le_rfl]
  have C20 : ∀ n, 0 ≤ C₂ n := fun n => by
    simp only [hC₂]
    split_ifs with h
    exacts [(C10 n h).le, le_rfl]
  set K : ℕ := ⌈∑ n ∈ Finset.Icc 1 m, K₂ n⌉₊ + 1 with hK
  have K0 : 0 < K := Nat.succ_pos _
  set Sc : ℝ := ∑ n ∈ Finset.Icc 1 m, (Fintype.card (SimpleGraph (Fin n)) : ℝ) * C₂ n with hSc
  have Sc0 : 0 ≤ Sc := Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (C20 n)
  set W : ℝ := ((K : ℝ) ^ 2) ^ (m - 1) * (m : ℝ) ^ m with hW
  have W0 : 0 ≤ W := by positivity
  set C : ℝ := W * (K : ℝ) ^ 2 * Sc * 8 ^ (m - 1) + 1 with hC
  refine ⟨C, by positivity, ?_⟩
  intro Ω _ P _ ψ hψ r hr hr9 z l hrl hl1
  have r0 : 0 < r := by
    obtain ⟨n, rfl⟩ := hr
    positivity
  have l0 : 0 < l := r0.trans_le hrl
  have α0 : 0 ≤ α := exponent_nonneg hα P ψ hψ
  have ψm : Measurable ψ := by
    obtain ⟨_, -, h⟩ := hψ
    exact h.measurable
  set s : ℝ := γ + α with hs
  have s0 : 0 ≤ s := add_nonneg hγ.1.le α0
  have s1 : s ≤ 1 := by linarith
  have eD : 2 - γ - α = 2 - s := by rw [hs]; ring
  set M := ⌊l / r⌋₊ with hMdef
  set a : Fin 2 → ℤ := fun i => ⌈(z i - l / 2) / r⌉ with ha
  set S : Finset (Fin 2 → ℤ) := (Fintype.piFinset fun i => Finset.Ico (a i) (a i + M)).filter
    fun k => meshSquare r k ⊆ closedSquare z l with hS
  have memS : ∀ k, k ∈ S ↔ meshSquare r k ⊆ closedSquare z l := by
    intro k
    rw [hS, Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2
      ⟨(inside_square r0 h i).1, (inside_square r0 h i).2.1⟩
  set A : (Fin 2 → ℤ) → Ω → ℝ → Prop := fun k ω h =>
    HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ) with hA
  set E : (n : ℕ) → (Fin n → Fin 2 → ℤ) → Set (Ω × ℝ) := fun n q =>
    {p | ∀ j, A (q j) p.1 p.2} with hE
  have Em : ∀ n q, MeasurableSet (E n q) := by
    intro n q
    have e : E n q = ⋂ j, (fun p : Ω × ℝ => (ψ p.1, p.2 - 3 * r ^ γ, p.2 + 3 * r ^ γ)) ⁻¹'
        {t : C(Plane, ℝ) × ℝ × ℝ | HasArms t.1 r ρ (q j) t.2.1 t.2.2} := by
      ext p
      simp only [hE, hA, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [e]
    refine MeasurableSet.iInter fun j => (isOpen_hasArms r ρ (q j)).measurableSet.preimage ?_
    exact (ψm.comp measurable_fst).prodMk
      ((measurable_snd.sub_const _).prodMk (measurable_snd.add_const _))
  set I : (Fin 2 → Fin K) → (n : ℕ) → Finset (Fin n → Fin 2 → ℤ) := fun c n =>
    (Fintype.piFinset fun _ : Fin n => S.filter fun k => cls K0 k = c).filter
      Function.Injective with hI
  set J := (Finset.univ : Finset (Fin 2 → Fin K)).sigma fun c =>
    (Finset.Icc 1 m).sigma fun n => I c n with hJ
  have card2 : Fintype.card (Fin 2 → Fin K) = K ^ 2 := by simp
  -- the pointwise bound
  have point : ∀ ω h, (armCount (ψ ω) r ρ (closedSquare z l) (h - 3 * r ^ γ)
      (h + 3 * r ^ γ) : ℝ≥0∞) ^ m ≤
      ENNReal.ofReal W * ∑ x ∈ J, (E x.2.1 x.2.2).indicator 1 (ω, h) := by
    intro ω h
    set χ : (Fin 2 → ℤ) → ℕ := fun k => if A k ω h then 1 else 0 with hχ
    have count : armCount (ψ ω) r ρ (closedSquare z l) (h - 3 * r ^ γ) (h + 3 * r ^ γ) =
        ((∑ k ∈ S, χ k : ℕ) : ℕ∞) := by
      have e : {k : Fin 2 → ℤ | meshSquare r k ⊆ closedSquare z l ∧
          HasArms (ψ ω) r ρ k (h - 3 * r ^ γ) (h + 3 * r ^ γ)} =
          ↑(S.filter fun k => A k ω h) := by
        ext k
        rw [Finset.coe_filter]
        exact and_congr_left' (memS k).symm
      rw [armCount, e, Set.encard_coe_eq_coe_finsetCard, Finset.card_filter]
    have main : (∑ k ∈ S, χ k) ^ m ≤ (K ^ 2) ^ (m - 1) * m ^ m *
        ∑ x ∈ J, if ∀ j, A (x.2.2 j) ω h then 1 else 0 := by
      rw [← Finset.sum_fiberwise S (cls K0) χ]
      have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun c => ∑ k ∈ S with cls K0 k = c, χ k) (fun _ _ => Nat.zero_le _) (m - 1)
      rw [Nat.sub_add_cancel hm, Finset.card_univ, card2, Nat.cast_id] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      rw [hJ, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      refine (sum_pow_le_injective _ χ (fun k => ?_) hm).trans_eq ?_
      · simp only [hχ]
        split_ifs <;> omega
      rw [Finset.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [hχ, Finset.prod_boole, Finset.mem_univ, true_implies]
    rw [count, ENat.toENNReal_coe, ← Nat.cast_pow]
    refine (Nat.cast_le.2 main).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_sum, hW, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_mul, ENNReal.ofReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ j, A (x.2.2 j) ω h
    · rw [ite_eq_left hx, indicator_of_mem (show (ω, h) ∈ E x.2.1 x.2.2 from hx), Nat.cast_one,
        Pi.one_apply]
    · rw [ite_eq_right hx, indicator_of_notMem (show (ω, h) ∉ E x.2.1 x.2.2 from hx),
        Nat.cast_zero]
  refine (integral_sum P J (ENNReal.ofReal W) (fun x => E x.2.1 x.2.2) (fun x => Em _ _) _
    point).trans ?_
  -- the sum over the tuples
  set u : ℝ := r ^ s with hu
  set t : ℝ := (l / r) ^ (2 - s) with ht
  set X : ℝ := r ^ (-(2 - s)) * l ^ 2 with hX
  have u0 : 0 < u := Real.rpow_pos_of_pos r0 _
  have t1 : 1 ≤ t := Real.one_le_rpow (by rwa [one_le_div r0]) (by linarith)
  have X0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg r0.le _) (sq_nonneg _)
  have inv2 : X / u = (l / r) ^ 2 := by
    have : r ^ (-(2 - s)) = u / r ^ 2 := by
      rw [hu, ← Real.rpow_natCast r 2, ← Real.rpow_sub r0]
      congr 1
      push_cast
      ring
    rw [hX, this, div_pow]
    field_simp
  have row : 8 * r ^ (-s) * (l / r) ^ (2 - s) = 8 * t / u := by
    rw [Real.rpow_neg r0.le, ← hu, ← ht]
    ring
  set v : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun x y =>
    ‖meshCentre r x - meshCentre r y‖ ^ (-s) with hv
  set w : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ≥0∞ := fun x y =>
    if x = y then 0 else ENNReal.ofReal (v x y) with hw
  have wsymm : ∀ x y, w x y = w y x := fun x y => by
    simp only [hw, hv, eq_comm, norm_sub_rev]
  have Scard : (Fintype.card S : ℝ≥0∞) ≤ ENNReal.ofReal (X / u) := by
    have h1 : S.card ≤ M ^ 2 := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico, Int.card_Ico, sq]
      congr 1 <;> omega
    rw [Fintype.card_coe, inv2, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have Ml : (M : ℝ) ≤ l / r := Nat.floor_le (div_nonneg l0.le r0.le)
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) Ml 2
  have hB : ∀ x : S, ∑ y : S, w x.1 y.1 ≤ ENNReal.ofReal (8 * t / u) := by
    intro x
    rw [Finset.sum_coe_sort S fun y => w x.1 y, ← Finset.sum_erase S (a := x.1) (by simp [hw])]
    rw [Finset.sum_congr rfl fun y hy => show w x.1 y = ENNReal.ofReal (v x.1 y) from
      ite_eq_right (Finset.ne_of_mem_erase hy).symm, ← row]
    refine row_sum r0 hrl s0 s1 S x.1 fun y hy i => ?_
    have h1 := inside_square r0 ((memS y).1 hy) i
    have h2 := inside_square r0 ((memS x.1).1 x.2) i
    rw [← hMdef] at h1 h2
    omega
  have each : ∀ c : Fin 2 → Fin K, ∀ n ∈ Finset.Icc 1 m,
      ∑ q ∈ I c n, ∫⁻ ω, volume (Prod.mk ω ⁻¹' E n q) ∂P ≤
        ENNReal.ofReal ((Fintype.card (SimpleGraph (Fin n)) : ℝ) * C₂ n *
          (8 ^ (m - 1) * X * t ^ (m - 1))) := by
    intro c n hn
    obtain ⟨n1, nm⟩ := Finset.mem_Icc.1 hn
    set T : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun τ => τ.IsTree with hT
    set Pw : SimpleGraph (Fin n) → (Fin n → Fin 2 → ℤ) → ℝ≥0∞ := fun τ q =>
      ∏ e ∈ τ.edgeFinset, Sym2.lift ⟨fun i j => w (q i) (q j), fun _ _ => wsymm _ _⟩ e with hPw
    have C2n : C₂ n = C₁ n n1 := by simp only [hC₂, dite_eq_left n1]
    have KK : K₁ n n1 ≤ K := by
      have h1 : K₂ n ≤ ∑ n ∈ Finset.Icc 1 m, K₂ n :=
        Finset.single_le_sum (fun i _ => K20 i) hn
      have h2 : K₂ n = K₁ n n1 := by simp only [hK₂, dite_eq_left n1]
      rw [← h2]
      refine h1.trans ((Nat.le_ceil _).trans ?_)
      rw [hK]
      exact_mod_cast Nat.le_succ _
    have one : ∀ q ∈ I c n, ∫⁻ ω, volume (Prod.mk ω ⁻¹' E n q) ∂P ≤
        ENNReal.ofReal (C₂ n * u ^ n) * ∑ τ ∈ T, Pw τ q := by
      intro q hq
      obtain ⟨qS, inj⟩ := Finset.mem_filter.1 hq
      rw [Fintype.mem_piFinset] at qS
      have sep : ∀ i j, i ≠ j → K₁ n n1 * r ≤ ‖meshCentre r (q i) - meshCentre r (q j)‖ ∧
          ‖meshCentre r (q i) - meshCentre r (q j)‖ ≤ 2 := by
        intro i j ij
        obtain ⟨iS, ic⟩ := Finset.mem_filter.1 (qS i)
        obtain ⟨jS, jc⟩ := Finset.mem_filter.1 (qS j)
        obtain ⟨d, hd⟩ := far_of_cls K0 (ic.trans jc.symm) (inj.ne ij)
        constructor
        · refine le_trans ?_ (le_norm_centre r0.le (q i) (q j) d)
          rw [mul_comm r]
          exact mul_le_mul_of_nonneg_right (KK.trans (Nat.cast_le.2 hd)) r0.le
        · have co : ∀ e, ‖(meshCentre r (q i) - meshCentre r (q j)) e‖ ≤ 1 := by
            intro e
            have h1 := (inside_square r0 ((memS _).1 iS) e).2.2
            have h2 := (inside_square r0 ((memS _).1 jS) e).2.2
            have h3 := abs_sub_le (meshCentre r (q i) e) (z e) (meshCentre r (q j) e)
            rw [abs_sub_comm (z e)] at h3
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            linarith
          rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
          have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) (co 0)
          have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) (co 1)
          linarith
      obtain ⟨τ, hτ, bound⟩ := many n n1 Ω P ψ hψ r hr hr9 q sep
      have vol : ∀ ω, Prod.mk ω ⁻¹' E n q = {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (q i)
          (h - 3 * r ^ γ) (h + 3 * r ^ γ)} := fun ω => rfl
      simp only [vol]
      refine bound.trans ?_
      have tw0 : 0 ≤ C₁ n n1 * r ^ ((n : ℝ) * (γ + α)) :=
        mul_nonneg (C10 n n1).le (Real.rpow_nonneg r0.le _)
      have un : r ^ ((n : ℝ) * (γ + α)) = u ^ n := by
        rw [hu, ← Real.rpow_natCast (r ^ s), ← Real.rpow_mul r0.le, ← hs, mul_comm]
      rw [ENNReal.ofReal_mul tw0, C2n, ← un]
      refine mul_le_mul_right ?_ _
      have e : ENNReal.ofReal (treeWeight τ fun i j =>
          ‖meshCentre r (q i) - meshCentre r (q j)‖ ^ (-(γ + α))) = Pw τ q := by
        simp only [hPw]
        rw [← hs]
        exact treeWeight_edges τ q inj v (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) w
          (fun x y h => ite_eq_right h) wsymm
      rw [e]
      exact Finset.single_le_sum (f := fun τ => Pw τ q) (fun _ _ => zero_le)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩)
    have tree : ∀ τ ∈ T, ∑ q ∈ I c n, Pw τ q ≤
        ENNReal.ofReal (X / u * (8 * t / u) ^ (n - 1)) := by
      intro τ hτ
      have τt := (Finset.mem_filter.1 hτ).2
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 : ∑ q ∈ I c (k + 1), Pw τ q ≤
          ∑ q : Fin (k + 1) → S, Pw τ fun i => (q i).1 := by
        have sub : I c (k + 1) ⊆ Finset.univ.image fun (q : Fin (k + 1) → S) i => (q i).1 := by
          intro q hq
          have qS := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hq).1
          exact Finset.mem_image.2
            ⟨fun i => ⟨q i, (Finset.mem_filter.1 (qS i)).1⟩, Finset.mem_univ _, rfl⟩
        refine (Finset.sum_le_sum_of_subset sub).trans_eq (Finset.sum_image ?_)
        intro a _ b _ h
        funext i
        exact Subtype.ext (congrFun h i)
      refine h1.trans ?_
      have h2 := tree_sum (ι := S) (fun x y => w x.1 y.1) (fun _ _ => wsymm _ _)
        (ENNReal.ofReal (8 * t / u)) hB k τ τt
      refine h2.trans ((mul_le_mul_left Scard _).trans_eq ?_)
      rw [Nat.add_sub_cancel, ENNReal.ofReal_mul (div_nonneg X0 u0.le), ENNReal.ofReal_pow]
      exact div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans t1)) u0.le
    refine (Finset.sum_le_sum one).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_right (Finset.sum_le_sum tree) _).trans ?_
    have Cu : 0 ≤ C₂ n * u ^ n := mul_nonneg (C20 n) (pow_nonneg u0.le _)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul Cu]
    refine ENNReal.ofReal_le_ofReal ?_
    have cancel : u ^ n * (X / u * (8 * t / u) ^ (n - 1)) = 8 ^ (n - 1) * X * t ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, div_pow, mul_pow, pow_succ]
      field_simp
    have Tc : (T.card : ℝ) ≤ Fintype.card (SimpleGraph (Fin n)) :=
      Nat.cast_le.2 (Finset.card_le_univ _)
    have mono : 8 ^ (n - 1) * X * t ^ (n - 1) ≤ 8 ^ (m - 1) * X * t ^ (m - 1) := by
      have nm' : n - 1 ≤ m - 1 := by omega
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) nm') X0)
        (pow_le_pow_right₀ t1 nm') (pow_nonneg (zero_le_one.trans t1) _)
        (mul_nonneg (by positivity) X0)
    have e : C₂ n * u ^ n * ((T.card : ℝ) * (X / u * (8 * t / u) ^ (n - 1))) =
        ((T.card : ℝ) * C₂ n) * (8 ^ (n - 1) * X * t ^ (n - 1)) := by
      rw [← cancel]
      ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_right Tc (C20 n)) mono ?_
      (mul_nonneg (Nat.cast_nonneg _) (C20 n))
    exact mul_nonneg (mul_nonneg (by positivity) X0) (pow_nonneg (zero_le_one.trans t1) _)
  have B0 : 0 ≤ (8 : ℝ) ^ (m - 1) * X * t ^ (m - 1) :=
    mul_nonneg (mul_nonneg (by positivity) X0) (pow_nonneg (zero_le_one.trans t1) _)
  have total : ∑ x ∈ J, ∫⁻ ω, volume (Prod.mk ω ⁻¹' E x.2.1 x.2.2) ∂P ≤
      ENNReal.ofReal ((K : ℝ) ^ 2 * (Sc * (8 ^ (m - 1) * X * t ^ (m - 1)))) := by
    rw [hJ, Finset.sum_sigma]
    have cl : ∀ c ∈ (Finset.univ : Finset (Fin 2 → Fin K)),
        ∑ y ∈ (Finset.Icc 1 m).sigma (fun n => I c n),
          ∫⁻ ω, volume (Prod.mk ω ⁻¹' E y.1 y.2) ∂P ≤
        ENNReal.ofReal (Sc * (8 ^ (m - 1) * X * t ^ (m - 1))) := by
      intro c _
      rw [Finset.sum_sigma, hSc, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (C20 n)) B0]
      exact Finset.sum_le_sum fun n hn => each c n hn
    refine (Finset.sum_le_sum cl).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, card2, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  refine (mul_le_mul_right total _).trans ?_
  rw [← ENNReal.ofReal_mul W0, eD]
  refine ENNReal.ofReal_le_ofReal ?_
  have fin : r ^ (-((m : ℝ) * (2 - s))) * l ^ (2 + ((m : ℝ) - 1) * (2 - s)) =
      X * t ^ (m - 1) := by
    have m1 : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have e1 : r ^ (-((m : ℝ) * (2 - s))) =
        r ^ (-(2 - s)) * (r ^ (((m : ℝ) - 1) * (2 - s)))⁻¹ := by
      rw [← Real.rpow_neg r0.le, ← Real.rpow_add r0]
      congr 1
      ring
    have e2 : t ^ (m - 1) = l ^ (((m : ℝ) - 1) * (2 - s)) *
        (r ^ (((m : ℝ) - 1) * (2 - s)))⁻¹ := by
      rw [ht, ← Real.rpow_natCast, m1, ← Real.rpow_mul (div_nonneg l0.le r0.le), mul_comm (2 - s),
        Real.div_rpow l0.le r0.le, div_eq_mul_inv]
    rw [e1, e2, hX, Real.rpow_add l0, Real.rpow_two]
    ring
  rw [mul_assoc C, fin]
  have e : W * ((K : ℝ) ^ 2 * (Sc * (8 ^ (m - 1) * X * t ^ (m - 1)))) =
      (W * (K : ℝ) ^ 2 * Sc * 8 ^ (m - 1)) * (X * t ^ (m - 1)) := by ring
  rw [e, hC]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg X0 (pow_nonneg (zero_le_one.trans t1) _))

end PlanarASD
