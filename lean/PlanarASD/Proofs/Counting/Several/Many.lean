module

public import PlanarASD.Statements.Counting.Several
public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Statements.Crossings.Power
import PlanarASD.Proofs.Counting.Several.Groups
import PlanarASD.Proofs.Counting.Several.Tools
import PlanarASD.Proofs.Counting.Several.Crossed
import PlanarASD.Proofs.Counting.Several.Agree
import PlanarASD.Proofs.Counting.OneSquare.Pin
import PlanarASD.Proofs.Counting.OneSquare.Tail
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # Several squares at one height (`ManySquares.Stmt`), Lemma 7.4

For one square this is `OneSquare`. For more, the numbers `b = 2^n` with `b ≤ max ω < 2b` and the
square `a` of the largest roughness are chosen, the heights lie in an interval of length
`12 b r^γ`, and `GroupsCrossed` and `GroupsAgree` bound the probability of the two events. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Several

variable {m : ℕ} {z : Fin m → Plane} {r : ℝ} {𝒰 : Finset (Finset (Fin m))}
  {d D : Finset (Fin m) → ℝ} {L R : Finset (Fin m) → Finset (Fin m)}

/-- A group with `n` elements contains `n - 1` groups with at least two elements. -/
private theorem card_sub (h : IsTreeGrouping z r 𝒰 d D L R) {V : Finset (Fin m)} (hV : V ∈ 𝒰) :
    ((𝒰.filter fun U => 2 ≤ U.card).filter (· ⊆ V)).card + 1 = V.card := by
  induction V using Finset.strongInduction with
  | _ V ih =>
    have Vne := (h.nonempty V hV).card_pos
    by_cases h2 : 2 ≤ V.card
    swap
    · have : ((𝒰.filter fun U => 2 ≤ U.card).filter (· ⊆ V)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun U hU hUV => h2 ?_
        exact (Finset.mem_filter.1 hU).2.trans (Finset.card_le_card hUV)
      rw [this, Finset.card_empty]
      omega
    obtain ⟨⟨hL, sL⟩, hR, sR⟩ := parts_ssubset h hV h2
    obtain ⟨-, -, dis, hu, -⟩ := h.split V hV h2
    set N := 𝒰.filter fun U => 2 ≤ U.card with hN
    have e : N.filter (· ⊆ V) =
        insert V (N.filter (· ⊆ L V) ∪ N.filter (· ⊆ R V)) := by
      ext U
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hU, hUV⟩
        by_cases e : U = V
        · exact Or.inl e
        refine Or.inr ?_
        have hU' : U ∈ 𝒰 := (Finset.mem_filter.1 hU).1
        have UV : U ⊆ L V ∪ R V := hUV.trans hu.symm.le
        have no : ¬(L V ⊆ U ∧ R V ⊆ U) := fun ⟨h1, h3⟩ =>
          e (Finset.Subset.antisymm hUV (hu ▸ Finset.union_subset h1 h3))
        rcases h.nested U hU' _ hL with hdL | hsL | hsL
        · exact Or.inr ⟨hU, hdL.left_le_of_le_sup_left UV⟩
        · exact Or.inl ⟨hU, hsL⟩
        rcases h.nested U hU' _ hR with hdR | hsR | hsR
        · exact Or.inl ⟨hU, hdR.left_le_of_le_sup_right UV⟩
        · exact Or.inr ⟨hU, hsR⟩
        · exact absurd ⟨hsL, hsR⟩ no
      · rintro (rfl | ⟨hU, hs⟩ | ⟨hU, hs⟩)
        · exact ⟨Finset.mem_filter.2 ⟨hV, h2⟩, subset_rfl⟩
        · exact ⟨hU, hs.trans sL.subset⟩
        · exact ⟨hU, hs.trans sR.subset⟩
    have out : V ∉ N.filter (· ⊆ L V) ∪ N.filter (· ⊆ R V) := by
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
      exact ⟨fun _ => sL.not_subset, fun _ => sR.not_subset⟩
    have dj : Disjoint (N.filter (· ⊆ L V)) (N.filter (· ⊆ R V)) := by
      refine Finset.disjoint_left.2 fun U h1 h3 => ?_
      rw [Finset.mem_filter] at h1 h3
      obtain ⟨i, hi⟩ := h.nonempty U (Finset.mem_filter.1 h1.1).1
      exact Finset.disjoint_left.1 dis (h1.2 hi) (h3.2 hi)
    have c1 := ih (L V) sL hL
    have c2 := ih (R V) sR hR
    have c3 := Finset.card_union_of_disjoint dis
    rw [hu] at c3
    rw [e, Finset.card_insert_of_notMem out, Finset.card_union_of_disjoint dj]
    omega

/-- There are `m - 1` groups with at least two elements, proof of Lemma 7.4. -/
private theorem card_groups (h : IsTreeGrouping z r 𝒰 d D L R) :
    (𝒰.filter fun U => 2 ≤ U.card).card + 1 = m := by
  have := card_sub h h.univ_mem
  rwa [Finset.filter_true_of_mem fun U _ => Finset.subset_univ U, Finset.card_univ,
    Fintype.card_fin] at this

/-- The radii of the proof of Lemma 7.4 exist. -/
private theorem exists_radii {γ ρ K b : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hb : 0 < b)
    (d0 : ∀ U ∈ 𝒰, 0 < d U) (D0 : ∀ U ∈ 𝒰, 0 < D U) :
    ∃ s t, IsGroupRadii γ ρ K b 𝒰 d D s t := by
  have h3 : 1 < 3 := by norm_num
  have up : ∀ x : ℝ, 0 < x → IsTriadic ((3 : ℝ) ^ Int.clog 3 x) ∧ x ≤ (3 : ℝ) ^ Int.clog 3 x ∧
      (3 : ℝ) ^ Int.clog 3 x < 3 * x := by
    intro x hx
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · exact_mod_cast Int.self_le_zpow_clog h3 x
    have h1 : (3 : ℝ) ^ (Int.clog 3 x - 1) < x := by
      exact_mod_cast Int.zpow_pred_clog_lt_self h3 hx
    rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at h1
    linarith
  have down : ∀ x : ℝ, 0 < x → IsTriadic ((3 : ℝ) ^ Int.log 3 x) ∧ (3 : ℝ) ^ Int.log 3 x ≤ x ∧
      x < 3 * (3 : ℝ) ^ Int.log 3 x := by
    intro x hx
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · exact_mod_cast Int.zpow_log_le_self h3 hx
    have h1 : x < (3 : ℝ) ^ (Int.log 3 x + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self h3 x
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at h1
    linarith
  refine ⟨fun U => (3 : ℝ) ^ Int.clog 3 (K * b ^ (1 / γ) * d U),
    fun U => (3 : ℝ) ^ Int.log 3 (if U = Finset.univ then ρ else K⁻¹ * D U), ?_, ?_, ?_⟩
  · intro U hU
    exact up _ (mul_pos (mul_pos hK (Real.rpow_pos_of_pos hb _)) (d0 U hU))
  · intro U hU ne
    simp only [ite_eq_right ne]
    exact down _ (mul_pos (inv_pos.2 hK) (D0 U hU))
  · simp only [↓reduceIte]
    exact down ρ hρ

private theorem crossing_anti {w : Plane} {s t p q : ℝ} (h : p ≤ q) :
    crossingAt w s t q ⊆ crossingAt w s t p := by
  have mono : ∀ A B : Set Plane, A ⊆ B → CrossesAnnulus A s t → CrossesAnnulus B s t := by
    rintro A B hAB ⟨c, h0, h1, hc⟩
    exact ⟨c, h0, h1, fun u => ⟨(hc u).1, (hc u).2.1, hAB (hc u).2.2⟩⟩
  intro f hf
  refine ⟨mono _ _ (fun x hx => ?_) hf.1, mono _ _ (fun x hx => ?_) hf.2⟩
  · exact lt_of_le_of_lt h hx
  · exact lt_of_lt_of_le hx (neg_le_neg h)

private theorem one_le_roughness {γ : ℝ} (f : Plane → ℝ) (hr : 0 < r) (k : Fin 2 → ℤ) :
    1 ≤ roughness γ f r k :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr.le _) Metric.diam_nonneg)

/-- The deterministic part of the proof of Lemma 7.4: if all squares have arms at the height `h`,
then both events occur for the largest roughness, and `h` lies near `f (z_a)`. -/
private theorem pointwise {γ ρ K : ℝ} {k : Fin m → Fin 2 → ℤ} (m2 : 2 ≤ m) (r0 : 0 < r)
    (K1 : 1 ≤ K) (K2 : 2 ≤ K) (Kρ : 2 / ρ ≤ K) (Km : (m : ℝ) ≤ K) (ρ0 : 0 < ρ) (γ0 : 0 < γ)
    (sep : ∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ ∧
      ‖meshCentre r (k i) - meshCentre r (k j)‖ ≤ 2)
    (hG : IsTreeGrouping (fun i => meshCentre r (k i)) r 𝒰 d D L R)
    (s t : ℕ → Finset (Fin m) → ℝ) (hR : ∀ n : ℕ, IsGroupRadii γ ρ K (2 ^ n) 𝒰 d D (s n) (t n))
    (f : C(Plane, ℝ)) (h₀ : ℝ)
    (arms : ∀ i, HasArms f r ρ (k i) (h₀ - 3 * r ^ γ) (h₀ + 3 * r ^ γ)) :
    ∃ (n : ℕ) (a : Fin m),
      f ∈ groupCross γ r (2 ^ n) k 𝒰 (s n) (t n) a ∩ groupHeights γ r (2 ^ n) k 𝒰 L R ∧
      {h : ℝ | ∀ i, HasArms f r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} ⊆
        Icc (f (meshCentre r (k a)) - 6 * 2 ^ n * r ^ γ)
          (f (meshCentre r (k a)) + 6 * 2 ^ n * r ^ γ) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have rg : 0 ≤ r ^ γ := Real.rpow_nonneg r0.le _
  obtain ⟨a, -, amax⟩ := Finset.exists_max_image Finset.univ
    (fun i => roughness γ f r (k i)) Finset.univ_nonempty
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near (one_le_roughness (γ := γ) f r0 (k a))
    (one_lt_two (α := ℝ))
  set b : ℝ := 2 ^ n with hb
  have b1 : 1 ≤ b := one_le_pow₀ one_le_two
  have small : ∀ i, roughness γ f r (k i) ≤ 2 * b := fun i => by
    refine (amax i (Finset.mem_univ _)).trans (n2.le.trans_eq ?_)
    rw [pow_succ, mul_comm]
  have near : ∀ h, (∀ i, HasArms f r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)) → ∀ i,
      |f (meshCentre r (k i)) - h| ≤ 6 * b * r ^ γ := by
    intro h harms i
    refine ((ArmsPin.proof f γ r ρ h (k i) r0 (harms i)).1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [small i]) rg
  refine ⟨n, a, ⟨⟨n1, fun U hU i hi _ hst => ?_⟩, fun U _ _ i _ _ j _ _ => ?_⟩, fun h hh => ?_⟩
  · have dU : r ≤ d U := le_inner hG r0 Km (fun i j hij => (sep i j hij).1) hU
    have X1 : 1 ≤ b ^ (1 / γ) := Real.one_le_rpow b1 (div_nonneg zero_le_one γ0.le)
    have s2 : 2 * r ≤ s n U := by
      refine le_trans ?_ ((hR n).inner U hU).2.1
      refine mul_le_mul (le_trans K2 ?_) dU r0.le (by positivity)
      exact le_mul_of_one_le_right (by linarith) X1
    have tρ : t n U ≤ ρ := by
      by_cases e : U = Finset.univ
      · rw [e]
        exact (hR n).outer_univ.2.1
      obtain ⟨j, hj⟩ : ∃ j, j ∉ U := by
        by_contra hall
        exact e (Finset.eq_univ_of_forall fun j => by_contra fun hj => hall ⟨j, hj⟩)
      have ij : i ≠ j := fun e => hj (e ▸ hi)
      have DU : D U ≤ 2 := (hG.outer_le_dist U hU i hi j hj).trans (sep i j ij).2
      refine ((hR n).outer U hU e).2.1.trans ?_
      rw [inv_mul_le_iff₀ (by linarith)]
      rw [div_le_iff₀ ρ0] at Kρ
      linarith
    have cr := (ArmsPin.proof f γ r ρ h₀ (k i) r0 (arms i)).2 (s n U) (t n U) s2 hst.le tρ
    refine crossing_anti (neg_le_neg ?_) cr
    exact mul_le_mul_of_nonneg_right (by linarith [small i]) rg
  · have h1 := abs_le.1 (near h₀ arms i)
    have h2 := abs_le.1 (near h₀ arms j)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := abs_le.1 (near h hh a)
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- The series over `b = 2^n` converges. -/
private theorem summable_dyadic (p c : ℝ) (hc : 0 < c) :
    Summable fun n : ℕ => (2 ^ n : ℝ) ^ p * Real.exp (-(c * (2 ^ n) ^ 2)) := by
  obtain ⟨q, hq⟩ := exists_nat_ge ((p + 1) / 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_two.mul_left ((q.factorial : ℝ) / c ^ q))
  set b : ℝ := 2 ^ n with hb
  have b1 : 1 ≤ b := one_le_pow₀ one_le_two
  have b0 : 0 < b := by positivity
  have x0 : 0 < c * b ^ 2 := by positivity
  have h1 : Real.exp (-(c * b ^ 2)) ≤ q.factorial / (c * b ^ 2) ^ q := by
    have := Real.pow_div_factorial_le_exp _ x0.le q
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact this
  have h2 : b ^ p ≤ b ^ (2 * q) / b := by
    rw [le_div_iff₀ b0, ← Real.rpow_natCast b (2 * q), ← Real.rpow_add_one b0.ne']
    refine Real.rpow_le_rpow_of_exponent_le b1 ?_
    rw [div_le_iff₀ two_pos] at hq
    push_cast
    linarith
  refine (mul_le_mul h2 h1 (Real.exp_nonneg _) (by positivity)).trans_eq ?_
  have e : b ^ (2 * q) = (b ^ 2) ^ q := pow_mul b 2 q
  have e2 : (1 / 2 : ℝ) ^ n = b⁻¹ := by rw [hb, one_div, inv_pow]
  rw [mul_pow, e, e2]
  field_simp

/-- The product of the two bounds, times the length of the interval of heights, proof of Lemma 7.4.
-/
private theorem term_eq {γ α b C1 C2 c : ℝ} (r0 : 0 < r) (b0 : 0 < b)
    (hG : IsTreeGrouping z r 𝒰 d D L R) (d0 : ∀ U ∈ 𝒰, 0 < d U) :
    12 * b * r ^ γ *
        (C1 * b ^ C1 * Real.exp (-(c * b ^ 2)) * r ^ ((m : ℝ) * α) *
          ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α)) *
        ∏ U ∈ 𝒰 with 2 ≤ U.card, C2 * b * (r / d U) ^ γ =
      12 * C1 * C2 ^ (m - 1) * (b ^ (C1 + m) * Real.exp (-(c * b ^ 2))) *
        (r ^ ((m : ℝ) * (γ + α)) * ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-(γ + α))) := by
  have card := card_groups hG
  set N := 𝒰.filter fun U => 2 ≤ U.card with hN
  have dN : ∀ U ∈ N, 0 < d U := fun U hU => d0 U (Finset.mem_filter.1 hU).1
  have cm : N.card = m - 1 := by omega
  have p2 : ∏ U ∈ N, C2 * b * (r / d U) ^ γ =
      (C2 * b) ^ (m - 1) * (r ^ γ) ^ (m - 1) * ∏ U ∈ N, d U ^ (-γ) := by
    have e : ∀ U ∈ N, C2 * b * (r / d U) ^ γ = (C2 * b) * r ^ γ * d U ^ (-γ) := fun U hU => by
      rw [Real.div_rpow r0.le (dN U hU).le, Real.rpow_neg (dN U hU).le]
      ring
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, mul_pow, cm]
  have dd : ∏ U ∈ N, d U ^ (-(γ + α)) = (∏ U ∈ N, d U ^ (-γ)) * ∏ U ∈ N, d U ^ (-α) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun U hU => ?_
    rw [← Real.rpow_add (dN U hU), neg_add]
  have bb : b ^ (C1 + m) = b ^ C1 * b ^ (m - 1) * b := by
    rw [Real.rpow_add b0, Real.rpow_natCast, mul_assoc, ← pow_succ]
    congr 2
    omega
  have rr : r ^ ((m : ℝ) * (γ + α)) = r ^ γ * (r ^ γ) ^ (m - 1) * r ^ ((m : ℝ) * α) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega, ← Real.rpow_natCast (r ^ γ),
      ← Real.rpow_mul r0.le, ← Real.rpow_add r0]
    congr 1
    ring
  rw [p2, dd, bb, rr, mul_pow]
  ring

/-- `ManySquares` for one square. -/
private theorem many_one (hO : OneSquare.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : IsCrossingExponent φ μ γ α) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 → ∀ k : Fin 1 → Fin 2 → ℤ,
      (∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ ∧
        ‖meshCentre r (k i) - meshCentre r (k j)‖ ≤ 2) →
      ∃ τ : SimpleGraph (Fin 1), τ.IsTree ∧
        ∫⁻ ω, volume {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} ∂P ≤
          ENNReal.ofReal (C * r ^ (((1 : ℕ) : ℝ) * (γ + α)) * treeWeight τ fun i j =>
            ‖meshCentre r (k i) - meshCentre r (k j)‖ ^ (-(γ + α))) := by
  obtain ⟨C, C0, h⟩ := hO φ μ hφ hμ γ hγ α hα ρ hρ 0
  refine ⟨1, C, le_rfl, C0, ?_⟩
  intro Ω _ P _ ψ hψ r hr hr9 k _
  refine ⟨⊥, ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩, ?_⟩
  have tw : ∀ w : Fin 1 → Fin 1 → ℝ, treeWeight (⊥ : SimpleGraph (Fin 1)) w = 1 := fun w => by
    classical
    refine Finset.prod_eq_one fun e he => ?_
    exact absurd (Subsingleton.elim e.1 e.2) (ne_of_lt (by
      simp only [Finset.mem_filter] at he
      exact he.2.1))
  rw [tw, mul_one, Nat.cast_one, one_mul]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h Ω P ψ hψ r hr hr9 (k 0))
  have set_eq : {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} =
      {h : ℝ | HasArms (ψ ω) r ρ (k 0) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} := by
    ext h
    exact Fin.forall_fin_one
  have om : MeasurableSet
      {h : ℝ | HasArms (ψ ω) r ρ (k 0) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} :=
    ((isOpen_hasArms r ρ (k 0)).preimage (show Continuous fun h : ℝ =>
      (ψ ω, h - 3 * r ^ γ, h + 3 * r ^ γ) by fun_prop)).measurableSet
  rw [set_eq]
  simp only [pow_zero, ENNReal.ofReal_one]
  exact (lintegral_indicator_one om).symm

end Several

open Several

/-- **Lemma 7.4**. -/
theorem ManySquares.proof_of (hO : OneSquare.Stmt) (hL : CrossingLayers.Stmt)
    (hP : CrossPower.Stmt) : ManySquares.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα m hm ρ hρ
  rcases eq_or_lt_of_le hm with rfl | m2
  · exact many_one hO hφ hμ hγ hα hρ
  replace m2 : 2 ≤ m := m2
  obtain ⟨K₁, -, hcross⟩ := GroupsCrossed.proof_of hL hP RoughnessTail.proof φ μ hφ hμ γ hγ α hα
    m m2 ρ hρ
  obtain ⟨K₂, -, hagree⟩ := GroupsAgree.proof φ μ hφ hμ γ hγ m m2 ρ hρ
  set K : ℝ := max (max K₁ K₂) (max (m : ℝ) (max 2 (2 / ρ))) with hK
  have KK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have KK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have Km : (m : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have K2 : 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Kρ : 2 / ρ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have K1 : 1 ≤ K := le_trans one_le_two K2
  obtain ⟨c, C1, c0, C10, hcross⟩ := hcross K KK₁
  obtain ⟨C2, C20, hagree⟩ := hagree K KK₂
  set g : ℕ → ℝ := fun n => (2 ^ n : ℝ) ^ (C1 + m) * Real.exp (-(c * (2 ^ n) ^ 2)) with hg
  have gs : Summable g := summable_dyadic _ _ c0
  have g0 : ∀ n, 0 ≤ g n := fun n => by positivity
  set A : ℝ := 12 * C1 * C2 ^ (m - 1) with hA
  have A0 : 0 < A := by positivity
  have S0 : 0 ≤ ∑' n, g n := tsum_nonneg g0
  refine ⟨K, m * A * (∑' n, g n) + 1, K1, by positivity, ?_⟩
  intro Ω _ P _ ψ hψ r hr _ k sep
  have r0 : 0 < r := by
    obtain ⟨n, rfl⟩ := hr
    positivity
  have sep1 : ∀ i j, i ≠ j → r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖ := fun i j hij =>
    (le_mul_of_one_le_left r0.le K1).trans (sep i j hij).1
  obtain ⟨𝒰, d, D, L, R, τ, hG, hτ, hw⟩ :=
    Groups.proof m (fun i => meshCentre r (k i)) r (by omega) r0 sep1
  refine ⟨τ, hτ, ?_⟩
  rw [← hw fun x => x ^ (-(γ + α))]
  have dr : ∀ U ∈ 𝒰, r ≤ d U := fun U hU =>
    le_inner hG r0 Km (fun i j hij => (sep i j hij).1) hU
  have d0 : ∀ U ∈ 𝒰, 0 < d U := fun U hU => r0.trans_le (dr U hU)
  have D0 : ∀ U ∈ 𝒰, 0 < D U := fun U hU => outer_pos hG r0 dr hU
  choose s t hR using fun n : ℕ => exists_radii (γ := γ) (b := 2 ^ n) hρ.1
    (lt_of_lt_of_le one_pos K1) (by positivity) d0 D0
  set Qr : ℝ := r ^ ((m : ℝ) * (γ + α)) * ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-(γ + α)) with hQ
  have Q0 : 0 ≤ Qr := mul_nonneg (Real.rpow_nonneg r0.le _) (Finset.prod_nonneg fun U hU =>
    Real.rpow_nonneg (d0 U (Finset.mem_filter.1 hU).1).le _)
  set E : ℕ → Fin m → Set Ω := fun n a =>
    {ω | ψ ω ∈ groupCross γ r (2 ^ n) k 𝒰 (s n) (t n) a ∩ groupHeights γ r (2 ^ n) k 𝒰 L R}
    with hE
  set c12 : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (12 * 2 ^ n * r ^ γ) with hc12
  have point : ∀ ω, volume {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (k i) (h - 3 * r ^ γ)
      (h + 3 * r ^ γ)} ≤ ∑' n, ∑ a, (toMeasurable P (E n a)).indicator (fun _ => c12 n) ω := by
    intro ω
    set S := {h : ℝ | ∀ i, HasArms (ψ ω) r ρ (k i) (h - 3 * r ^ γ) (h + 3 * r ^ γ)} with hS
    rcases S.eq_empty_or_nonempty with e | ⟨h₀, hh₀⟩
    · rw [e, measure_empty]
      exact zero_le
    obtain ⟨n, a, mem, sub⟩ := pointwise m2 r0 K1 K2 Kρ Km hρ.1 hγ.1 sep hG s t hR (ψ ω) h₀ hh₀
    refine le_trans ?_ (ENNReal.le_tsum n)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
    rw [indicator_of_mem (subset_toMeasurable P (E n a) mem)]
    refine (measure_mono sub).trans_eq ?_
    rw [Real.volume_Icc, hc12]
    congr 1
    ring
  have term : ∀ n a, c12 n * P (E n a) ≤ ENNReal.ofReal (A * Qr * g n) := by
    intro n a
    have b1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have b0 : (0 : ℝ) < 2 ^ n := by positivity
    have h1 := hagree Ω P ψ hψ r hr k sep 𝒰 d D L R hG (2 ^ n) b1 (s n) (t n) (hR n) a
    have h2 := hcross Ω P ψ hψ r hr k sep 𝒰 d D L R hG (2 ^ n) b1 (s n) (t n) (hR n) a
    have p1 : 0 ≤ ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) := Finset.prod_nonneg fun U hU =>
      Real.rpow_nonneg (d0 U (Finset.mem_filter.1 hU).1).le _
    have X0 : 0 ≤ C1 * (2 ^ n : ℝ) ^ C1 * Real.exp (-(c * (2 ^ n) ^ 2)) *
        r ^ ((m : ℝ) * α) * ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) := by
      have := Real.rpow_nonneg r0.le ((m : ℝ) * α)
      positivity
    have l0 : 0 ≤ 12 * (2 ^ n : ℝ) * r ^ γ := by
      have := Real.rpow_nonneg r0.le γ
      positivity
    refine (mul_le_mul_right (h1.trans (mul_le_mul_left h2 _)) _).trans_eq ?_
    rw [hc12]
    dsimp only
    rw [← ENNReal.ofReal_mul X0, ← ENNReal.ofReal_mul l0, ← mul_assoc,
      term_eq (C2 := C2) (C1 := C1) (c := c) (γ := γ) (α := α) r0 b0 hG d0]
    congr 1
    rw [hA, hg, hQ]
    ring
  refine (lintegral_mono point).trans ?_
  have meas : ∀ n a, Measurable ((toMeasurable P (E n a)).indicator fun _ => c12 n) :=
    fun n a => measurable_const.indicator (measurableSet_toMeasurable _ _)
  rw [lintegral_tsum fun n => (Finset.measurable_fun_sum _ fun a _ => meas n a).aemeasurable]
  have each : ∀ n, ∫⁻ ω, ∑ a, (toMeasurable P (E n a)).indicator (fun _ => c12 n) ω ∂P ≤
      ENNReal.ofReal (m * A * Qr * g n) := by
    intro n
    rw [lintegral_finsetSum _ fun a _ => meas n a]
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (A * Qr * g n))
      fun a _ => ?_).trans_eq ?_
    · rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact term n a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    congr 1
    ring
  refine (ENNReal.tsum_le_tsum each).trans ?_
  have mAQ : 0 ≤ (m : ℝ) * A * Qr := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) A0.le) Q0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg mAQ (g0 n)) (gs.mul_left _),
    tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (m * A * (∑' n, g n) + 1) * r ^ ((m : ℝ) * (γ + α)) *
      (∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-(γ + α))) = (m * A * Qr) * (∑' n, g n) + Qr := by
    rw [hQ]
    ring
  rw [e]
  exact le_add_of_nonneg_right Q0

end PlanarASD
