module

public import PlanarASD.Statements.Background.Gauss.Noise
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Field.Products
public import PlanarASD.Statements.Field.Stream
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.Interval.Finset.Box
import PlanarASD.Proofs.Field.AssemblyProducts

/-! # The product inequality for squares

Proof of `ProductSquares.Stmt` (Lemma 4.7(ii)). The sum of `|m - m'|^(-θ)` over
`n` points `m'` of the lattice is at most `33 n^(1 - θ/2)`; the paper compares with the sum over the
`n` points nearest to `m`. Separated points are put into different cells of a lattice. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-- The maximum norm of a lattice point. -/
@[expose] def latticeNorm (x : ℤ × ℤ) : ℕ := max x.1.natAbs x.2.natAbs

theorem latticeNorm_pos {x : ℤ × ℤ} (h : x ≠ 0) : 0 < latticeNorm x := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply h
  simp only [latticeNorm] at h0
  ext <;> simp <;> omega

private theorem sum_near (S : Finset (ℤ × ℤ)) (T : ℕ) :
    ∑ x ∈ S with latticeNorm x ∈ Finset.Icc 1 T, (T : ℝ) / latticeNorm x ≤ 8 * (T : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := latticeNorm) (t := Finset.Icc 1 T)
    fun x hx => (Finset.mem_filter.1 hx).2]
  have key : ∀ D ∈ Finset.Icc 1 T,
      ∑ x ∈ S.filter (fun x => latticeNorm x ∈ Finset.Icc 1 T) with latticeNorm x = D,
        (T : ℝ) / latticeNorm x ≤ 8 * T := by
    intro D hD
    have hD0 : D ≠ 0 := by have := (Finset.mem_Icc.1 hD).1; omega
    have hD1 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
      nsmul_eq_mul]
    have hc : ((S.filter fun x => latticeNorm x ∈ Finset.Icc 1 T).filter
        fun x => latticeNorm x = D).card ≤ 8 * D := by
      rw [← Int.card_box hD0]
      exact Finset.card_le_card fun x hx => Int.mem_box.2 (Finset.mem_filter.1 hx).2
    calc _ ≤ ((8 * D : ℕ) : ℝ) * (T / D) := by gcongr
      _ = 8 * T := by push_cast; field_simp
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

/-- The sum of the correlations of `n` lattice points, proof of Lemma 4.7. -/
theorem lattice_sum_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (ℤ × ℤ)} (hS : S.card ≤ n) :
    ∑ x ∈ S, (if x = 0 then 0 else (latticeNorm x : ℝ) ^ (-θ)) ≤ 33 * (n : ℝ) ^ (1 - θ / 2) := by
  set T := n.sqrt + 1 with hT
  have hT0 : (0 : ℝ) < T := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT1 : (n : ℝ) ≤ (T : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hT2 : (T : ℝ) ^ 2 ≤ 4 * n := by
    have a : 1 ≤ n.sqrt := Nat.sqrt_pos.2 hn
    have b : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
    exact_mod_cast (show (n.sqrt + 1) ^ 2 ≤ 4 * n by nlinarith)
  have pt : ∀ x : ℤ × ℤ, (if x = 0 then 0 else (latticeNorm x : ℝ) ^ (-θ)) ≤
      (T : ℝ) ^ (-θ) *
        (1 + if latticeNorm x ∈ Finset.Icc 1 T then (T : ℝ) / latticeNorm x else 0) := by
    intro x
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      split_ifs <;> positivity
    rw [ite_eq_right hx]
    have hd := latticeNorm_pos hx
    have hd' : (0 : ℝ) < latticeNorm x := by exact_mod_cast hd
    by_cases hxT : latticeNorm x ≤ T
    · rw [ite_eq_left (Finset.mem_Icc.2 ⟨hd, hxT⟩)]
      have hge : 1 ≤ (T : ℝ) / latticeNorm x := (one_le_div hd').2 (by exact_mod_cast hxT)
      calc (latticeNorm x : ℝ) ^ (-θ) = (T : ℝ) ^ (-θ) * ((T : ℝ) / latticeNorm x) ^ θ := by
            rw [Real.div_rpow hT0.le hd'.le, Real.rpow_neg hT0.le, Real.rpow_neg hd'.le]
            field_simp
        _ ≤ (T : ℝ) ^ (-θ) * ((T : ℝ) / latticeNorm x) ^ (1 : ℝ) := by gcongr
        _ ≤ _ := by rw [Real.rpow_one]; gcongr; linarith
    · rw [ite_eq_right fun h => hxT (Finset.mem_Icc.1 h).2, add_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos hT0 (by exact_mod_cast (not_le.1 hxT).le) (by linarith)
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter]
  have hTn : (T : ℝ) ^ (-θ) ≤ (n : ℝ) ^ (-(θ / 2)) := by
    calc (T : ℝ) ^ (-θ) = ((T : ℝ) ^ 2) ^ (-(θ / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hn0 hT1 (by linarith)
  have hs := sum_near S T
  have hS' : (S.card : ℝ) ≤ n := by exact_mod_cast hS
  calc _ ≤ (n : ℝ) ^ (-(θ / 2)) * (33 * n) := by
        refine mul_le_mul hTn ?_ (by positivity) (by positivity)
        rw [nsmul_eq_mul, mul_one]
        linarith
    _ = 33 * (n : ℝ) ^ (1 - θ / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]; ring

/-- The same for an injective family, around one of its points. -/
theorem lattice_family_sum_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {m : Fin n → ℤ × ℤ} (hm : Function.Injective m) (i : Fin n) :
    ∑ j, (if i = j then 0 else (latticeNorm (m i - m j) : ℝ) ^ (-θ)) ≤
      33 * (n : ℝ) ^ (1 - θ / 2) := by
  have hinj : Function.Injective fun j => m i - m j := fun j j' h => hm (sub_right_injective h)
  have h := lattice_sum_le h0 h1 hn (S := Finset.univ.image fun j => m i - m j)
    (Finset.card_image_le.trans (by simp))
  rw [Finset.sum_image fun _ _ _ _ h => hinj h] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij, ite_eq_right (sub_ne_zero.2 (hm.ne hij))]

private theorem latticeNorm_neg (x y : ℤ × ℤ) : latticeNorm (x - y) = latticeNorm (y - x) := by
  simp only [latticeNorm, Prod.fst_sub, Prod.snd_sub]
  omega

private theorem closedSquare_subset {z : Plane} {s : ℝ} (hs : 0 < s) :
    closedSquare z s ⊆ Metric.closedBall z s := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sqrt_le_left hs.le, Fin.sum_univ_two]
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Two squares whose centres have a distance of at least `10` sides. -/
private theorem hsLe_squares (hD : DecayOfCorrelations.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc b (1 - b), ∀ (z y : Plane) (s : ℝ), 0 < s → 10 * s ≤ ‖z - y‖ →
      HSLe (incSpace μ γ φ z (closedSquare z s)) (incSpace μ γ φ y (closedSquare y s))
        (C * (‖z - y‖ / s) ^ (-min γ (1 - γ))) := by
  obtain ⟨C, hC, h⟩ := hD φ μ hφ hμ b hb
  refine ⟨C, hC, fun γ hγ z y s hs hzy => ?_⟩
  have hR : 0 < ‖z - y‖ := by linarith
  refine ((h γ hγ z y s _ hs hzy).2 s hs hzy rfl).mono (incSpace_mono (closedSquare_subset hs))
    (incSpace_mono (closedSquare_subset hs)) (by positivity) (le_of_eq ?_)
  congr 1
  rw [show s * s / ‖z - y‖ ^ 2 = ((‖z - y‖ / s) ^ 2)⁻¹ by field_simp,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast; ring

/-- Lemma 4.7(ii). -/
theorem ProductSquares.proof_of (hP : ProductInequality.Stmt) (hD : DecayOfCorrelations.Stmt)
    (hI : IncrementEvents.Stmt) : ProductSquares.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨C, hC, hdec⟩ := hsLe_squares hD hφ hμ hb
  refine ⟨1 + 33 * (3 * C + 10), by linarith, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ n F q hn hF
  set θ := min γ (1 - γ) with hθ
  have hθ0 : 0 < θ := lt_min (by linarith [hγ.1]) (by linarith [hγ.2])
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by linarith [hγ.2])
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 1 ≤ (n : ℝ) ^ (1 - θ / 2) := Real.one_le_rpow hn1 (by linarith)
  constructor
  · intro r m hr hm hdep hq
    let e : (Fin 2 → ℤ) → ℤ × ℤ := fun k => (k 0, k 1)
    have he : Function.Injective fun i => e (m i) := fun i j h => hm <| by
      simp only [e, Prod.mk.injEq] at h
      ext l; fin_cases l
      exacts [h.1, h.2]
    -- the distance of two centres
    have hdist : ∀ i j, r * latticeNorm (e (m i) - e (m j)) ≤
        ‖meshCentre r (m i) - meshCentre r (m j)‖ := by
      intro i j
      have hc : ∀ l, r * |((m i l - m j l : ℤ) : ℝ)| ≤
          ‖meshCentre r (m i) - meshCentre r (m j)‖ := fun l => by
        refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ l)
        simp only [meshCentre, PiLp.sub_apply, Real.norm_eq_abs]
        rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
        congr 1; push_cast; ring
      rcases max_choice (m i 0 - m j 0).natAbs (m i 1 - m j 1).natAbs with h | h <;>
        simp only [latticeNorm, e, Prod.fst_sub, Prod.snd_sub, h, Nat.cast_natAbs, Int.cast_abs]
      exacts [hc 0, hc 1]
    let ρ : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else
      (3 * C + 10) * (latticeNorm (e (m i) - e (m j)) : ℝ) ^ (-θ)
    refine product_le_of_regions hP hI hψ (fun i => meshCentre r (m i))
      (fun i => meshSquare r (m i)) ρ (le_trans ?_ hq) (fun i j => ?_) (fun i j => ?_)
      (fun i j => ?_) (fun i => ?_) F hF hdep
    · nlinarith
    · simp only [ρ, eq_comm (a := i), latticeNorm_neg (e (m i))]
    · simp only [ρ]; split_ifs <;> positivity
    · by_cases hij : i = j
      · exact .inl (by simp [ρ, hij])
      simp only [ρ, ite_eq_right hij]
      have hd := latticeNorm_pos (sub_ne_zero.2 (he.ne hij))
      set d := latticeNorm (e (m i) - e (m j)) with hd'
      have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hij' := hdist i j
      by_cases hfar : 10 * r ≤ ‖meshCentre r (m i) - meshCentre r (m j)‖
      · refine .inr ((hdec γ hγ _ _ r hr hfar).mono le_rfl le_rfl (by positivity) ?_)
        have : (d : ℝ) ≤ ‖meshCentre r (m i) - meshCentre r (m j)‖ / r := by
          rw [le_div_iff₀ hr]; linarith
        exact mul_le_mul (by linarith)
          (Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)) (by positivity)
          (by positivity)
      · refine .inl ?_
        have hd10 : (d : ℝ) ≤ 10 := by
          by_contra h
          nlinarith
        calc (1 : ℝ) = 10 * (10 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
          _ ≤ 10 * (d : ℝ) ^ (-1 : ℝ) := by
              gcongr 10 * ?_
              exact Real.rpow_le_rpow_of_nonpos (by linarith) hd10 (by norm_num)
          _ ≤ (3 * C + 10) * (d : ℝ) ^ (-θ) := by
              refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hd0 (by linarith)
    · have h := lattice_family_sum_le hθ0 hθ1 hn he i
      have hs : ∑ j, ρ i j = 1 + (3 * C + 10) *
          ∑ j, if i = j then 0 else (latticeNorm (e (m i) - e (m j)) : ℝ) ^ (-θ) := by
        rw [Finset.mul_sum, show (1 : ℝ) = ∑ j, if i = j then 1 else 0 by simp,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ρ]; split_ifs <;> simp
      rw [hs]
      have : 0 < 3 * C + 10 := by positivity
      nlinarith
  · intro s k z hs hk hz hdep hq
    have hk0 : 0 < k := by linarith
    have ht : 0 < k * s / 2 := by positivity
    set t := k * s / 2 with htdef
    let m : Fin n → ℤ × ℤ := fun i => (⌊z i 0 / t⌋, ⌊z i 1 / t⌋)
    -- the cells are smaller than the distances
    have hcoord : ∀ i j l, |z i l - z j l| ≤ ‖z i - z j‖ := fun i j l => by
      simpa using PiLp.norm_apply_le (z i - z j) l
    have hm : Function.Injective m := by
      intro i j h
      by_contra hij
      have h1 := hz i j hij
      simp only [m, Prod.mk.injEq] at h
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h.1
      have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h.2
      rw [← sub_div, abs_div, abs_of_pos ht, div_lt_one ht] at h2 h3
      have h4 : ‖z i - z j‖ ^ 2 < (k * s) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        have a := abs_nonneg (z i 0 - z j 0)
        have b := abs_nonneg (z i 1 - z j 1)
        have e : (k * s) ^ 2 = 4 * t ^ 2 := by rw [htdef]; ring
        rw [e]; nlinarith
      have : 0 < k * s := by positivity
      nlinarith [norm_nonneg (z i - z j)]
    have hdist : ∀ i j, i ≠ j →
        k * latticeNorm (m i - m j) ≤ 3 * (‖z i - z j‖ / s) := by
      intro i j hij
      have hc : ∀ l, |((⌊z i l / t⌋ - ⌊z j l / t⌋ : ℤ) : ℝ)| ≤ ‖z i - z j‖ / t + 1 := fun l => by
        have a1 := Int.floor_le (z i l / t)
        have a2 := Int.lt_floor_add_one (z i l / t)
        have a3 := Int.floor_le (z j l / t)
        have a4 := Int.lt_floor_add_one (z j l / t)
        have a5 : |z i l / t - z j l / t| ≤ ‖z i - z j‖ / t := by
          rw [← sub_div, abs_div, abs_of_pos ht]
          gcongr
          exact hcoord i j l
        rw [abs_le] at a5 ⊢
        push_cast
        constructor <;> linarith [a5.1, a5.2]
      have hN : (latticeNorm (m i - m j) : ℝ) ≤ ‖z i - z j‖ / t + 1 := by
        rcases max_choice (⌊z i 0 / t⌋ - ⌊z j 0 / t⌋).natAbs
          (⌊z i 1 / t⌋ - ⌊z j 1 / t⌋).natAbs with h | h <;>
          simp only [latticeNorm, m, Prod.fst_sub, Prod.snd_sub, h, Nat.cast_natAbs, Int.cast_abs]
        exacts [hc 0, hc 1]
      have h1 := hz i j hij
      have h2 : k ≤ ‖z i - z j‖ / s := by rwa [le_div_iff₀ hs]
      calc k * latticeNorm (m i - m j) ≤ k * (‖z i - z j‖ / t + 1) := by gcongr
        _ = 2 * (‖z i - z j‖ / s) + k := by rw [htdef]; field_simp
        _ ≤ _ := by linarith
    let ρ : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else
      (3 * C * k ^ (-θ)) * (latticeNorm (m i - m j) : ℝ) ^ (-θ)
    refine product_le_of_regions hP hI hψ z (fun i => closedSquare (z i) s) ρ
      (le_trans ?_ hq) (fun i j => ?_) (fun i j => ?_)
      (fun i j => ?_) (fun i => ?_) F hF hdep
    · have : 0 ≤ (1 + 33 * (3 * C + 10)) * (n : ℝ) ^ (1 - θ / 2) * k ^ (-θ) := by positivity
      linarith
    · simp only [ρ, eq_comm (a := i), latticeNorm_neg (m i)]
    · simp only [ρ]; split_ifs <;> positivity
    · by_cases hij : i = j
      · exact .inl (by simp [ρ, hij])
      simp only [ρ, ite_eq_right hij]
      have hd := latticeNorm_pos (sub_ne_zero.2 (hm.ne hij))
      have hij' := hdist i j hij
      set d := latticeNorm (m i - m j) with hd'
      have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      refine .inr ((hdec γ hγ _ _ s hs ?_).mono le_rfl le_rfl (by positivity) ?_)
      · refine le_trans ?_ (hz i j hij)
        gcongr; linarith
      calc C * (‖z i - z j‖ / s) ^ (-θ) ≤ C * (k * d / 3) ^ (-θ) := by
            gcongr C * ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = C * (3 : ℝ) ^ θ * (k ^ (-θ) * (d : ℝ) ^ (-θ)) := by
            rw [Real.div_rpow (by positivity) (by norm_num),
              Real.mul_rpow (by positivity) (by positivity),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
            field_simp
        _ ≤ C * (3 : ℝ) ^ (1 : ℝ) * (k ^ (-θ) * (d : ℝ) ^ (-θ)) := by gcongr; norm_num
        _ = _ := by rw [Real.rpow_one]; ring
    · have h := lattice_family_sum_le hθ0 hθ1 hn hm i
      have hs : ∑ j, ρ i j = 1 + (3 * C * k ^ (-θ)) *
          ∑ j, if i = j then 0 else (latticeNorm (m i - m j) : ℝ) ^ (-θ) := by
        rw [Finset.mul_sum, show (1 : ℝ) = ∑ j, if i = j then 1 else 0 by simp,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ρ]; split_ifs <;> simp
      rw [hs]
      refine le_trans ?_ hq
      gcongr 1 + ?_
      calc _ ≤ 3 * C * k ^ (-θ) * (33 * (n : ℝ) ^ (1 - θ / 2)) := by gcongr
        _ = 33 * (3 * C) * (n : ℝ) ^ (1 - θ / 2) * k ^ (-θ) := by ring
        _ ≤ _ := by gcongr; linarith

end PlanarASD
