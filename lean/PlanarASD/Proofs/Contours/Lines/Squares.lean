module

public import PlanarASD.Proofs.Contours.Lines.Grid
public import PlanarASD.Proofs.Contours.Lines.Remaining
public import PlanarASD.Proofs.PDE.Means.LineSlices
public import PlanarASD.Defs.Narrow

/-! The grid of the proof of Proposition 9.2: a position of the grid at which the energies of `u` on
all sides of all squares are bounded by their averages, (9.9). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.CurveLines

open Means

lemma isCompact_square (z : Plane) (l : ℝ) : IsCompact (closedSquare z l) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedSquare z l)
    ((Metric.isBounded_closedBall (x := z) (r := |l| * 2)).subset fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h : ∀ i, ‖(x - z) i‖ ≤ |l| := by
    intro i
    have := hx i
    rw [Real.norm_eq_abs]
    change |x i - z i| ≤ |l|
    exact this.trans (by linarith [le_abs_self l, abs_nonneg l])
  have h2 : ‖x - z‖ ^ 2 ≤ (|l| * 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have a0 := pow_le_pow_left₀ (norm_nonneg _) (h 0) 2
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (h 1) 2
    nlinarith [sq_nonneg l]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

lemma convex_square (z : Plane) (l : ℝ) : Convex ℝ (openSquare z l) := by
  have e : openSquare z l = ⋂ i : Fin 2,
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i) ⁻¹' Ioo (z i - l / 2) (z i + l / 2) := by
    ext x
    simp only [openSquare, mem_ofPred_eq, mem_iInter, mem_preimage, PiLp.proj_apply, mem_Ioo,
      abs_lt]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [e]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).toLinearMap

/-- Iterated integrals over a closed square. -/
lemma lintegral_square {b : Fin 2 → ℝ} {Λ : ℝ} {z : Plane} {l : ℝ}
    (hb : ∀ i, b i = z i - l / 2) (hΛ : Λ = l) {F : Plane → ℝ≥0∞} (hF : Measurable F)
    (a : Fin 2) :
    ∫⁻ c in Icc (b a.rev) (b a.rev + Λ), ∫⁻ t in Icc (b a) (b a + Λ), F (linePt a c t) =
      ∫⁻ x in closedSquare z l, F x := by
  have pre : pt ⁻¹' closedSquare z l = Icc (b 0) (b 0 + Λ) ×ˢ Icc (b 1) (b 1 + Λ) := by
    ext q
    simp only [mem_preimage, closedSquare, mem_ofPred_eq, Fin.forall_fin_two, pt_apply_zero,
      pt_apply_one, mem_prod, mem_Icc, abs_le, hb, hΛ]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h := (measurePreserving_pt.restrict_preimage_emb measurableEmbedding_pt
    (closedSquare z l)).lintegral_comp_emb measurableEmbedding_pt F
  rw [pre] at h
  rw [← h, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have m : Measurable fun q : ℝ × ℝ => F (pt q) := hF.comp measurableEmbedding_pt.measurable
  have e0 : ∀ c t, linePt 0 c t = pt (t, c) := fun c t => by
    rw [pt_eq_vec]
    ext i
    fin_cases i <;> rfl
  have e1 : ∀ c t, linePt 1 c t = pt (c, t) := fun c t => by
    rw [pt_eq_vec]
    ext i
    fin_cases i <;> rfl
  fin_cases a
  · change ∫⁻ c in Icc (b 1) (b 1 + Λ), ∫⁻ t in Icc (b 0) (b 0 + Λ), F (linePt 0 c t) = _
    simp only [e0]
    exact (lintegral_prod_symm' _ m).symm
  · change ∫⁻ c in Icc (b 0) (b 0 + Λ), ∫⁻ t in Icc (b 1) (b 1 + Λ), F (linePt 1 c t) = _
    simp only [e1]
    exact (lintegral_prod _ m.aemeasurable).symm

/-- A square of side `ρ` of the grid: it lies in `Q(a/2)`, and on each of its sides the two
energies are bounded. -/
structure GoodSquare (z : Plane) (a ρ s B₁ B₂ : ℝ) (Uc : Plane → ℝ) (gc : Plane → Plane)
    (c : Plane) : Prop where
  sub : closedSquare c ρ ⊆ closedSquare z (1 - a)
  energy : ∀ e : Fin 2 × Bool, lineSeminormSq s (Icc (c e.1 - ρ / 2) (c e.1 + ρ / 2))
    (fun t => Uc (linePt e.1 (sideLevel c ρ e) t)) ≤ ENNReal.ofReal B₁
  grad : ∀ e : Fin 2 × Bool, ∫⁻ t in Icc (c e.1 - ρ / 2) (c e.1 + ρ / 2),
    ‖gc (linePt e.1 (sideLevel c ρ e) t)‖ₑ ^ 2 ≤ ENNReal.ofReal B₂

/-- The bounds for the energies on the lines, integrated over the position of the line. -/
lemma line_energies {s a CL S2 N2 : ℝ}
    {z : Plane} {Uc : Plane → ℝ} {gc : Plane → Plane} (gcm : Continuous gc)
    (hU : ∫⁻ c in Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 0 c t)) ≤ ENNReal.ofReal (CL * N2) ∧
      ∫⁻ c in Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 1 c t)) ≤ ENNReal.ofReal (CL * N2))
    (hg : ∫⁻ x in closedSquare z (1 - a), ‖gc x‖ₑ ^ 2 ≤ ENNReal.ofReal S2) (i : Fin 2) :
    let b : Fin 2 → ℝ := fun i => z i - (1 - a) / 2
    ∫⁻ c in Icc (b i.rev) (b i.rev + (1 - a)),
        lineSeminormSq s (Icc (b i) (b i + (1 - a))) (fun t => Uc (linePt i c t)) ≤
      ENNReal.ofReal (CL * N2) ∧
    ∫⁻ c in Icc (b i.rev) (b i.rev + (1 - a)),
        ∫⁻ t in Icc (b i) (b i + (1 - a)), ‖gc (linePt i c t)‖ₑ ^ 2 ≤ ENNReal.ofReal S2 := by
  intro b
  constructor
  · fin_cases i
    · exact hU.1
    · exact hU.2
  · have h := lintegral_square (b := b) (Λ := 1 - a) (z := z) (l := 1 - a) (fun _ => rfl) rfl
      (F := fun x => ‖gc x‖ₑ ^ 2) (gcm.enorm.measurable.pow_const 2) i
    exact h.le.trans hg

/-- The squares of the grid. -/
lemma exists_grid {s a ρ CL S2 N2 : ℝ} (a8 : a ≤ 1 / 8) (ρ0 : 0 < ρ)
    (ρa : ρ ≤ a / 4) (hCL : 0 ≤ CL) (N20 : 0 ≤ N2) (S20 : 0 ≤ S2)
    {z : Plane} {Uc : Plane → ℝ} {gc : Plane → Plane} (Ucc : Continuous Uc) (gcc : Continuous gc)
    (hU : ∫⁻ c in Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 0 c t)) ≤ ENNReal.ofReal (CL * N2) ∧
      ∫⁻ c in Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 1 c t)) ≤ ENNReal.ofReal (CL * N2))
    (hg : ∫⁻ x in closedSquare z (1 - a), ‖gc x‖ₑ ^ 2 ≤ ENNReal.ofReal S2) :
    ∃ (n : ℕ) (zc : (Fin 2 → Fin n) → Plane), (n : ℝ) ≤ ρ⁻¹ ∧
      (∀ x ∈ innerSquare z a, ∃ k, x ∈ closedSquare (zc k) ρ) ∧
      ∀ k, GoodSquare z a ρ s (3 * (CL * N2) / ρ) (3 * S2 / ρ) Uc gc (zc k) := by
  set Λ := 1 - a with hΛd
  have Λ0 : 0 < Λ := by rw [hΛd]; linarith
  set b : Fin 2 → ℝ := fun i => z i - Λ / 2 with hbd
  set E1 : Fin 2 → ℝ → ℝ≥0∞ := fun i c =>
    lineSeminormSq s (Icc (b i) (b i + Λ)) (fun t => Uc (linePt i c t)) with hE1
  set E2 : Fin 2 → ℝ → ℝ≥0∞ := fun i c =>
    ∫⁻ t in Icc (b i) (b i + Λ), ‖gc (linePt i c t)‖ₑ ^ 2 with hE2
  have E1m : ∀ i, Measurable (E1 i) := fun i =>
    measurable_lineSeminormSq (v := fun t c => Uc (linePt i c t))
      (Ucc.comp (continuous_linePt i)) _
  have E2m : ∀ i, Measurable (E2 i) := by
    intro i
    have m : Measurable fun q : ℝ × ℝ => ‖gc (linePt i q.1 q.2)‖ₑ ^ 2 :=
      ((gcc.comp ((continuous_linePt i).comp continuous_swap)).enorm.measurable).pow_const 2
    exact m.lintegral_prod_right'
  have ints : ∀ i : Fin 2, ∫⁻ c in Icc (b i.rev) (b i.rev + Λ), E1 i c ≤
      ENNReal.ofReal (CL * N2) ∧
      ∫⁻ c in Icc (b i.rev) (b i.rev + Λ), E2 i c ≤ ENNReal.ofReal S2 :=
    fun i => line_energies gcc hU hg i
  -- the position of the grid
  set m := ⌊Λ / ρ⌋₊ with hmd
  have mρ : (m : ℝ) * ρ ≤ Λ := by
    have := Nat.floor_le (div_nonneg Λ0.le ρ0.le)
    rwa [← hmd, le_div_iff₀ ρ0] at this
  have mρ' : Λ < (m : ℝ) * ρ + ρ := by
    have := Nat.lt_floor_add_one (Λ / ρ)
    rw [← hmd, div_lt_iff₀ ρ0] at this
    linarith
  have m2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ Λ / ρ := by
      rw [le_div_iff₀ ρ0, hΛd]
      linarith
    exact Nat.le_floor (by exact_mod_cast this)
  have off : ∀ j : Fin 2, ∃ σ ∈ Ico 0 ρ,
      (∑ k ∈ Finset.range m, E1 j.rev (b j + σ + k * ρ)) ≤ ENNReal.ofReal (3 * (CL * N2) / ρ) ∧
      (∑ k ∈ Finset.range m, E2 j.rev (b j + σ + k * ρ)) ≤ ENNReal.ofReal (3 * S2 / ρ) := by
    intro j
    have mm : ∀ (F : ℝ → ℝ≥0∞), Measurable F → ∀ k : ℕ,
        Measurable fun σ => F (b j + σ + k * ρ) := fun F hF k =>
      hF.comp ((measurable_const.add measurable_id).add measurable_const)
    have i12 := ints j.rev
    rw [Fin.rev_rev] at i12
    refine exists_offset ρ0 (mul_nonneg hCL N20) S20
      (Finset.measurable_sum _ fun k _ => mm _ (E1m _) k)
      (Finset.measurable_sum _ fun k _ => mm _ (E2m _) k) ?_ ?_
    · rw [lintegral_finsetSum _ fun k _ => mm _ (E1m _) k]
      exact (sum_lintegral_translates_le ρ0.le mρ _).trans i12.1
    · rw [lintegral_finsetSum _ fun k _ => mm _ (E2m _) k]
      exact (sum_lintegral_translates_le ρ0.le mρ _).trans i12.2
  choose σ hσ hσ1 hσ2 using off
  set zc : (Fin 2 → Fin (m - 1)) → Plane := fun k =>
    WithLp.toLp 2 fun i => b i + σ i + (k i : ℕ) * ρ + ρ / 2 with hzc
  have zc_apply : ∀ k i, zc k i = b i + σ i + (k i : ℕ) * ρ + ρ / 2 := fun k i => rfl
  have km : ∀ (k : Fin 2 → Fin (m - 1)) (i : Fin 2),
      ((k i : ℕ) : ℝ) * ρ + ρ + ρ ≤ (m : ℝ) * ρ := by
    intro k i
    have h : ((k i : ℕ) : ℝ) + 2 ≤ m := by
      have := (k i).isLt
      exact_mod_cast (show (k i : ℕ) + 2 ≤ m by omega)
    have := mul_le_mul_of_nonneg_right h ρ0.le
    linarith
  refine ⟨m - 1, zc, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · rw [← one_div, le_div_iff₀ ρ0]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show ((m - 1 : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1) ρ0.le) (mρ.trans ?_)
    rw [hΛd]
    linarith
  · intro x hx
    have key : ∀ i, ∃ k : Fin (m - 1), |x i - (b i + σ i + (k : ℕ) * ρ + ρ / 2)| ≤ ρ / 2 := by
      intro i
      have h := abs_le.1 (hx i)
      have e : b i = z i - Λ / 2 := rfl
      have h1 := (hσ i).1
      have h2 := (hσ i).2
      set y := x i - b i - σ i with hy
      have y0 : 0 ≤ y := by rw [hy]; linarith [h.1]
      have y1 : y < ((m : ℝ) - 1) * ρ := by
        have : y ≤ Λ - a / 2 := by rw [hy]; linarith [h.2]
        linarith
      set n := ⌊y / ρ⌋₊ with hn
      have n1 : (n : ℝ) * ρ ≤ y := by
        have := Nat.floor_le (div_nonneg y0 ρ0.le)
        rwa [← hn, le_div_iff₀ ρ0] at this
      have n2 : y < (n : ℝ) * ρ + ρ := by
        have := Nat.lt_floor_add_one (y / ρ)
        rw [← hn, div_lt_iff₀ ρ0] at this
        linarith
      have nm : n < m - 1 := by
        have : (n : ℝ) < (m : ℝ) - 1 := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.1 hc) ρ0.le
          linarith
        have h' : (n : ℝ) + 1 < m := by linarith
        have : n + 1 < m := by exact_mod_cast h'
        omega
      refine ⟨⟨n, nm⟩, ?_⟩
      rw [abs_le]
      constructor
      · change -(ρ / 2) ≤ x i - (b i + σ i + (n : ℝ) * ρ + ρ / 2)
        linarith
      · change x i - (b i + σ i + (n : ℝ) * ρ + ρ / 2) ≤ ρ / 2
        linarith
    choose k hk using key
    exact ⟨k, hk⟩
  · intro x hx i
    have h := abs_le.1 (hx i)
    rw [zc_apply] at h
    have h1 := (hσ i).1
    have h2 := (hσ i).2
    have h3 := km k i
    have h4 : 0 ≤ ((k i : ℕ) : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) ρ0.le
    have e : b i = z i - Λ / 2 := rfl
    rw [← hΛd, abs_le]
    constructor <;> linarith [h.1, h.2]
  all_goals
    rintro ⟨i, e⟩
    set n := (k i.rev : ℕ) + e.toNat with hn
    have nm : n ∈ Finset.range m := by
      rw [Finset.mem_range]
      have := (k i.rev).isLt
      have := Bool.toNat_le e
      omega
    have lev : sideLevel (zc k) ρ (i, e) = b i.rev + σ i.rev + n * ρ := by
      unfold sideLevel
      rw [zc_apply, hn]
      cases e <;> simp [Bool.toNat]
      ring
    have sub : Icc (zc k i - ρ / 2) (zc k i + ρ / 2) ⊆ Icc (b i) (b i + Λ) := by
      refine Icc_subset_Icc ?_ ?_
      · rw [zc_apply]
        have h4 : 0 ≤ ((k i : ℕ) : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) ρ0.le
        have := (hσ i).1
        linarith
      · rw [zc_apply]
        have := (hσ i).2
        have := km k i
        linarith
    change _ ≤ _
    dsimp only
    rw [lev]
  · refine le_trans ((lintegral_mono fun x => lintegral_mono_set sub).trans
      (lintegral_mono_set sub)) (le_trans ?_ (hσ1 i.rev))
    rw [Fin.rev_rev]
    exact Finset.single_le_sum (f := fun n : ℕ => E1 i (b i.rev + σ i.rev + n * ρ))
      (fun _ _ => zero_le) nm
  · refine le_trans (lintegral_mono_set sub) (le_trans ?_ (hσ2 i.rev))
    rw [Fin.rev_rev]
    exact Finset.single_le_sum (f := fun n : ℕ => E2 i (b i.rev + σ i.rev + n * ρ))
      (fun _ _ => zero_le) nm

/-- `ψ` varies little on a small square. -/
lemma near_square {β A d ρ : ℝ} {z c : Plane} {ψ : Plane → ℝ} (hβ : 0 ≤ β) (ρ0 : 0 ≤ ρ)
    (hψ : IsHolderOnSquare β A z ψ) (sub : closedSquare c ρ ⊆ closedSquare z 1)
    (small : max A 0 * (2 * ρ) ^ β ≤ d / 4) :
    ∀ y ∈ closedSquare c ρ, ∀ y' ∈ closedSquare c ρ, |ψ y - ψ y'| ≤ d / 4 := by
  intro y hy y' hy'
  have h1 := hψ y (sub hy) y' (sub hy')
  have h2 : ‖y - y'‖ ≤ 2 * ρ := by
    have c' : ∀ i, ‖(y - y') i‖ ≤ ρ := by
      intro i
      have a1 := abs_le.1 (hy i)
      have a2 := abs_le.1 (hy' i)
      rw [Real.norm_eq_abs]
      change |y i - y' i| ≤ ρ
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have h2 : ‖y - y'‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have b0 := pow_le_pow_left₀ (norm_nonneg _) (c' 0) 2
      have b1 := pow_le_pow_left₀ (norm_nonneg _) (c' 1) 2
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  refine h1.trans (le_trans ?_ small)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h2 hβ) (le_max_right _ _))

end PlanarASD.CurveLines

end
