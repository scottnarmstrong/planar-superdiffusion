module

public import PlanarASD.Statements.Field.Stream
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! # The functions of Lemma 6.7

§6.5: one annulus of the function `H`, rescaled to `{1/3 ≤ |y| ≤ 1}`, for both signs
together. The paper takes a cutoff function of the angle for each sign. Here the function is linear
in `y / |y|`: it is the product with the difference of the directions of the two curves, which is
positive on one curve and negative on the other one. The bound of the norm in `H²` is uniform for
the angles in a compact set, since the functions depend smoothly on the angles. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Curves

/-- A smooth function that is equal to `|y|` for `|y| ≥ 1/4` and positive everywhere. -/
@[expose] noncomputable def smoothNorm (y : Plane) : ℝ :=
  √(‖y‖ ^ 2 + (1 - Real.smoothTransition (16 * ‖y‖ ^ 2)))

private theorem smoothNorm_arg_pos (y : Plane) :
    0 < ‖y‖ ^ 2 + (1 - Real.smoothTransition (16 * ‖y‖ ^ 2)) := by
  have h := Real.smoothTransition.le_one (16 * ‖y‖ ^ 2)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have := pow_pos (norm_pos_iff.2 hy) 2
    linarith

theorem smoothNorm_pos (y : Plane) : 0 < smoothNorm y := Real.sqrt_pos.2 (smoothNorm_arg_pos y)

theorem contDiff_smoothNorm : ContDiff ℝ (⊤ : ℕ∞) smoothNorm := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  exact (h1.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul h1)))).sqrt fun y => (smoothNorm_arg_pos y).ne'

theorem smoothNorm_eq {y : Plane} (hy : 1 / 4 ≤ ‖y‖) : smoothNorm y = ‖y‖ := by
  rw [smoothNorm, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, add_zero,
    Real.sqrt_sq (norm_nonneg y)]

/-- The radial cutoff function: one on `{1/3 ≤ |y| ≤ 1}`, supported in `{1/4 ≤ |y| ≤ 6/5}`. -/
@[expose] noncomputable def cut (y : Plane) : ℝ :=
  Real.smoothTransition (144 / 7 * (‖y‖ ^ 2 - 1 / 16)) *
    Real.smoothTransition (25 / 11 * (36 / 25 - ‖y‖ ^ 2))

theorem contDiff_cut : ContDiff ℝ (⊤ : ℕ∞) cut := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (h1.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub h1)))

theorem cut_nonneg (y : Plane) : 0 ≤ cut y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cut_eq_one {y : Plane} (h1 : 1 / 3 ≤ ‖y‖) (h2 : ‖y‖ ≤ 1) : cut y = 1 := by
  rw [cut, Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg y]), one_mul]

theorem cut_eq_zero {y : Plane} (h : ‖y‖ ≤ 1 / 4 ∨ 6 / 5 ≤ ‖y‖) : cut y = 0 := by
  rw [cut]
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 25 / 11 * (36 / 25 - ‖y‖ ^ 2)) (by nlinarith),
      mul_zero]

/-- The angle of a curve that turns from `m` to `p` as `t` goes from zero to one. -/
@[expose] noncomputable def turn (m p t : ℝ) : ℝ := (1 - t) * m + t * p

/-- One annulus of `H`, proof of Lemma 6.7. The curves have the angles `turn 0 p.1 (t |y|)` for the
sign `1` and `turn π p.2 (t |y|)` for the sign `-1`; `c` is a function of the radius. -/
@[expose] noncomputable def piece (c t : ℝ → ℝ) (p : ℝ × ℝ) (y : Plane) : ℝ :=
  cut y * (c (smoothNorm y) * ((smoothNorm y)⁻¹ *
    (y 0 * (Real.cos (turn 0 p.1 (t (smoothNorm y))) -
        Real.cos (turn Real.pi p.2 (t (smoothNorm y)))) +
      y 1 * (Real.sin (turn 0 p.1 (t (smoothNorm y))) -
        Real.sin (turn Real.pi p.2 (t (smoothNorm y)))))))

theorem piece_eq_zero {c t : ℝ → ℝ} {p : ℝ × ℝ} {y : Plane} (h : ‖y‖ ≤ 1 / 4 ∨ 6 / 5 ≤ ‖y‖) :
    piece c t p y = 0 := by rw [piece, cut_eq_zero h, zero_mul]

theorem piece_eq_zero' {c t : ℝ → ℝ} {p : ℝ × ℝ} {y : Plane} (h : c ‖y‖ = 0) :
    piece c t p y = 0 := by
  rcases le_total ‖y‖ (1 / 4) with hy | hy
  · exact piece_eq_zero (Or.inl hy)
  · rw [piece, smoothNorm_eq hy, h, zero_mul, mul_zero]

private theorem contDiff_piece {c t : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (ht : ContDiff ℝ (⊤ : ℕ∞) t) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => piece c t q.1 q.2 := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => smoothNorm q.2 :=
    contDiff_smoothNorm.comp contDiff_snd
  have h0 : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => q.2 i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => q.1.1 := contDiff_fst.comp contDiff_fst
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => q.1.2 := contDiff_snd.comp contDiff_fst
  have htn : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => t (smoothNorm q.2) := ht.comp hn
  have hcn : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => c (smoothNorm q.2) := hc.comp hn
  have hk : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => cut q.2 :=
    contDiff_cut.comp contDiff_snd
  have hi : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane => (smoothNorm q.2)⁻¹ :=
    hn.inv fun q => (smoothNorm_pos q.2).ne'
  have ha1 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane =>
      turn 0 q.1.1 (t (smoothNorm q.2)) := by
    simp only [turn]
    exact ((contDiff_const.sub htn).mul contDiff_const).add (htn.mul hp1)
  have ha2 : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane =>
      turn Real.pi q.1.2 (t (smoothNorm q.2)) := by
    simp only [turn]
    exact ((contDiff_const.sub htn).mul contDiff_const).add (htn.mul hp2)
  have h2 := ((h0 0).mul (ha1.cos.sub ha2.cos)).add ((h0 1).mul (ha1.sin.sub ha2.sin))
  have h3 := hk.mul (hcn.mul (hi.mul h2))
  simp only [piece]
  exact h3

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun j => by
    exact_mod_cast le_top
  exact h 2

theorem contDiff_piece_right {c t : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (ht : ContDiff ℝ (⊤ : ℕ∞) t) (p : ℝ × ℝ) : ContDiff ℝ (⊤ : ℕ∞) (piece c t p) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => ((p, y) : (ℝ × ℝ) × Plane) :=
    contDiff_prodMk_right p
  have h2 := (contDiff_piece hc ht).comp h
  simp only [Function.comp_def] at h2
  exact h2

theorem tsupport_piece (c t : ℝ → ℝ) (p : ℝ × ℝ) :
    tsupport (piece c t p) ⊆ {y | 1 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 6 / 5} := by
  refine closure_minimal (fun y hy => ?_) ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  by_contra h
  rw [mem_ofPred_eq, not_and_or, not_le, not_le] at h
  exact hy (piece_eq_zero (h.imp le_of_lt le_of_lt))

theorem hasCompactSupport_piece (c t : ℝ → ℝ) (p : ℝ × ℝ) : HasCompactSupport (piece c t p) :=
  (isCompact_closedBall (0 : Plane) (6 / 5)).of_isClosed_subset isClosed_closure fun _ hy =>
    mem_closedBall_zero_iff.2 (tsupport_piece c t p hy).2

/-- §6.5: the norm in `H²` is bounded, uniformly for the angles in a compact set. -/
theorem exists_norm_bound (hS : SobolevTools.Stmt) {c t : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (ht : ContDiff ℝ (⊤ : ℕ∞) t) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ Q, sobolevSq 2 (K⁻¹ • piece c t p) ≤ 1 := by
  obtain ⟨C, hC⟩ := hS
  have hG := contDiff_piece hc ht
  set D : Set Plane := Metric.closedBall 0 (6 / 5) with hD
  have hcomp : IsCompact (Q ×ˢ D) := hQ.prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (m := 2) two_le_smooth).continuousOn
  set M : ℝ := |M₀| + |M₂| with hM
  have hM0 : 0 ≤ M := by positivity
  set V : ℝ := volume.real D with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K : ℝ := 1 + C * V * (2 * M ^ 2) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ C * V * (2 * M ^ 2) := by positivity
    linarith
  refine ⟨K, by linarith, fun p hp => ?_⟩
  set F := piece c t p with hF
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_piece_right hc ht p
  have hFc : HasCompactSupport F := hasCompactSupport_piece c t p
  have hsupp : tsupport F ⊆ D := fun _ hy =>
    mem_closedBall_zero_iff.2 (tsupport_piece c t p hy).2
  have hd : ∀ y ∈ D, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M := by
    intro y hy
    let L : Plane →L[ℝ] (ℝ × ℝ) × Plane := ContinuousLinearMap.inr ℝ (ℝ × ℝ) Plane
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ (ℝ × ℝ) Plane
    have heq : F = (fun q => piece c t (q + (p, 0)).1 (q + (p, 0)).2) ∘ L := by
      funext z
      simp [L, F]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × Plane =>
        piece c t (q + (p, 0)).1 (q + (p, 0)).2 := hG.comp (contDiff_id.add contDiff_const)
    rw [heq, L.iteratedFDeriv_comp_right hsm y (i := 2) two_le_smooth]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDeriv_comp_add_right (f := fun q : (ℝ × ℝ) × Plane => piece c t q.1 q.2) 2 (p, 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : L y + (p, 0) = (p, y) := by simp [L]
    rw [h1]
    have h2 := hM₂ (p, y) ⟨hp, hy⟩
    calc _ ≤ M₂ * 1 := mul_le_mul h2 (pow_le_one₀ (norm_nonneg _) hL) (by positivity)
          ((norm_nonneg _).trans h2)
      _ ≤ M := by linarith [le_abs_self M₂, abs_nonneg M₀]
  have h0 : ∀ y ∈ D, ‖F y‖ ≤ M := fun y hy =>
    (hM₀ (p, y) ⟨hp, hy⟩).trans (by linarith [le_abs_self M₀, abs_nonneg M₂])
  have hsF : ContDiff ℝ (⊤ : ℕ∞) (K⁻¹ • F) := hFs.const_smul K⁻¹
  have hsFc : HasCompactSupport (K⁻¹ • F) := hFc.smul_left (f := fun _ => K⁻¹)
  have hK0 : 0 < K := by linarith
  have hint : ∫⁻ x, (‖(K⁻¹ • F) x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 (K⁻¹ • F) x‖ₑ ^ 2) ≤
      ENNReal.ofReal (K⁻¹ ^ 2 * (2 * M ^ 2) * V) := by
    have hpt : ∀ x, ‖(K⁻¹ • F) x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 (K⁻¹ • F) x‖ₑ ^ 2 ≤
        D.indicator (fun _ => ENNReal.ofReal (K⁻¹ ^ 2 * (2 * M ^ 2))) x := by
      intro x
      rw [iteratedFDeriv_const_smul_apply (hFs.contDiffAt.of_le two_le_smooth), Pi.smul_apply]
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hK0).le, mul_pow, mul_pow,
          ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [pow_le_pow_left₀ (norm_nonneg _) (h0 x hx) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hd x hx) 2]
      · have hx' : x ∉ tsupport F := fun h => hx (hsupp h)
        rw [image_eq_zero_of_notMem_tsupport hx', show iteratedFDeriv ℝ 2 F x = 0 from
          image_eq_zero_of_notMem_tsupport fun h => hx' (tsupport_iteratedFDeriv_subset 2 h)]
        simp
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
      ENNReal.ofReal_mul (p := K⁻¹ ^ 2 * (2 * M ^ 2)) (by positivity), hV,
      ofReal_measureReal (measure_closedBall_lt_top.ne)]
  refine ((hC _ hsF hsFc).2.2.2 2 (by simp)).trans ((mul_le_mul_right hint _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_one]
  have h4 : C * V * (2 * M ^ 2) ≤ K ^ 2 := by nlinarith
  calc (C : ℝ) * (K⁻¹ ^ 2 * (2 * M ^ 2) * V) = C * V * (2 * M ^ 2) / K ^ 2 := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).2 h4

/-- The point with the polar coordinates `s`, `θ`. -/
@[expose] noncomputable def polar (s θ : ℝ) : Plane :=
  WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]

theorem norm_polar_sub_sq (s θ θ' : ℝ) :
    ‖polar s θ - polar s θ'‖ ^ 2 = s ^ 2 * (2 - 2 * Real.cos (θ' - θ)) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.cos_sub]
  simp only [polar, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq θ'

theorem norm_polar {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : ‖polar s θ‖ = s := by
  refine (sq_eq_sq₀ (norm_nonneg _) hs).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [polar, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ

theorem norm_polar_sub (s s' θ : ℝ) : ‖polar s θ - polar s' θ‖ = |s - s'| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [polar, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (s - s') ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The values on the curve of the sign `1`, §6.5. -/
theorem piece_polar_pos (c t : ℝ → ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : 1 / 4 ≤ s) :
    piece c t p (polar s (turn 0 p.1 (t s))) = cut (polar s (turn 0 p.1 (t s))) *
      (c s * (1 - Real.cos (turn Real.pi p.2 (t s) - turn 0 p.1 (t s)))) := by
  have hn := norm_polar (by linarith : 0 ≤ s) (turn 0 p.1 (t s))
  have hs0 : s ≠ 0 := by linarith
  rw [piece, smoothNorm_eq (by rwa [hn]), hn, Real.cos_sub]
  congr 2
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (turn 0 p.1 (t s))

/-- The values on the curve of the sign `-1`, §6.5. -/
theorem piece_polar_neg (c t : ℝ → ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : 1 / 4 ≤ s) :
    piece c t p (polar s (turn Real.pi p.2 (t s))) = -(cut (polar s (turn Real.pi p.2 (t s))) *
      (c s * (1 - Real.cos (turn Real.pi p.2 (t s) - turn 0 p.1 (t s))))) := by
  have hn := norm_polar (by linarith : 0 ≤ s) (turn Real.pi p.2 (t s))
  have hs0 : s ≠ 0 := by linarith
  rw [piece, smoothNorm_eq (by rwa [hn]), hn, Real.cos_sub, ← mul_neg, ← mul_neg]
  congr 2
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination -Real.sin_sq_add_cos_sq (turn Real.pi p.2 (t s))

end PlanarASD.Curves
