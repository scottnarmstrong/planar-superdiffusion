module

public import PlanarASD.Defs.Square
public import PlanarASD.Defs.Sobolev
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

/-! Tools for `ExitAbsorb.Stmt`, Lemma 12.7: the smooth cut-off function of
a square, a product of two functions of one variable, with the bounds of its derivatives. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Squares

/-! ## The bounds of `smoothTransition` -/

theorem smoothTransition_contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_ge t 0 with h | h
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [e.deriv_eq, deriv_const]
  · have h1 : 1 < t := lt_of_not_ge fun h1 => ht ⟨h, h1⟩
    have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [e.deriv_eq, deriv_const]

/-- The first two derivatives of `smoothTransition` are bounded. -/
theorem exists_smoothTransition_bounds : ∃ L1 L2 : ℝ, 0 ≤ L1 ∧ 0 ≤ L2 ∧
    (∀ t, |deriv Real.smoothTransition t| ≤ L1) ∧
    ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ L2 := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 smoothTransition_contDiff).2
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.1 h2).2
  have c1 : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => deriv_smoothTransition_eq_zero ht
  obtain ⟨L1, h4⟩ := c1.exists_bound_of_continuous h2.continuous
  obtain ⟨L2, h5⟩ := c1.deriv.exists_bound_of_continuous h3.continuous
  exact ⟨L1, L2, (norm_nonneg _).trans (h4 0), (norm_nonneg _).trans (h5 0), h4, h5⟩

/-! ## One variable -/

/-- One on `[-(a - d), a - d]`, zero outside `(-a, a)`. -/
noncomputable def bump (a d t : ℝ) : ℝ :=
  Real.smoothTransition ((a - t) / d) * Real.smoothTransition ((a + t) / d)

/-- Its derivative. -/
noncomputable def bump' (a d t : ℝ) : ℝ :=
  deriv Real.smoothTransition ((a - t) / d) * (-1 / d) * Real.smoothTransition ((a + t) / d) +
    Real.smoothTransition ((a - t) / d) * (deriv Real.smoothTransition ((a + t) / d) * (1 / d))

theorem contDiff_bump (a d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump a d) := by
  refine (smoothTransition_contDiff.comp ?_).mul (smoothTransition_contDiff.comp ?_)
  · exact (contDiff_const.sub contDiff_id).div_const d
  · exact (contDiff_const.add contDiff_id).div_const d

theorem bump_nonneg (a d t : ℝ) : 0 ≤ bump a d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bump_le_one (a d t : ℝ) : bump a d t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem bump_eq_one {a d t : ℝ} (hd : 0 < d) (ht : |t| ≤ a - d) : bump a d t = 1 := by
  have h := abs_le.1 ht
  rw [bump, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hd]; linarith [h.1]
  · rw [le_div_iff₀ hd]; linarith [h.2]

theorem bump_eq_zero {a d t : ℝ} (hd : 0 < d) (ht : a ≤ |t|) : bump a d t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [bump, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), zero_mul]
  · rw [bump, Real.smoothTransition.zero_of_nonpos (x := (a + t) / d)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]

theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((smoothTransition_contDiff.differentiable (by simp)) t).hasDerivAt

theorem hasDerivAt_deriv_smoothTransition (t : ℝ) :
    HasDerivAt (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) t) t :=
  (((contDiff_infty_iff_deriv.1 smoothTransition_contDiff).2.differentiable (by simp)) t).hasDerivAt

theorem hasDerivAt_left (a d t : ℝ) : HasDerivAt (fun t => (a - t) / d) (-1 / d) t :=
  ((hasDerivAt_id t).const_sub a).div_const d

theorem hasDerivAt_right (a d t : ℝ) : HasDerivAt (fun t => (a + t) / d) (1 / d) t :=
  ((hasDerivAt_id t).const_add a).div_const d

theorem hasDerivAt_bump (a d t : ℝ) : HasDerivAt (bump a d) (bump' a d t) t := by
  have h1 := (hasDerivAt_smoothTransition ((a - t) / d)).comp t (hasDerivAt_left a d t)
  have h2 := (hasDerivAt_smoothTransition ((a + t) / d)).comp t (hasDerivAt_right a d t)
  exact h1.mul h2

/-- The bounds of the cut-off function of one variable. -/
theorem exists_bump_bounds : ∃ K1 K2 : ℝ, 1 ≤ K1 ∧ 1 ≤ K2 ∧ ∀ a d : ℝ, 0 < d →
    (∀ t, |bump' a d t| ≤ K1 / d) ∧
    (∀ s t, |bump a d s - bump a d t| ≤ K1 / d * |s - t|) ∧
    ∀ s t, |bump' a d s - bump' a d t| ≤ K2 / d ^ 2 * |s - t| := by
  obtain ⟨L1, L2, hL1, hL2, h1, h2⟩ := exists_smoothTransition_bounds
  refine ⟨2 * L1 + 1, 2 * L2 + 2 * L1 ^ 2 + 1, by linarith, by nlinarith, fun a d hd => ?_⟩
  set θ := Real.smoothTransition with hθ
  have hθ0 : ∀ u, |θ u| ≤ 1 := fun u => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  have hmul : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := by
    intro x y X Y hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hd1 : |(-1 : ℝ) / d| = 1 / d := by rw [abs_div, abs_neg, abs_one, abs_of_pos hd]
  have hd2 : |(1 : ℝ) / d| = 1 / d := abs_of_pos (by positivity)
  have b1 : ∀ t, |bump' a d t| ≤ (2 * L1 + 1) / d := by
    intro t
    have e1 := hmul (hmul (h1 ((a - t) / d)) hd1.le) (hθ0 ((a + t) / d))
    have e2 := hmul (hθ0 ((a - t) / d)) (hmul (h1 ((a + t) / d)) hd2.le)
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    have : (2 * L1 + 1) / d = L1 * (1 / d) * 1 + 1 * (L1 * (1 / d)) + 1 / d := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  set b'' : ℝ → ℝ := fun t =>
    (deriv (deriv θ) ((a - t) / d) * (-1 / d) * (-1 / d) * θ ((a + t) / d) +
      deriv θ ((a - t) / d) * (-1 / d) * (deriv θ ((a + t) / d) * (1 / d))) +
    (deriv θ ((a - t) / d) * (-1 / d) * (deriv θ ((a + t) / d) * (1 / d)) +
      θ ((a - t) / d) * (deriv (deriv θ) ((a + t) / d) * (1 / d) * (1 / d))) with hb''
  have hd'' : ∀ t, HasDerivAt (bump' a d) (b'' t) t := by
    intro t
    have u1 := (hasDerivAt_deriv_smoothTransition ((a - t) / d)).comp t (hasDerivAt_left a d t)
    have u2 := (hasDerivAt_smoothTransition ((a + t) / d)).comp t (hasDerivAt_right a d t)
    have v1 := (hasDerivAt_smoothTransition ((a - t) / d)).comp t (hasDerivAt_left a d t)
    have v2 := (hasDerivAt_deriv_smoothTransition ((a + t) / d)).comp t (hasDerivAt_right a d t)
    exact ((u1.mul_const (-1 / d)).mul u2).add (v1.mul (v2.mul_const (1 / d)))
  have b2 : ∀ t, |b'' t| ≤ (2 * L2 + 2 * L1 ^ 2 + 1) / d ^ 2 := by
    intro t
    have e1 := hmul (hmul (hmul (h2 ((a - t) / d)) hd1.le) hd1.le) (hθ0 ((a + t) / d))
    have e2 := hmul (hmul (h1 ((a - t) / d)) hd1.le) (hmul (h1 ((a + t) / d)) hd2.le)
    have e3 := hmul (hθ0 ((a - t) / d)) (hmul (hmul (h2 ((a + t) / d)) hd2.le) hd2.le)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2))
      ((abs_add_le _ _).trans (add_le_add e2 e3))).trans ?_)
    have : (2 * L2 + 2 * L1 ^ 2 + 1) / d ^ 2 =
        (L2 * (1 / d) * (1 / d) * 1 + L1 * (1 / d) * (L1 * (1 / d))) +
          (L1 * (1 / d) * (L1 * (1 / d)) + 1 * (L2 * (1 / d) * (1 / d))) + 1 / d ^ 2 := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have mv : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ t, HasDerivAt f (f' t) t) → (∀ t, |f' t| ≤ C) →
      ∀ s t, |f s - f t| ≤ C * |s - t| := by
    intro f f' C hf hf' s t
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
      (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hf' x) (mem_univ t) (mem_univ s)
    simpa only [Real.norm_eq_abs] using h
  exact ⟨b1, mv _ _ _ (hasDerivAt_bump a d) b1, mv _ _ _ hd'' b2⟩

/-! ## The square -/

/-- The cut-off function of the square of half side `a`. -/
noncomputable def cutOff (a d : ℝ) (x : Plane) : ℝ := bump a d (x 0) * bump a d (x 1)

/-- `χ ∇χ`, half the gradient of `χ²`. -/
noncomputable def cutField (a d : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![bump a d (x 0) * bump' a d (x 0) * bump a d (x 1) ^ 2,
    bump a d (x 0) ^ 2 * (bump a d (x 1) * bump' a d (x 1))]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_cutOff (a d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutOff a d) :=
  ((contDiff_bump a d).comp (contDiff_coord 0)).mul
    ((contDiff_bump a d).comp (contDiff_coord 1))

theorem cutOff_eq_one {a d : ℝ} (hd : 0 < d) {x : Plane} (hx : ∀ i, |x i| ≤ a - d) :
    cutOff a d x = 1 := by
  rw [cutOff, bump_eq_one hd (hx 0), bump_eq_one hd (hx 1), mul_one]

theorem cutOff_eq_zero {a d : ℝ} (hd : 0 < d) {x : Plane} {i : Fin 2} (hx : a ≤ |x i|) :
    cutOff a d x = 0 := by
  rw [cutOff]
  match i with
  | 0 => rw [bump_eq_zero hd hx, zero_mul]
  | 1 => rw [bump_eq_zero hd hx, mul_zero]

theorem cutField_eq_zero {a d : ℝ} (hd : 0 < d) {x : Plane} {i : Fin 2} (hx : a ≤ |x i|) :
    cutField a d x = 0 := by
  ext j
  match i with
  | 0 =>
    have h := bump_eq_zero hd hx
    fin_cases j <;> simp [cutField, h]
  | 1 =>
    have h := bump_eq_zero hd hx
    fin_cases j <;> simp [cutField, h]

theorem isTest_cutOff_sq {a d R : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (haR : a < R) :
    IsTest (openSquare 0 (2 * R)) fun x => cutOff a d x ^ 2 := by
  have hsupp : Function.support (fun x => cutOff a d x ^ 2) ⊆ closedSquare 0 (2 * a) := by
    intro x hx i
    rw [PiLp.zero_apply, sub_zero]
    by_contra h
    refine hx ?_
    change cutOff a d x ^ 2 = 0
    rw [cutOff_eq_zero hd (i := i) (by linarith [not_le.1 h]), zero_pow two_ne_zero]
  have hcl : IsClosed (closedSquare (0 : Plane) (2 * a)) := by
    have e : closedSquare (0 : Plane) (2 * a) =
        ⋂ i, {x : Plane | |x i - (0 : Plane) i| ≤ 2 * a / 2} := by
      ext x; simp [closedSquare]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs) continuous_const
  have hsub : closedSquare (0 : Plane) (2 * a) ⊆ openSquare 0 (2 * R) := by
    intro x hx i
    exact (hx i).trans_lt (by linarith)
  have hts : tsupport (fun x => cutOff a d x ^ 2) ⊆ closedSquare 0 (2 * a) :=
    closure_minimal hsupp hcl
  have hbd : Bornology.IsBounded (closedSquare (0 : Plane) (2 * a)) := by
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2 * a)).subset fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    rw [PiLp.zero_apply, sub_zero] at h0 h1
    rw [mem_closedBall_zero_iff]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (x 0), ← sq_abs (x 1)]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  exact ⟨(contDiff_cutOff a d).pow 2,
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hbd.subset hts),
    hts.trans hsub⟩

theorem gradient_cutOff_sq (a d : ℝ) (x : Plane) :
    ∇ (fun y => cutOff a d y ^ 2) x = (2 : ℝ) • cutField a d x := by
  have hc : ∀ i : Fin 2, HasFDerivAt (fun y : Plane => bump a d (y i))
      (bump' a d (x i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ)) x := fun i => by
    have h : HasFDerivAt (fun y : Plane => y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasFDerivAt
    exact (hasDerivAt_bump a d (x i)).comp_hasFDerivAt x h
  have h := ((hc 0).mul (hc 1)).pow 2
  have e : (fun y => cutOff a d y ^ 2) = fun y : Plane => (bump a d (y 0) * bump a d (y 1)) ^ 2 :=
    rfl
  have h' : HasFDerivAt (fun y => cutOff a d y ^ 2)
      ((2 * (bump a d (x 0) * bump a d (x 1)) ^ (2 - 1)) •
        (bump a d (x 0) • (bump' a d (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : Plane →L[ℝ] ℝ)) +
          bump a d (x 1) • (bump' a d (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : Plane →L[ℝ] ℝ))))
      x := by
    rw [e]
    refine h.congr_fderiv ?_
    simp only [Pi.mul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have key : ∀ v : Plane, ⟪∇ (fun y => cutOff a d y ^ 2) x, v⟫ = ⟪(2 : ℝ) • cutField a d x, v⟫ := by
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, h'.fderiv, PiLp.inner_apply]
    simp [Fin.sum_univ_two, cutField]
    ring
  exact ext_inner_right ℝ key

theorem norm_le_two_mul {v : Plane} {B : ℝ} (h0 : |v 0| ≤ B) (h1 : |v 1| ≤ B) : ‖v‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h0
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (v 0), ← sq_abs (v 1)]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

theorem abs_sub_coord_le (x y : Plane) (i : Fin 2) : |x i - y i| ≤ ‖x - y‖ := by
  have h := PiLp.norm_apply_le (x - y) i
  rwa [Real.norm_eq_abs, PiLp.sub_apply] at h

/-- The bounds of `χ ∇χ`. -/
theorem exists_cutField_bounds : ∃ K1 K2 : ℝ, 0 < K1 ∧ 0 < K2 ∧ ∀ a d : ℝ, 0 < d →
    (∀ x, ‖cutField a d x‖ ≤ K1 / d) ∧
    ∀ x y, ‖cutField a d x - cutField a d y‖ ≤ K2 / d ^ 2 * ‖x - y‖ := by
  obtain ⟨L1, L2, hL1, hL2, h⟩ := exists_bump_bounds
  have hL10 : 0 < L1 := by linarith
  refine ⟨2 * L1, 2 * (3 * L1 ^ 2 + L2), by positivity, by positivity, fun a d hd => ?_⟩
  obtain ⟨b1, l0, l1⟩ := h a d hd
  set η := bump a d with hη
  set η' := bump' a d with hη'
  have η0 : ∀ t, |η t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (bump_nonneg _ _ _)]; exact bump_le_one _ _ _
  have hmul : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := by
    intro x y X Y hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hsq : ∀ t, |η t ^ 2| ≤ 1 := fun t => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (η0 t)
  have hprod : ∀ t, |η t * η' t| ≤ L1 / d := fun t => by
    have := hmul (η0 t) (b1 t)
    rwa [one_mul] at this
  have hsplit : ∀ {x x' y y' : ℝ}, x * y - x' * y' = (x - x') * y + x' * (y - y') := by
    intro x x' y y'; ring
  have dprod : ∀ s t, |η s * η' s - η t * η' t| ≤ (L1 ^ 2 + L2) / d ^ 2 * |s - t| := by
    intro s t
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (hmul (l0 s t) (b1 s)) (hmul (η0 t) (l1 s t))).trans_eq ?_
    ring
  have dsq : ∀ s t, |η s ^ 2 - η t ^ 2| ≤ 2 * (L1 / d * |s - t|) := by
    intro s t
    rw [sq_sub_sq]
    refine hmul ((abs_add_le _ _).trans ?_) (l0 s t)
    linarith [η0 s, η0 t]
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [mul_div_assoc]
    refine norm_le_two_mul ?_ ?_
    · have := hmul (hprod (x 0)) (hsq (x 1))
      rw [mul_one] at this
      exact this
    · have := hmul (hsq (x 0)) (hprod (x 1))
      rw [one_mul] at this
      exact this
  · have e : 2 * (3 * L1 ^ 2 + L2) / d ^ 2 * ‖x - y‖ =
        2 * ((3 * L1 ^ 2 + L2) / d ^ 2 * ‖x - y‖) := by ring
    rw [e]
    have key : ∀ i j : Fin 2,
        |η (x i) * η' (x i) * η (x j) ^ 2 - η (y i) * η' (y i) * η (y j) ^ 2| ≤
          (3 * L1 ^ 2 + L2) / d ^ 2 * ‖x - y‖ := by
      intro i j
      rw [hsplit]
      have u1 := (dprod (x i) (y i)).trans
        (mul_le_mul_of_nonneg_left (abs_sub_coord_le x y i) (by positivity))
      have u2 := (dsq (x j) (y j)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_sub_coord_le x y j) (by positivity)) zero_le_two)
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (hmul u1 (hsq (x j))) (hmul (hprod (y i)) u2)).trans_eq ?_
      ring
    refine norm_le_two_mul (key 0 1) ?_
    have := key 1 0
    change |η (x 0) ^ 2 * (η (x 1) * η' (x 1)) - η (y 0) ^ 2 * (η (y 1) * η' (y 1))| ≤ _
    rwa [mul_comm (η (x 0) ^ 2), mul_comm (η (y 0) ^ 2)]

theorem continuous_cutField (a d : ℝ) (hd : 0 < d) : Continuous (cutField a d) := by
  obtain ⟨K1, K2, -, hK2, h⟩ := exists_cutField_bounds
  have hl : LipschitzWith (K2 / d ^ 2).toNNReal (cutField a d) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (h a d hd).2 x y
  exact hl.continuous

end PlanarASD.Squares
