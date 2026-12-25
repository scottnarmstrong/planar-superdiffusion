module

public import PlanarASD.Defs.Sobolev
public import PlanarASD.Defs.Square
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import PlanarASD.Proofs.Borderline.Cells.SkewIdentity
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.SquareCutoff
import PlanarASD.Proofs.PDE.Spaces.Facts

/-! # The weight of Lemma 11.2(ii) up to the boundary

For `CellNormSkew`: the bounds of the derivatives of `H` on the closed square, and
`∫_B H J∇w·∇v = ∫_B w ∇H·J∇v` if `H = 0` on `∂B`; here `H` is replaced by `χ_n H` with square
cut-off functions `χ_n`, and `|H ∇χ_n|` stays bounded since `H` vanishes at the boundary. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.BCells

open InverseAsm

variable {z : Plane} {s : ℝ}

theorem convex_square (z : Plane) (s : ℝ) :
    Convex ℝ (closedSquare z s) ∧ Convex ℝ (openSquare z s) := by
  have h : ∀ (x y : Plane) (a b : ℝ), a + b = 1 → ∀ i,
      (a • x + b • y) i - z i = a * (x i - z i) + b * (y i - z i) := fun x y a b hab i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (z i) * hab
  constructor
  · intro x hx y hy a b ha hb hab i
    rw [h x y a b hab i]
    have h1 := abs_le.1 (hx i)
    have h2 := abs_le.1 (hy i)
    exact abs_le.2 ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  · intro x hx y hy a b ha hb hab
    have h3 : ∀ i, |a * (x i - z i) + b * (y i - z i)| < s / 2 := fun i => by
      have h1 : |x i - z i| < s / 2 := hx i
      have h2 : |y i - z i| < s / 2 := hy i
      calc _ ≤ |a * (x i - z i)| + |b * (y i - z i)| := abs_add_le _ _
        _ = a * |x i - z i| + b * |y i - z i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < s / 2 := by
          rcases ha.eq_or_lt with h | h
          · subst h
            have : b = 1 := by linarith
            subst this; linarith
          · have h4 := mul_lt_mul_of_pos_left h1 h
            have h5 := mul_le_mul_of_nonneg_left h2.le hb
            have h6 : a * (s / 2) + b * (s / 2) = s / 2 := by rw [← add_mul, hab, one_mul]
            linarith
    exact fun i => by simpa only [h x y a b hab i] using h3 i

/-- The bounds of `H`, `∇H` and of the Lipschitz constant of `∇H`. -/
theorem weight_bounds (hs : 0 < s) {H : Plane → ℝ} {A : ℝ}
    (hH : ContDiffOn ℝ 2 H (closedSquare z s))
    (hA : ∀ x ∈ closedSquare z s,
      s * ‖iteratedFDerivWithin ℝ 1 H (closedSquare z s) x‖ ≤ A ∧
        s ^ 2 * ‖iteratedFDerivWithin ℝ 2 H (closedSquare z s) x‖ ≤ A) :
    (∀ x ∈ openSquare z s, ‖∇ H x‖ ≤ A / s) ∧
    (∀ x ∈ openSquare z s, ∀ y ∈ openSquare z s, ‖∇ H x - ∇ H y‖ ≤ A / s ^ 2 * ‖x - y‖) ∧
    ∀ x ∈ closedSquare z s, ∀ y ∈ closedSquare z s, |H x - H y| ≤ A / s * ‖x - y‖ := by
  have hne : (interior (closedSquare z s)).Nonempty :=
    ⟨z, interior_maximal (openSquare_subset_closed z s) (isOpen_openSquare z s)
      fun i => by simpa using hs⟩
  have hu : UniqueDiffOn ℝ (closedSquare z s) :=
    uniqueDiffOn_convex (convex_square z s).1 hne
  have hOo := isOpen_openSquare z s
  have hO : ContDiffOn ℝ 2 H (openSquare z s) := hH.mono (openSquare_subset_closed z s)
  have hi : ∀ (n : ℕ), ∀ x ∈ openSquare z s,
      iteratedFDerivWithin ℝ n H (closedSquare z s) x = iteratedFDeriv ℝ n H x := fun n x hx => by
    rw [← iteratedFDerivWithin_univ]
    refine iteratedFDerivWithin_congr_set ?_ n
    exact (eventuallyEqSet_univ.2
        (mem_of_superset (hOo.mem_nhds hx) (openSquare_subset_closed z s)))
  have ng : ∀ x, ‖∇ H x‖ = ‖fderiv ℝ H x‖ := fun x =>
    (InnerProductSpace.toDual ℝ Plane).symm.norm_map _
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have h := (hA x (openSquare_subset_closed z s hx)).1
    rw [hi 1 x hx, norm_iteratedFDeriv_one] at h
    rw [ng, le_div_iff₀ hs, mul_comm]
    exact h
  · have e : ‖∇ H x - ∇ H y‖ = ‖fderiv ℝ H x - fderiv ℝ H y‖ := by
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    have hd : DifferentiableOn ℝ (fderiv ℝ H) (openSquare z s) :=
      (hO.fderiv_of_isOpen hOo (m := 1) (by norm_num)).differentiableOn one_ne_zero
    rw [e]
    refine (convex_square z s).2.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hd w hw).differentiableAt (hOo.mem_nhds hw)) (fun w hw => ?_) hy hx
    have h := (hA w (openSquare_subset_closed z s hw)).2
    rw [hi 2 w hw] at h
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, le_div_iff₀ (by positivity),
      mul_comm]
    exact h
  · rw [← Real.norm_eq_abs]
    refine (convex_square z s).1.norm_image_sub_le_of_norm_fderivWithin_le
      (hH.differentiableOn two_ne_zero) (fun w hw => ?_) hy hx
    have h := (hA w hw).1
    rw [norm_iteratedFDerivWithin_one _ (hu w hw)] at h
    rw [le_div_iff₀ hs, mul_comm]
    exact h

/-- Near the boundary a weight that vanishes there is small. -/
private theorem abs_le_of_near (hs : 0 < s) {H : Plane → ℝ} {L δ : ℝ} (hL : 0 ≤ L)
    (h0 : ∀ x ∈ closedSquare z s, x ∉ openSquare z s → H x = 0)
    (hLip : ∀ x ∈ closedSquare z s, ∀ y ∈ closedSquare z s, |H x - H y| ≤ L * ‖x - y‖)
    {x : Plane} (hx : x ∈ openSquare z s) (hn : x ∉ openSquare z (s - 2 * δ)) :
    |H x| ≤ L * δ := by
  have hx' : ∀ i, |x i - z i| < s / 2 := hx
  obtain ⟨i, hi⟩ : ∃ i, (s - 2 * δ) / 2 ≤ |x i - z i| := by
    by_contra h
    push Not at h
    exact hn h
  obtain ⟨t, ht, hxt⟩ : ∃ t : ℝ, |t - z i| = s / 2 ∧ |x i - t| ≤ δ := by
    have h1 := hx' i
    rcases le_total 0 (x i - z i) with h | h
    · rw [abs_of_nonneg h] at hi h1
      exact ⟨z i + s / 2, by rw [add_sub_cancel_left, abs_of_pos (by positivity)],
        abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos h] at hi h1
      exact ⟨z i - s / 2, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)],
        abs_le.2 ⟨by linarith, by linarith⟩⟩
  let y : Plane := x + EuclideanSpace.single i (t - x i)
  have yi : y i = t := by simp [y]
  have yj : ∀ j, j ≠ i → y j = x j := fun j hj => by simp [y, hj]
  have hyc : y ∈ closedSquare z s := fun j => by
    by_cases hj : j = i
    · rw [hj, yi, ht]
    · rw [yj j hj]; exact (hx' j).le
  have hyo : y ∉ openSquare z s := fun h => by
    have : |y i - z i| < s / 2 := h i
    rw [yi, ht] at this
    exact lt_irrefl _ this
  have h1 := hLip x (openSquare_subset_closed z s hx) y hyc
  rw [h0 y hyc hyo, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL)
  have : x - y = -EuclideanSpace.single i (t - x i) := by simp [y]
  rw [this, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_sub_comm]
  exact hxt

/-- `∫_B H J∇f·∇v = ∫_B f ∇H·J∇v` if `H = 0` on `∂B`. -/
theorem skew_parts_boundary (hs : 0 < s) {f v H : Plane → ℝ} {p q : Plane → Plane}
    (hf : IsH1 (openSquare z s) f p) (hv : IsH1 (openSquare z s) v q)
    (hH : ContDiffOn ℝ 1 H (openSquare z s)) {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ x ∈ openSquare z s, ‖∇ H x‖ ≤ L)
    (h0 : ∀ x ∈ closedSquare z s, x ∉ openSquare z s → H x = 0)
    (hLip : ∀ x ∈ closedSquare z s, ∀ y ∈ closedSquare z s, |H x - H y| ≤ L * ‖x - y‖) :
    ∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫ =
      ∫ x in openSquare z s, f x * ⟪∇ H x, rot (q x)⟫ := by
  obtain ⟨K, hK, hcut⟩ := Resolvent.exists_square_cutoff
  have hOo := isOpen_openSquare z s
  have hOm := hOo.measurableSet
  let δ : ℕ → ℝ := fun n => s / (8 * (n + 1))
  have δ0 : ∀ n, 0 < δ n := fun n => by positivity
  have δ1 : ∀ n, δ n ≤ s / 8 := fun n =>
    div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have δt : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  choose χ hχc hχt hχ1 using fun n => hcut z (s / 2 - 2 * δ n) (s / 2 - δ n)
    (by linarith [δ1 n]) (by linarith [δ0 n])
  have e1 : ∀ n, 2 * (s / 2 - 2 * δ n) = s - 2 * (2 * δ n) := fun n => by ring
  have hsub : ∀ n, openSquare z (2 * (s / 2 - δ n)) ⊆ openSquare z s := fun n x hx i => by
    have : |x i - z i| < 2 * (s / 2 - δ n) / 2 := hx i
    have h := δ0 n
    change |x i - z i| < s / 2
    linarith
  have hχU : ∀ n, IsTest (openSquare z s) (χ n) := fun n => Resolvent.isTest_mono (hsub n) (hχt n)
  let k : ℕ → Plane → ℝ := fun n x => χ n x * H x
  have hk : ∀ n, ContDiff ℝ 1 (k n) := fun n => contDiff_mul_cutoff hOo (hχU n) hH
  have hts : ∀ n, tsupport (k n) ⊆ tsupport (χ n) := fun n => tsupport_mul_subset_left
  have hkc : ∀ n, HasCompactSupport (k n) := fun n => (hχU n).compact.mul_right
  have main := fun n => skew_parts_compact hOo (isBounded_openSquare z s) hf hv (hk n) (hkc n)
    ((hts n).trans (hχU n).support)
  -- the bounds
  have hHb : ∀ x ∈ openSquare z s, |H x| ≤ L * s := fun x hx => by
    refine abs_le_of_near hs hL h0 hLip hx fun h => ?_
    have : |x 0 - z 0| < (s - 2 * s) / 2 := h 0
    linarith [abs_nonneg (x 0 - z 0)]
  have hkb : ∀ n, ∀ x ∈ openSquare z s, |k n x| ≤ L * s := fun n x hx => by
    rw [abs_mul, abs_of_nonneg ((hχc n).nonneg x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hχc n).le_one x)).trans (hHb x hx)
  have hloc : ∀ n, ∀ x ∈ openSquare z (2 * (s / 2 - 2 * δ n)), χ n =ᶠ[𝓝 x] fun _ => 1 :=
    fun n x hx => by
      filter_upwards [(isOpen_openSquare _ _).mem_nhds hx] with y hy using hχ1 n y hy
  have hgk : ∀ n, ∀ x ∈ openSquare z s, ∇ (k n) x = χ n x • ∇ H x + H x • ∇ (χ n) x :=
    fun n x hx => by
      have a1 : HasGradientAt (χ n) (∇ (χ n) x) x :=
        Resolvent.hasGradientAt_of_contDiff (hχc n).contDiff x
      have a2 : HasGradientAt H (∇ H x) x :=
        ((hH.contDiffAt (hOo.mem_nhds hx)).differentiableAt one_ne_zero).hasGradientAt
      have a3 := a1.hasFDerivAt.mul a2.hasFDerivAt
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
      simpa only [map_add, map_smul] using! a3
  have hgb : ∀ n, ∀ x ∈ openSquare z s, ‖∇ (k n) x‖ ≤ L + 2 * L * K := fun n x hx => by
    rw [hgk n x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hχc n).nonneg x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((hχc n).le_one x)).trans (hgrad x hx)
    · by_cases hx1 : x ∈ openSquare z (2 * (s / 2 - 2 * δ n))
      · have : ∇ (χ n) x = 0 := by rw [gradient_congr (hloc n x hx1)]; simp [gradient]
        rw [this, smul_zero, norm_zero]; positivity
      · rw [e1] at hx1
        have h2 := abs_le_of_near hs hL h0 hLip hx hx1
        have h3 := (hχc n).grad x
        rw [show s / 2 - δ n - (s / 2 - 2 * δ n) = δ n by ring] at h3
        rw [norm_smul, Real.norm_eq_abs]
        calc |H x| * ‖∇ (χ n) x‖ ≤ L * (2 * δ n) * (K / δ n) := by
              gcongr
          _ = 2 * L * K := by have := δ0 n; field_simp
  have hev : ∀ x ∈ openSquare z s, ∀ᶠ n in atTop, x ∈ openSquare z (2 * (s / 2 - 2 * δ n)) := by
    intro x hx
    have h1 : ∀ i, ∀ᶠ n in atTop, |x i - z i| < s / 2 - 2 * δ n := fun i => by
      have h2 : Tendsto (fun n => s / 2 - 2 * δ n) atTop (𝓝 (s / 2)) := by
        simpa using tendsto_const_nhds (x := s / 2) |>.sub (δt.const_mul 2)
      exact h2.eventually_const_lt (hx i)
    filter_upwards [eventually_all.2 h1] with n hn i
    change |x i - z i| < 2 * (s / 2 - 2 * δ n) / 2
    linarith [hn i]
  have hrp := memLp_rot hf.gradMemLp
  have hrq := memLp_rot hv.gradMemLp
  have l1 : Tendsto (fun n => ∫ x in openSquare z s, k n x * ⟪rot (p x), q x⟫) atTop
      (𝓝 (∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => L * s * ‖⟪rot (p x), q x⟫‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (hk n).continuous.aestronglyMeasurable.mul
        (integrable_inner hrp hv.gradMemLp).aestronglyMeasurable
    · exact (integrable_inner hrp hv.gradMemLp).norm.const_mul _
    · filter_upwards [ae_restrict_mem hOm] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hkb n x hx) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hOm] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      simp only [k, hχ1 n x hn, one_mul]
  have l2 : Tendsto (fun n => ∫ x in openSquare z s, f x * ⟪∇ (k n) x, rot (q x)⟫) atTop
      (𝓝 (∫ x in openSquare z s, f x * ⟪∇ H x, rot (q x)⟫)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (L + 2 * L * K) * (‖f x‖ * ‖rot (q x)‖)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact hf.memLp.aestronglyMeasurable.mul
        (((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
          ((hk n).continuous_fderiv one_ne_zero)).aestronglyMeasurable.inner
            hrq.aestronglyMeasurable)
    · exact (hf.memLp.norm.integrable_mul hrq.norm).const_mul _
    · filter_upwards [ae_restrict_mem hOm] with x hx
      rw [norm_mul]
      calc ‖f x‖ * ‖⟪∇ (k n) x, rot (q x)⟫‖
          ≤ ‖f x‖ * ((L + 2 * L * K) * ‖rot (q x)‖) := by
            gcongr
            exact (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hgb n x hx) (norm_nonneg _))
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem hOm] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with n hn
      have : k n =ᶠ[𝓝 x] H := by
        filter_upwards [hloc n x hn] with y hy
        simp only [k, hy, one_mul]
      rw [gradient_congr this]
  exact tendsto_nhds_unique (l1.congr main) l2

end PlanarASD.BCells
