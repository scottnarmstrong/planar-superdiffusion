module

public import PlanarASD.Proofs.Contours.Lines.Increment
public import PlanarASD.Proofs.Contours.Lines.Squares
public import PlanarASD.Proofs.PDE.Means.LineHolder
public import PlanarASD.Statements.Contours.Curves

/-! The sum over the groups of one square, proof of Proposition 9.2: the increments of `v - ψ u`
within a group are bounded by a number `R` of the group, and the sum of these numbers does not
depend on the number of levels. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.CurveLines

open Means

/-- Cauchy-Schwarz on an interval. -/
lemma lintegral_le_sqrt {f : ℝ → ℝ≥0∞} (hf : Measurable f) (α : ℝ) {ρ E : ℝ}
    (hρ : 0 < ρ) (hE : 0 ≤ E) (h : ∫⁻ t in Icc α (α + ρ), f t ^ 2 ≤ ENNReal.ofReal (E / ρ)) :
    ∫⁻ t in Icc α (α + ρ), f t ≤ ENNReal.ofReal (√E) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc α (α + ρ)))
    Real.HolderConjugate.two_two (f := f) (g := fun _ => 1) hf.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.rpow_two, one_pow, one_mul] at hh
  refine hh.trans ((mul_le_mul_left (ENNReal.rpow_le_rpow h (by norm_num)) _).trans
    (le_of_eq ?_))
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (div_nonneg hE hρ.le), div_mul_cancel₀ _ hρ.ne',
    ENNReal.ofReal_rpow_of_nonneg hE (by norm_num), ← Real.sqrt_eq_rpow]

/-- Cauchy-Schwarz over the four sides of a square. -/
lemma good_sums {z c : Plane} {a ρ s B₁ E : ℝ} {Uc : Plane → ℝ} {gc : Plane → Plane}
    (ρ0 : 0 < ρ) (hE : 0 ≤ E) (gcc : Continuous gc)
    (good : GoodSquare z a ρ s B₁ (E / ρ) Uc gc c) {n : ℕ} (J : Fin n → AxisSegment)
    (hsub : ∀ j, (J j).carrier ⊆ frontier (closedSquare c ρ))
    (hdisj : Pairwise fun j j' => Disjoint (J j).inner (J j').inner) :
    (∑ j, lineSeminormSq s (Ioo (J j).lo (J j).hi) (fun t => Uc ((J j).point t)) ≤
      ENNReal.ofReal (4 * B₁)) ∧
    ∑ j, ∫⁻ t in Ioo (J j).lo (J j).hi, ‖gc ((J j).point t)‖ₑ ≤ ENNReal.ofReal (4 * √E) := by
  have four : ∀ X : ℝ, ∑ _e : Fin 2 × Bool, ENNReal.ofReal X = ENNReal.ofReal (4 * X) := by
    intro X
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
  constructor
  · have h := sum_segments_le J hsub hdisj
      (fun i c S => lineSeminormSq s S (fun t => Uc (linePt i c t)))
      (fun i c S hS => by
        unfold lineSeminormSq
        exact setLIntegral_measure_zero _ _ hS)
      (fun i c S t S' hm hd hs => Means.sum_lineSeminormSq_le t hm hd hs)
    exact h.trans ((Finset.sum_le_sum fun e _ => good.energy e).trans (four B₁).le)
  · have h := sum_segments_le J hsub hdisj
      (fun i c S => ∫⁻ t in S, ‖gc (linePt i c t)‖ₑ)
      (fun i c S hS => setLIntegral_measure_zero _ _ hS)
      (fun i c S t S' hm hd hs => by
        rw [← lintegral_biUnion_finset hd hm]
        exact lintegral_mono_set (iUnion₂_subset hs))
    have one : ∀ e : Fin 2 × Bool, ∫⁻ t in Icc (c e.1 - ρ / 2) (c e.1 + ρ / 2),
        ‖gc (linePt e.1 (sideLevel c ρ e) t)‖ₑ ≤ ENNReal.ofReal (√E) := by
      intro e
      have m : Measurable fun t => ‖gc (linePt e.1 (sideLevel c ρ e) t)‖ₑ :=
        (gcc.comp ((continuous_linePt e.1).comp
          (continuous_id.prodMk continuous_const))).enorm.measurable
      have eq : c e.1 + ρ / 2 = c e.1 - ρ / 2 + ρ := by ring
      rw [eq]
      refine lintegral_le_sqrt m _ ρ0 hE ?_
      rw [← eq]
      exact good.grad e
    exact h.trans ((Finset.sum_le_sum fun e _ => one e).trans (four _).le)

/-- Proof of Proposition 9.2: the bound for the increments in the groups of one square, and its sum.
-/
lemma grouping {z c : Plane} {a ρ θ s β ν CY CG CL S2 N2 A : ℝ} {u v ψ Uc : Plane → ℝ}
    {gc : Plane → Plane} (a0 : 0 < a) (ρ0 : 0 < ρ) (θ0 : 0 < θ) (hs : 1 / 2 < s)
    (hβ : 0 < β) (hν : ν ∈ Ioc (0 : ℝ) 1) (hCY : 0 ≤ CY) (hCG : 0 ≤ CG) (hCL : 0 ≤ CL)
    (S20 : 0 ≤ S2) (N20 : 0 ≤ N2)
    (hu : ContDiffOn ℝ 2 u (openSquare z 1)) (hv : ContDiffOn ℝ 2 v (openSquare z 1))
    (hcr : ∀ x ∈ openSquare z 1, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x))
    (hψ : IsHolderOnSquare β A z ψ) (gcc : Continuous gc)
    (eU : ∀ x ∈ closedSquare z (1 - a), Uc x = u x)
    (eg : ∀ x ∈ closedSquare z (1 - a), gc x = ∇ u x)
    (young : ∀ (lo hi G : ℝ) (w w' g : ℝ → ℝ), lo < hi → ContinuousOn w' (Icc lo hi) →
      (∀ t ∈ Icc lo hi, HasDerivWithinAt w (w' t) (Icc lo hi) t) →
      (∀ t ∈ Icc lo hi, ∀ t' ∈ Icc lo hi, |g t - g t'| ≤ G * |t - t'| ^ β) →
      ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
        ENNReal.ofReal (|∫ t in x..y, (g t - g x) * w' t| ^ 2) ≤
          ENNReal.ofReal (CY * G ^ 2 * (hi - lo) ^ (2 * s + 2 * β - 1)) *
            lineSeminormSq s (Icc lo hi) w)
    (good : GoodSquare z a ρ s (3 * (CL * N2) / ρ) (3 * S2 / ρ) Uc gc c)
    {ι : Type} {n : ℕ} (hn : (n : ℝ) ≤ CG * (ρ / θ)) (g : ι → Fin n) (J : Fin n → AxisSegment)
    (P : ι → Plane) (hJ : IsGrouping c ρ θ P g J) :
    ∃ R : Fin n → ℝ, (∀ j, 0 ≤ R j) ∧
      (∀ i j, g i = g j → |v (P j) - v (P i) - ψ (P i) * (u (P j) - u (P i))| ≤ R (g i)) ∧
      ∑ j, R j ≤ √CY * max A 0 * √(12 * CG * CL) * θ ^ (s + β - 1) * √N2 + 8 * √(ν * S2) := by
  set G := max A 0 with hGd
  have G0 : 0 ≤ G := le_max_right _ _
  have ν0 : 0 < ν := hν.1
  set δ := √(ν * S2) with hδd
  have δ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have δ2 : δ ^ 2 = ν * S2 := Real.sq_sqrt (mul_nonneg ν0.le S20)
  have R_sub : closedSquare z (1 - a) ⊆ openSquare z 1 :=
    fun x hx i => (hx i).trans_lt (by linarith)
  have R_sub1 : closedSquare z (1 - a) ⊆ closedSquare z 1 :=
    fun x hx i => (hx i).trans (by linarith)
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  have gradc : ContinuousOn (∇ u) (openSquare z 1) := continuousOn_gradient Q1o hu
  set len := √CY * G * θ ^ (s + β - 1 / 2) with hlen
  have len0 : 0 ≤ len := by
    have := Real.rpow_nonneg θ0.le (s + β - 1 / 2)
    positivity
  set Es : Fin n → ℝ := fun j =>
    (lineSeminormSq s (Ioo (J j).lo (J j).hi) (fun t => Uc ((J j).point t))).toReal with hEs
  set Ws : Fin n → ℝ := fun j =>
    (∫⁻ t in Ioo (J j).lo (J j).hi, ‖gc ((J j).point t)‖ₑ).toReal with hWs
  set Rs : Fin n → ℝ := fun j => len * √(Es j) + ν * Ws j with hRs
  obtain ⟨s1, s2⟩ := good_sums ρ0
    (by positivity : 0 ≤ 3 * S2) gcc good J hJ.subset hJ.disjoint
  have R0 : ∀ j, 0 ≤ Rs j := fun j =>
    add_nonneg (mul_nonneg len0 (Real.sqrt_nonneg _)) (mul_nonneg ν0.le ENNReal.toReal_nonneg)
  have Efin : ∀ j, lineSeminormSq s (Ioo (J j).lo (J j).hi) (fun t => Uc ((J j).point t)) ≠ ∞ :=
    fun j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans s1)
  have Wfin : ∀ j, ∫⁻ t in Ioo (J j).lo (J j).hi, ‖gc ((J j).point t)‖ₑ ≠ ∞ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans s2)
  have Esum : ∑ j, Es j ≤ 4 * (3 * (CL * N2) / ρ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top s1
    rwa [ENNReal.toReal_sum fun j _ => Efin j,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (div_nonneg (by positivity) ρ0.le))] at h
  have Wsum : ∑ j, Ws j ≤ 4 * √(3 * S2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top s2
    rwa [ENNReal.toReal_sum fun j _ => Wfin j, ENNReal.toReal_ofReal (by positivity)] at h
  refine ⟨Rs, R0, fun i j hij => ?_, ?_⟩
  · have hPi := hJ.mem i
    have hPj := hJ.mem j
    rw [← hij] at hPj
    obtain ⟨tx, htx, ex⟩ := hPi
    obtain ⟨ty, hty, ey⟩ := hPj
    rcases (hJ.le (g i)).eq_or_lt with hlo | hlo
    · have : tx = ty := by
        have h1 := htx.1
        have h2 := htx.2
        have h3 := hty.1
        have h4 := hty.2
        linarith
      have e : P j = P i := by rw [← ex, ← ey, this]
      rw [e, sub_self, sub_self, mul_zero, sub_zero, abs_zero]
      exact R0 _
    have inR : ∀ t ∈ Icc (J (g i)).lo (J (g i)).hi,
        linePt (J (g i)).axis (J (g i)).level t ∈ closedSquare z (1 - a) := fun t ht =>
      good.sub ((isClosed_closedSquare _ _).frontier_subset (hJ.subset (g i) ⟨t, ht, rfl⟩))
    have eS : ∀ t ∈ Icc (J (g i)).lo (J (g i)).hi,
        Uc ((J (g i)).point t) = u (linePt (J (g i)).axis (J (g i)).level t) := by
      intro t ht
      rw [point_eq_linePt]
      exact eU _ (inR t ht)
    have eE : lineSeminormSq s (Ioo (J (g i)).lo (J (g i)).hi)
          (fun t => Uc ((J (g i)).point t)) =
        lineSeminormSq s (Icc (J (g i)).lo (J (g i)).hi)
          (fun t => u (linePt (J (g i)).axis (J (g i)).level t)) := by
      unfold lineSeminormSq
      rw [restrict_Ioo_eq_restrict_Icc]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Icc fun t' ht' => ?_
      simp only [eS t ht, eS t' ht']
    have short : (J (g i)).hi - (J (g i)).lo ≤ θ := hJ.short (g i)
    have inc := increment (s := s) (β := β) (CY := CY) (G := G) Q1o hu hv ν0.le hcr hlo
      (fun t ht => R_sub (inR t ht)) hβ hCY G0
      (fun t ht t' ht' => by
        refine (hψ _ (R_sub1 (inR t ht)) _ (R_sub1 (inR t' ht'))).trans ?_
        rw [norm_linePt_sub]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
      (fun w w' f h1 h2 h3 x hx y hy => young _ _ G w w' f hlo h1 h2 h3 x hx y hy)
      (by rw [← eE]; exact Efin (g i)) htx hty
    rw [← point_eq_linePt, ← point_eq_linePt, ex, ey, ← eE] at inc
    refine inc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (le_of_eq ?_) ν0.le))
    · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_pos.2 hlo).le short (by linarith))
        (mul_nonneg (Real.sqrt_nonneg _) G0)
    · have gm : ContinuousOn (fun t => ‖∇ u (linePt (J (g i)).axis (J (g i)).level t)‖)
          (Icc (J (g i)).lo (J (g i)).hi) :=
        (gradc.comp ((continuous_linePt (J (g i)).axis).comp
          (continuous_id.prodMk continuous_const)).continuousOn
          fun t ht => R_sub (inR t ht)).norm
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (gm.aestronglyMeasurable measurableSet_Icc)]
      change _ = (∫⁻ t in Ioo (J (g i)).lo (J (g i)).hi, ‖gc ((J (g i)).point t)‖ₑ).toReal
      rw [restrict_Ioo_eq_restrict_Icc]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [point_eq_linePt]
      simp only [eg _ (inR t ht), ofReal_norm]
  · have cs : ∑ j, √(Es j) ≤ √(n * (4 * (3 * (CL * N2) / ρ))) := by
      refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq).trans ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) Esum) (Nat.cast_nonneg _)
      exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt ENNReal.toReal_nonneg
    have cs2 : √(n * (4 * (3 * (CL * N2) / ρ))) ≤ √(12 * CG * CL) * √N2 / √θ := by
      have h1 : (n : ℝ) * (4 * (3 * (CL * N2) / ρ)) ≤ 12 * CG * CL * N2 / θ := by
        refine (mul_le_mul_of_nonneg_right hn
          (mul_nonneg (by norm_num) (div_nonneg (by positivity) ρ0.le))).trans (le_of_eq ?_)
        field_simp
        ring
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have pw : θ ^ (s + β - 1 / 2) / √θ = θ ^ (s + β - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub θ0]
      congr 1
      ring
    have t1 : len * ∑ j, √(Es j) ≤
        √CY * G * √(12 * CG * CL) * θ ^ (s + β - 1) * √N2 := by
      refine (mul_le_mul_of_nonneg_left (cs.trans cs2) len0).trans (le_of_eq ?_)
      rw [hlen, ← pw]
      ring
    have t2 : ν * ∑ j, Ws j ≤ 8 * δ := by
      refine (mul_le_mul_of_nonneg_left Wsum ν0.le).trans ?_
      have h1 : ν * √(3 * S2) ≤ 2 * δ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, δ2]
        have h2 : ν ^ 2 * (3 * S2) = ν * (3 * (ν * S2)) := by ring
        rw [h2]
        have h3 : 0 ≤ ν * S2 := mul_nonneg ν0.le S20
        have := mul_le_mul_of_nonneg_right hν.2 (show 0 ≤ 3 * (ν * S2) by linarith)
        linarith
      linarith
    rw [hRs]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add t1 t2

end PlanarASD.CurveLines

end
