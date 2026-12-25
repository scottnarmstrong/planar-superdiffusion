module

public import PlanarASD.Proofs.Contours.Lines.Grid
public import PlanarASD.Statements.Contours.Lines
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The conjugate function `v` of (9.5), proof of Proposition 9.2: its increments along a segment,
(9.6), and the determinant of the map `(u, v)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.CurveLines

lemma rot_apply_zero (g : Plane) : rot g 0 = -g 1 := rfl

lemma rot_apply_one (g : Plane) : rot g 1 = g 0 := rfl

lemma abs_rot_apply_le (g : Plane) (a : Fin 2) : |rot g a| ≤ ‖g‖ := by
  fin_cases a
  · change |-g 1| ≤ ‖g‖
    rw [abs_neg]
    exact PiLp.norm_apply_le g 1
  · exact PiLp.norm_apply_le g 0

lemma continuousOn_gradient {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u U) : ContinuousOn (∇ u) U :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hU (by norm_num))

lemma fderiv_apply_single (u : Plane → ℝ) (x : Plane) (a : Fin 2) :
    fderiv ℝ u x (EuclideanSpace.single a 1) = ∇ u x a := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- The derivative along a segment. -/
lemma hasDerivAt_line {u : Plane → ℝ} {a : Fin 2} {c t : ℝ}
    (hu : DifferentiableAt ℝ u (linePt a c t)) :
    HasDerivAt (fun t => u (linePt a c t)) (∇ u (linePt a c t) a) t := by
  have h1 : HasDerivAt (fun t => linePt a c t) (EuclideanSpace.single a (1 : ℝ)) t := by
    have e : (fun t => linePt a c t) =
        fun t => linePt a c 0 + t • EuclideanSpace.single a (1 : ℝ) :=
      funext fun t => linePt_eq_add a c t
    rw [e]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add
      (linePt a c 0)
  have h2 := hu.hasFDerivAt.comp_hasDerivAt t h1
  rwa [fderiv_apply_single] at h2

/-- **(9.6)**, proof of Proposition 9.2, on a horizontal or vertical segment. -/
lemma increment {U : Set Plane} (hU : IsOpen U) {u v ψ : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) {ν s β CY G c lo hi tx ty : ℝ} {a : Fin 2} (hν : 0 ≤ ν)
    (hcr : ∀ x ∈ U, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x)) (hlt : lo < hi)
    (hseg : ∀ t ∈ Icc lo hi, linePt a c t ∈ U) (hβ : 0 < β) (hCY : 0 ≤ CY) (hG : 0 ≤ G)
    (hg : ∀ t ∈ Icc lo hi, ∀ t' ∈ Icc lo hi,
      |ψ (linePt a c t) - ψ (linePt a c t')| ≤ G * |t - t'| ^ β)
    (young : ∀ (w w' g : ℝ → ℝ), ContinuousOn w' (Icc lo hi) →
      (∀ t ∈ Icc lo hi, HasDerivWithinAt w (w' t) (Icc lo hi) t) →
      (∀ t ∈ Icc lo hi, ∀ t' ∈ Icc lo hi, |g t - g t'| ≤ G * |t - t'| ^ β) →
      ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
        ENNReal.ofReal (|∫ t in x..y, (g t - g x) * w' t| ^ 2) ≤
          ENNReal.ofReal (CY * G ^ 2 * (hi - lo) ^ (2 * s + 2 * β - 1)) *
            lineSeminormSq s (Icc lo hi) w)
    (hE : lineSeminormSq s (Icc lo hi) (fun t => u (linePt a c t)) ≠ ∞)
    (htx : tx ∈ Icc lo hi) (hty : ty ∈ Icc lo hi) :
    |v (linePt a c ty) - v (linePt a c tx) -
        ψ (linePt a c tx) * (u (linePt a c ty) - u (linePt a c tx))| ≤
      √CY * G * (hi - lo) ^ (s + β - 1 / 2) *
          √(lineSeminormSq s (Icc lo hi) (fun t => u (linePt a c t))).toReal +
        ν * ∫ t in Icc lo hi, ‖∇ u (linePt a c t)‖ := by
  set w : ℝ → ℝ := fun t => u (linePt a c t) with hw
  set w' : ℝ → ℝ := fun t => ∇ u (linePt a c t) a with hw'
  set g : ℝ → ℝ := fun t => ψ (linePt a c t) with hgd
  set r : ℝ → ℝ := fun t => rot (∇ u (linePt a c t)) a with hr
  have len : 0 < hi - lo := sub_pos.2 hlt
  have Pc : Continuous fun t => linePt a c t :=
    (continuous_linePt a).comp (continuous_id.prodMk continuous_const)
  have gradc : ContinuousOn (fun t => ∇ u (linePt a c t)) (Icc lo hi) :=
    (continuousOn_gradient hU hu).comp Pc.continuousOn hseg
  have w'c : ContinuousOn w' (Icc lo hi) :=
    (PiLp.continuous_apply 2 _ a).comp_continuousOn gradc
  have rc : ContinuousOn r (Icc lo hi) := by
    have rotc : Continuous fun g : Plane => rot g a := by
      fin_cases a
      · exact (PiLp.continuous_apply 2 _ (1 : Fin 2)).neg
      · exact PiLp.continuous_apply 2 _ (0 : Fin 2)
    exact rotc.comp_continuousOn gradc
  have gc : ContinuousOn g (Icc lo hi) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    have h0 : Filter.Tendsto (fun t' : ℝ => G * |t' - t| ^ β) (nhds t) (nhds 0) := by
      have h1 : Continuous fun t' : ℝ => G * |t' - t| ^ β :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ => Or.inr hβ.le)
      have h2 := h1.tendsto t
      simpa [Real.zero_rpow hβ.ne'] using h2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually (gt_mem_nhds hε)),
      self_mem_nhdsWithin] with t' h1 h2
    rw [Real.dist_eq]
    exact (hg t' h2 t ht).trans_lt h1
  have diff : ∀ (f : Plane → ℝ), ContDiffOn ℝ 2 f U → ∀ t ∈ Icc lo hi,
      HasDerivAt (fun t => f (linePt a c t)) (∇ f (linePt a c t) a) t := fun f hf t ht =>
    hasDerivAt_line ((hf.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hseg t ht)))
  have sub : uIcc tx ty ⊆ Icc lo hi := ordConnected_Icc.uIcc_subset htx hty
  have dv : ∀ t ∈ uIcc tx ty, HasDerivAt (fun t => v (linePt a c t))
      (g t * w' t - ν * r t) t := by
    intro t ht
    have h := diff v hv t (sub ht)
    rw [hcr _ (hseg t (sub ht))] at h
    exact h
  have du : ∀ t ∈ uIcc tx ty, HasDerivAt w (w' t) t := fun t ht => diff u hu t (sub ht)
  have i1 : IntervalIntegrable w' volume tx ty := (w'c.mono sub).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => g t * w' t) volume tx ty :=
    ((gc.mul w'c).mono sub).intervalIntegrable
  have i3 : IntervalIntegrable r volume tx ty := (rc.mono sub).intervalIntegrable
  have f1 := intervalIntegral.integral_eq_sub_of_hasDerivAt dv (i2.sub (i3.const_mul ν))
  have f2 := intervalIntegral.integral_eq_sub_of_hasDerivAt du i1
  have e : v (linePt a c ty) - v (linePt a c tx) - g tx * (w ty - w tx) =
      (∫ t in tx..ty, (g t - g tx) * w' t) - ν * ∫ t in tx..ty, r t := by
    have e2 : ∫ t in tx..ty, (g t - g tx) * w' t =
        (∫ t in tx..ty, g t * w' t) - g tx * ∫ t in tx..ty, w' t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i2
        (i1.const_mul _)]
      exact intervalIntegral.integral_congr fun t _ => sub_mul _ _ _
    rw [e2, ← f2, ← f1, intervalIntegral.integral_sub i2 (i3.const_mul ν),
      intervalIntegral.integral_const_mul]
    ring
  change |v (linePt a c ty) - v (linePt a c tx) - g tx * (w ty - w tx)| ≤ _
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have h := young w w' g w'c (fun t ht => (diff u hu t ht).hasDerivWithinAt) hg tx htx ty hty
    set E := (lineSeminormSq s (Icc lo hi) w).toReal with hEd
    have E0 : 0 ≤ E := ENNReal.toReal_nonneg
    have X0 : 0 ≤ CY * G ^ 2 * (hi - lo) ^ (2 * s + 2 * β - 1) := by
      have := Real.rpow_nonneg len.le (2 * s + 2 * β - 1)
      positivity
    rw [← ENNReal.ofReal_toReal hE, ← hEd, ← ENNReal.ofReal_mul X0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg X0 E0), sq_abs] at h
    refine abs_le_of_sq_le_sq (h.trans (le_of_eq ?_)) ?_
    · have pw : (hi - lo) ^ (2 * s + 2 * β - 1) = ((hi - lo) ^ (s + β - 1 / 2)) ^ 2 := by
        rw [sq, ← Real.rpow_add len]
        congr 1
        ring
      rw [pw, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCY, Real.sq_sqrt E0]
    · have := Real.rpow_nonneg len.le (s + β - 1 / 2)
      positivity
  · rw [abs_mul, abs_of_nonneg hν]
    refine mul_le_mul_of_nonneg_left ?_ hν
    have ni : IntegrableOn (fun t => ‖∇ u (linePt a c t)‖) (Icc lo hi) :=
      gradc.norm.integrableOn_compact isCompact_Icc
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have sub' : uIoc tx ty ⊆ Icc lo hi := uIoc_subset_uIcc.trans sub
    refine (setIntegral_mono_on (rc.norm.integrableOn_compact isCompact_Icc |>.mono_set sub')
      (ni.mono_set sub') measurableSet_uIoc fun t _ => abs_rot_apply_le _ _).trans ?_
    exact setIntegral_mono_set ni (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall sub')

/-- The derivative of `(u, v)`. -/
@[expose] noncomputable def pairDeriv (u v : Plane → ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![fderiv ℝ u x, fderiv ℝ v x]

lemma hasFDerivAt_pair {u v : Plane → ℝ} {x : Plane} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (fun y => (!₂[u y, v y] : Plane)) (pairDeriv u v x) x := by
  have h : HasFDerivAt (fun y => ![u y, v y])
      (ContinuousLinearMap.pi ![fderiv ℝ u x, fderiv ℝ v x]) x := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    · exact hu.hasFDerivAt
    · exact hv.hasFDerivAt
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp x h

lemma det_pairDeriv {u v : Plane → ℝ} {x : Plane} {ν p : ℝ}
    (h : ∇ v x = p • ∇ u x - ν • rot (∇ u x)) :
    (pairDeriv u v x).det = -(ν * ‖∇ u x‖ ^ 2) := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hb
  have entry : ∀ i j : Fin 2, LinearMap.toMatrix b b (pairDeriv u v x).toLinearMap i j =
      (![∇ u x, ∇ v x] i) j := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have e : b j = EuclideanSpace.single j 1 := by simp [hb]
    have e2 : ∀ w : Plane, b.repr w i = w i := fun w => by simp [hb]
    rw [e, e2]
    fin_cases i
    · exact fderiv_apply_single u x j
    · exact fderiv_apply_single v x j
  change LinearMap.det (pairDeriv u v x).toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, entry, entry, entry, entry,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : ∇ v x 0 = p * ∇ u x 0 + ν * ∇ u x 1 := by
    rw [h]
    change p * ∇ u x 0 - ν * (-∇ u x 1) = _
    ring
  have h1 : ∇ v x 1 = p * ∇ u x 1 - ν * ∇ u x 0 := by
    rw [h]
    rfl
  change ∇ u x 0 * ∇ v x 1 - ∇ u x 1 * ∇ v x 0 = _
  rw [h0, h1]
  ring

end PlanarASD.CurveLines

end
