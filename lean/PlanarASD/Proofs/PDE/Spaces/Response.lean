module

public import PlanarASD.Statements.Background.PDE.Response
import PlanarASD.Proofs.PDE.Spaces.Dual
import PlanarASD.Proofs.PDE.Spaces.Equations
import PlanarASD.Proofs.PDE.Spaces.Product
import PlanarASD.Proofs.PDE.Spaces.Skew
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The matrix `C_ν(S)` of (1.9): the supremum is attained, the matrix is continuous and measurable
in the stream, and its characterization for a continuous stream. The maximizer of (1.9) is `V + w`
for the dual potential `(V, w)` of `DualPotential.Stmt`, and `ν ⨍ ∇u · ∇u' = e · ⨍ ∇u'` for every
solution `u'`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

variable {z : Plane} {l ν : ℝ} {ψ : Plane → ℝ}

private theorem memLp_mix {μ : Measure Plane} (ν : ℝ) (hψ : MemLp ψ ∞ μ) {a b : Plane → Plane}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) : MemLp (fun x => ν • a x + ψ x • rot (b x)) 2 μ :=
  (ha.const_smul ν).add (hψ.smul (r := 2) (memLp_rot hb))

/-- The Dirichlet problem without right side. -/
private theorem exists_solution_bdry {U : Set Plane} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hν : 0 < ν) (hψ : MemLp ψ ∞ (volume.restrict U))
    {V : Plane → ℝ} {pV : Plane → Plane} (hV : IsH1 U V pV) :
    ∃ u p, IsH10 U (u - V) (p - pV) ∧ IsWeakSolution U ν ψ 0 u p := by
  obtain ⟨u, p, h0, h1, heq, -⟩ := DirichletProblem.proof U hU hb ν hν ψ hψ V pV hV
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  exact ⟨u, p, h0, h1, fun w r hw => by simpa using heq w r hw⟩

/-- The solution of the first variation: `ν ∫ ∇u · ∇u' = ∫ e · ∇u'` for every solution `u'`. -/
private theorem exists_optimizer (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) (e : Plane) :
    ∃ u p, IsWeakSolution (openSquare z l) ν ψ 0 u p ∧
      ∀ u' p', IsWeakSolution (openSquare z l) ν ψ 0 u' p' →
        ∫ x in openSquare z l, ⟪e, p' x⟫ = ν * ∫ x in openSquare z l, ⟪p x, p' x⟫ := by
  have := isFiniteMeasure_openSquare z l
  obtain ⟨V, pV, w, r, hV, hw, h1, h2⟩ := DualPotential.proof z l hl ν hν ψ hψ e
  have m1 := memLp_mix ν hψ hV.gradMemLp hw.gradMemLp
  have m2 := memLp_mix ν hψ hw.gradMemLp hV.gradMemLp
  have hsol : IsWeakSolution (openSquare z l) ν ψ 0 (V + w) (pV + r) := by
    refine ⟨hV.add hw.toIsH1, fun ζ q hζ => ?_⟩
    have split : ∀ x, ⟪flux ν ψ (pV + r) x, q x⟫ =
        ⟪ν • pV x + ψ x • rot (r x), q x⟫ + ⟪ν • r x + ψ x • rot (pV x), q x⟫ := fun x => by
      rw [← inner_add_left]
      congr 1
      simp only [flux, Pi.add_apply, rot_add, smul_add]
      abel
    have zero : ∫ x in openSquare z l, ⟪e, q x⟫ = 0 := by
      rw [integral_inner (hζ.gradMemLp.integrable one_le_two),
        hζ.integral_grad (isBounded_openSquare z l), inner_zero_right]
    simp only [split, Pi.zero_apply, zero_mul, integral_zero]
    rw [integral_add (integrable_inner m1 hζ.gradMemLp) (integrable_inner m2 hζ.gradMemLp),
      h1 _ _ hζ.toIsH1, h2 _ _ hζ, zero, add_zero]
  refine ⟨V + w, pV + r, hsol, fun u' p' h' => ?_⟩
  have m3 := memLp_flux (ν := ν) hψ h'.gradMemLp
  have i1 := integrable_inner hsol.gradMemLp h'.gradMemLp
  have i2 := integrable_inner m3 hw.gradMemLp
  have split : ∀ x, ⟪ν • pV x + ψ x • rot (r x), p' x⟫ =
      ν * ⟪(pV + r) x, p' x⟫ - ⟪flux ν ψ p' x, r x⟫ := fun x => by
    simp only [flux, Pi.add_apply, inner_add_left, real_inner_smul_left]
    rw [inner_rot_comm (r x) (p' x), real_inner_comm (r x) (p' x)]
    ring
  have h0 : ∫ x in openSquare z l, ⟪flux ν ψ p' x, r x⟫ = 0 := by
    simpa using h'.eqn _ _ hw
  rw [← h1 _ _ h'.toIsH1]
  simp only [split]
  rw [integral_sub (i1.const_mul ν) i2, integral_const_mul, h0, sub_zero]

private theorem inner_average {S : Set Plane} [IsFiniteMeasure (volume.restrict S)] (e : Plane)
    {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict S)) :
    ⟪e, ⨍ x in S, p x⟫ = (volume.real S)⁻¹ * ∫ x in S, ⟪e, p x⟫ := by
  rw [setAverage_eq, real_inner_smul_right, integral_inner (hp.integrable one_le_two)]

/-- `2 ∫ a·b - ∫ |b|² ≤ ∫ |a|²`. -/
private theorem two_inner_sub_le {μ : Measure Plane} {a b : Plane → Plane} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    2 * (∫ x, ⟪a x, b x⟫ ∂μ) - ∫ x, ‖b x‖ ^ 2 ∂μ ≤ ∫ x, ‖a x‖ ^ 2 ∂μ := by
  have i1 := integrable_inner ha hb
  have i2 : Integrable (fun x => ‖b x‖ ^ 2) μ := hb.integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun x => ‖a x‖ ^ 2) μ := ha.integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_sub (i1.const_mul 2) i2]
  refine integral_mono ((i1.const_mul 2).sub i2) i3 fun x => ?_
  have h := sq_nonneg ‖a x - b x‖
  rw [norm_sub_sq_real] at h
  change 2 * ⟪a x, b x⟫ - ‖b x‖ ^ 2 ≤ ‖a x‖ ^ 2
  linarith

/-- The maximizer of (1.9) and the value of the supremum. -/
private theorem exists_maximizer (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) (e : Plane) :
    ∃ u p, IsWeakSolution (openSquare z l) ν ψ 0 u p ∧
      (∀ u' p', IsWeakSolution (openSquare z l) ν ψ 0 u' p' →
        ∫ x in openSquare z l, ⟪e, p' x⟫ = ν * ∫ x in openSquare z l, ⟪p x, p' x⟫) ∧
      IsGreatest (responseValues (openSquare z l) ν ψ e)
        (ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) ∧
      ⟪e, ⨍ x in openSquare z l, p x⟫ = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 := by
  have := isFiniteMeasure_openSquare z l
  obtain ⟨u, p, hu, hid⟩ := exists_optimizer hl hν hψ e
  have hc : 0 ≤ (volume.real (openSquare z l))⁻¹ := by positivity
  have h1 : ⟪e, ⨍ x in openSquare z l, p x⟫ = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 := by
    rw [inner_average e hu.gradMemLp, hid u p hu, setAverage_eq, smul_eq_mul]
    simp only [real_inner_self_eq_norm_sq]
    ring
  refine ⟨u, p, hu, hid, ⟨⟨u, p, hu, by rw [h1]; ring⟩, ?_⟩, h1⟩
  rintro m ⟨u', p', h', rfl⟩
  rw [inner_average e h'.gradMemLp, hid u' p' h', setAverage_eq, setAverage_eq, smul_eq_mul,
    smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (two_inner_sub_le hu.gradMemLp h'.gradMemLp)
    (mul_nonneg hc hν.le)
  linear_combination h

/-- `0 ≤ e·C_ν(S)e ≤ ν⁻¹|e|²`. -/
private theorem responseForm_bounds (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) (e : Plane) :
    0 ≤ responseForm (openSquare z l) ν ψ e ∧
      responseForm (openSquare z l) ν ψ e ≤ ν⁻¹ * ‖e‖ ^ 2 := by
  have := isFiniteMeasure_openSquare z l
  obtain ⟨u, p, hu, hid, hg, h1⟩ := exists_maximizer hl hν hψ e
  have hF : responseForm (openSquare z l) ν ψ e = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
    hg.csSup_eq
  have hpos : 0 < volume.real (openSquare z l) :=
    ENNReal.toReal_pos (volume_openSquare_ne_zero z hl) (volume_openSquare_ne_top z l)
  have ip : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict (openSquare z l)) :=
    hu.gradMemLp.integrable_norm_pow two_ne_zero
  have nn : 0 ≤ ∫ x in openSquare z l, ‖p x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [hF, setAverage_eq, smul_eq_mul]
  refine ⟨mul_nonneg hν.le (mul_nonneg (inv_nonneg.2 hpos.le) nn), ?_⟩
  have key : ν * (∫ x in openSquare z l, ‖p x‖ ^ 2) ≤
      ν / 2 * (∫ x in openSquare z l, ‖p x‖ ^ 2) +
        volume.real (openSquare z l) * (‖e‖ ^ 2 / (2 * ν)) := by
    have e1 : ν * (∫ x in openSquare z l, ‖p x‖ ^ 2) = ∫ x in openSquare z l, ⟪e, p x⟫ := by
      rw [hid u p hu]
      simp only [real_inner_self_eq_norm_sq]
    have e2 : ∫ x in openSquare z l, (ν / 2 * ‖p x‖ ^ 2 + ‖e‖ ^ 2 / (2 * ν)) =
        ν / 2 * (∫ x in openSquare z l, ‖p x‖ ^ 2) +
          volume.real (openSquare z l) * (‖e‖ ^ 2 / (2 * ν)) := by
      rw [integral_add (ip.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const,
        smul_eq_mul]
    rw [← e2, e1]
    refine integral_mono (integrable_inner (memLp_const e) hu.gradMemLp)
      ((ip.const_mul _).add (integrable_const _)) fun x => ?_
    have h4 : 0 ≤ ‖ν • p x - e‖ ^ 2 / (2 * ν) := by positivity
    have h5 : ‖ν • p x - e‖ ^ 2 / (2 * ν) =
        ν / 2 * ‖p x‖ ^ 2 + ‖e‖ ^ 2 / (2 * ν) - ⟪e, p x⟫ := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm e (p x),
        Real.norm_of_nonneg hν.le]
      field_simp
      ring
    change ⟪e, p x⟫ ≤ ν / 2 * ‖p x‖ ^ 2 + ‖e‖ ^ 2 / (2 * ν)
    linarith
  have h2 : ν * (∫ x in openSquare z l, ‖p x‖ ^ 2) ≤
      volume.real (openSquare z l) * (‖e‖ ^ 2 / ν) := by
    have h3 : volume.real (openSquare z l) * (‖e‖ ^ 2 / ν) =
        2 * (volume.real (openSquare z l) * (‖e‖ ^ 2 / (2 * ν))) := by
      field_simp
    rw [h3]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hpos.le)
  rw [← mul_assoc _ (volume.real _), inv_mul_cancel₀ hpos.ne', one_mul] at h6
  calc ν * ((volume.real (openSquare z l))⁻¹ * ∫ x in openSquare z l, ‖p x‖ ^ 2)
      = (volume.real (openSquare z l))⁻¹ * (ν * ∫ x in openSquare z l, ‖p x‖ ^ 2) := by ring
    _ ≤ ‖e‖ ^ 2 / ν := h6
    _ = ν⁻¹ * ‖e‖ ^ 2 := by ring

/-- `e·C_ν(S)e > 0` for `e ≠ 0`, by the solution with the boundary values `e · x`. -/
private theorem responseForm_pos (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) {e : Plane} (he : e ≠ 0) :
    0 < responseForm (openSquare z l) ν ψ e := by
  have := isFiniteMeasure_openSquare z l
  refine (responseForm_bounds hl hν hψ e).1.lt_of_ne fun h0 => he ?_
  obtain ⟨u, p, hu, hid, hg, -⟩ := exists_maximizer hl hν hψ e
  obtain ⟨θ, hθ, h1θ⟩ := exists_isTest_one_nhds (isBounded_openSquare z l).isCompact_closure
    isOpen_univ (subset_univ _)
  have hlin : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => ⟪e, x⟫ := (innerSL ℝ e).contDiff
  have htest := hθ.smooth_mul hlin
  have hV : IsH1 (openSquare z l) (fun x => ⟪e, x⟫ * θ x) (fun _ => e) := by
    refine ((htest.isH1 univ Subset.rfl).mono (isOpen_openSquare z l)
      (subset_univ _)).congr_ae EventuallyEq.rfl
      (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet fun x hx => ?_)
    have h : (fun y => ⟪e, y⟫ * θ y) =ᶠ[𝓝 x] fun y => ⟪e, y⟫ := by
      filter_upwards [h1θ x (subset_closure hx)] with y hy
      rw [hy, mul_one]
    have hgrad : HasGradientAt (fun y : Plane => ⟪e, y⟫) e x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ e).hasFDerivAt
    rw [h.gradient_eq, hgrad.gradient]
  obtain ⟨u', p', hd, hu'⟩ := exists_solution_bdry (isOpen_openSquare z l)
    (isBounded_openSquare z l) hν hψ hV
  have hint : ∫ x in openSquare z l, p' x = volume.real (openSquare z l) • e := by
    have h := hd.integral_grad (isBounded_openSquare z l)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hu'.gradMemLp.integrable one_le_two) (integrable_const _), sub_eq_zero,
      setIntegral_const] at h
    exact h
  have hF : responseForm (openSquare z l) ν ψ e = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
    hg.csSup_eq
  have hpos : 0 < volume.real (openSquare z l) :=
    ENNReal.toReal_pos (volume_openSquare_ne_zero z hl) (volume_openSquare_ne_top z l)
  rw [hF, setAverage_eq, smul_eq_mul] at h0
  have ip : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict (openSquare z l)) :=
    hu.gradMemLp.integrable_norm_pow two_ne_zero
  have hz : ∫ x in openSquare z l, ‖p x‖ ^ 2 = 0 := by
    have h := h0.symm
    rw [mul_eq_zero, mul_eq_zero, inv_eq_zero] at h
    exact (h.resolve_left hν.ne').resolve_left hpos.ne'
  have hp := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) ip).1 hz
  have h2 : ∫ x in openSquare z l, ⟪p x, p' x⟫ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp] with x hx
    have hx0 : p x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
    simp [hx0]
  have h3 := hid u' p' hu'
  rw [h2, mul_zero, integral_inner (hu'.gradMemLp.integrable one_le_two), hint,
    real_inner_smul_right, mul_eq_zero] at h3
  exact inner_self_eq_zero.1 (h3.resolve_left hpos.ne')

/-- The linear map `e ↦ C_ν(S) e`, as a function with its two properties. -/
private theorem exists_operator (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) :
    ∃ A : Plane → Plane, (∀ e f, ⟪e, A f⟫ = ⟪f, A e⟫) ∧
      ∀ e, responseForm (openSquare z l) ν ψ e = ⟪e, A e⟫ := by
  have := isFiniteMeasure_openSquare z l
  choose u p hu hid hg h1 using fun e => exists_maximizer (z := z) hl hν hψ e
  refine ⟨fun e => ⨍ x in openSquare z l, p e x, fun e f => ?_, fun e => ?_⟩
  · rw [inner_average e (hu f).gradMemLp, inner_average f (hu e).gradMemLp,
      hid e _ _ (hu f), hid f _ _ (hu e)]
    simp only [real_inner_comm]
  · rw [h1]
    exact (hg e).csSup_eq

/-- The matrix: symmetric, with `e·C e` the value of the supremum. -/
private theorem coarseInv_props (hl : 0 < l) (hν : 0 < ν)
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) :
    (coarseInv (openSquare z l) ν ψ).IsSymm ∧
      (∀ e : Plane, e.ofLp ⬝ᵥ (coarseInv (openSquare z l) ν ψ).mulVec e.ofLp =
        responseForm (openSquare z l) ν ψ e) ∧
      ∀ i, coarseInv (openSquare z l) ν ψ i i =
        responseForm (openSquare z l) ν ψ (EuclideanSpace.single i 1) := by
  obtain ⟨A, hsym, hA⟩ := exists_operator hl hν hψ
  have entry : ∀ i j, coarseInv (openSquare z l) ν ψ i j =
      ⟪EuclideanSpace.single i (1 : ℝ), A (EuclideanSpace.single j 1)⟫ := fun i j => by
    obtain ⟨a, ha⟩ : ∃ a : Plane, a = EuclideanSpace.single i 1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Plane, b = EuclideanSpace.single j 1 := ⟨_, rfl⟩
    have h : ⟪a + b, A (a + b)⟫ = ⟪a, A a⟫ + ⟪b, A b⟫ + 2 * ⟪a, A b⟫ := by
      rw [inner_add_left, hsym a (a + b), hsym b (a + b), inner_add_left, inner_add_left,
        hsym b a]
      ring
    change (responseForm _ ν ψ (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) -
      responseForm _ ν ψ (EuclideanSpace.single i 1) -
      responseForm _ ν ψ (EuclideanSpace.single j 1)) / 2 = _
    rw [← ha, ← hb, hA, hA, hA, h]
    ring
  have symm : (coarseInv (openSquare z l) ν ψ).IsSymm :=
    Matrix.IsSymm.ext fun i j => by rw [entry, entry, hsym]
  refine ⟨symm, fun e => ?_, fun i => by rw [entry, hA]⟩
  have dec : e = e 0 • EuclideanSpace.single 0 (1 : ℝ) + e 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have mv : ∀ i, (coarseInv (openSquare z l) ν ψ).mulVec e.ofLp i = A e i := fun i => by
    have h : ⟪e, A (EuclideanSpace.single i 1)⟫ = A e i := by
      rw [hsym, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [← h]
    conv_rhs => arg 2; rw [dec]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, entry]
    rw [hsym (EuclideanSpace.single i 1), hsym (EuclideanSpace.single i 1)]
    have a0 := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single i 1)
    have a1 := hsym (EuclideanSpace.single 1 1) (EuclideanSpace.single i 1)
    rw [a0, a1]
    ring
  rw [hA]
  simp only [dotProduct, mv, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  ring

private theorem memLp_stream (hψ : Continuous ψ) :
    MemLp ψ ∞ (volume.restrict (openSquare z l)) := by
  have := isFiniteMeasure_openSquare z l
  obtain ⟨C, hC⟩ := (isBounded_openSquare z l).isCompact_closure.exists_bound_of_continuousOn
    hψ.continuousOn
  exact memLp_top_of_bound hψ.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet
      fun x hx => hC x (subset_closure hx))

/-- One side of the continuity in the stream. -/
private theorem responseForm_sub_le (hl : 0 < l) (hν : 0 < ν) {ε : ℝ} {ψ' : Plane → ℝ}
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l)))
    (hψ' : MemLp ψ' ∞ (volume.restrict (openSquare z l)))
    (hε : ∀ᵐ x ∂volume.restrict (openSquare z l), |ψ' x - ψ x| ≤ ε) (e : Plane) :
    responseForm (openSquare z l) ν ψ e - responseForm (openSquare z l) ν ψ' e ≤
      ((1 + ε / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2) := by
  have := isFiniteMeasure_openSquare z l
  have hε0 : 0 ≤ ε := by
    have : NeZero (volume.restrict (openSquare z l)) :=
      ⟨by simpa using volume_openSquare_ne_zero z hl⟩
    obtain ⟨x, hx⟩ := hε.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨u, p, hu, hid, hg, -⟩ := exists_maximizer hl hν hψ e
  obtain ⟨u', p', hd, hu'⟩ := exists_solution_bdry (isOpen_openSquare z l)
    (isBounded_openSquare z l) hν hψ' hu.toIsH1
  have stab := SolutionStability.proof (openSquare z l) (isOpen_openSquare z l)
    (isBounded_openSquare z l) ν ε hν ψ ψ' hψ hψ' hε u u' p p' hu hu' hd
  have hbd := responseForm_bounds hl hν hψ e
  have hF : responseForm (openSquare z l) ν ψ e = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
    hg.csSup_eq
  -- the `L²` norms
  have hP := norm_toLp_sq hu.gradMemLp
  have hQ := norm_toLp_sq hu'.gradMemLp
  have hD := norm_toLp_sq (hu'.gradMemLp.sub hu.gradMemLp)
  rw [MemLp.toLp_sub hu'.gradMemLp hu.gradMemLp] at hD
  simp only [Pi.sub_apply] at hD
  rw [← hD, ← hP] at stab
  have hDP : ‖hu'.gradMemLp.toLp p' - hu.gradMemLp.toLp p‖ ≤
      ε / ν * ‖hu.gradMemLp.toLp p‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm]
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rwa [mul_pow, mul_pow]
  have hQP : ‖hu'.gradMemLp.toLp p'‖ ≤ (1 + ε / ν) * ‖hu.gradMemLp.toLp p‖ := by
    have h := norm_le_norm_add_norm_sub' (hu'.gradMemLp.toLp p') (hu.gradMemLp.toLp p)
    rw [add_mul, one_mul]
    exact h.trans (add_le_add le_rfl hDP)
  have hsq : ∫ x in openSquare z l, ‖p' x‖ ^ 2 ≤
      (1 + ε / ν) ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2 := by
    rw [← hP, ← hQ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hQP 2
  -- the value of `u'`
  have hint : ∫ x in openSquare z l, p' x = ∫ x in openSquare z l, p x := by
    have h := hd.integral_grad (isBounded_openSquare z l)
    simp only [Pi.sub_apply] at h
    rwa [integral_sub (hu'.gradMemLp.integrable one_le_two)
      (hu.gradMemLp.integrable one_le_two), sub_eq_zero] at h
  have hval : 2 * ⟪e, ⨍ x in openSquare z l, p' x⟫ - ν * ⨍ x in openSquare z l, ‖p' x‖ ^ 2 ≤
      responseForm (openSquare z l) ν ψ' e := by
    obtain ⟨v, q, -, -, hg', -⟩ := exists_maximizer hl hν hψ' e
    have h : responseForm (openSquare z l) ν ψ' e = ν * ⨍ x in openSquare z l, ‖q x‖ ^ 2 :=
      hg'.csSup_eq
    rw [h]
    exact hg'.2 ⟨u', p', hu', rfl⟩
  have havg : ⨍ x in openSquare z l, p' x = ⨍ x in openSquare z l, p x := by
    rw [setAverage_eq, setAverage_eq, hint]
  have h1 : ⟪e, ⨍ x in openSquare z l, p x⟫ = responseForm (openSquare z l) ν ψ e := by
    rw [inner_average e hu.gradMemLp, hid u p hu, hF, setAverage_eq, smul_eq_mul]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have h2 : ν * ⨍ x in openSquare z l, ‖p' x‖ ^ 2 ≤
      (1 + ε / ν) ^ 2 * responseForm (openSquare z l) ν ψ e := by
    rw [hF, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ ν * (volume.real (openSquare z l))⁻¹ by positivity)
    linear_combination h
  rw [havg, h1] at hval
  have hk : 0 ≤ (1 + ε / ν) ^ 2 - 1 := by
    have : 0 ≤ ε / ν := by positivity
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hbd.2 hk
  linarith

end Spaces

open Spaces

/-- The supremum is attained. -/
theorem ResponseAttained.proof : ResponseAttained.Stmt := by
  intro z l hl ν hν ψ hψ e
  obtain ⟨u, p, hu, -, hg, h1⟩ := exists_maximizer hl hν hψ e
  have hF : responseForm (openSquare z l) ν ψ e = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
    hg.csSup_eq
  rw [hF]
  exact ⟨hg, u, p, hu, h1, rfl⟩

/-- The matrix `C_ν(S)`. -/
theorem CoarseInvForm.proof : CoarseInvForm.Stmt := by
  intro z l hl ν hν ψ hψ
  obtain ⟨symm, form, -⟩ := coarseInv_props hl hν hψ
  have herm : (coarseInv (openSquare z l) ν ψ).IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨form, Matrix.PosDef.of_dotProduct_mulVec_pos herm fun x hx => ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all ν⁻¹)).sub herm) fun x => ?_⟩
  · have he : (WithLp.toLp 2 x : Plane) ≠ 0 := fun h => hx (by simpa using congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact (responseForm_pos hl hν hψ he).trans_eq (form _).symm
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    have h := (responseForm_bounds hl hν hψ (WithLp.toLp 2 x)).2
    rw [← form (WithLp.toLp 2 x)] at h
    have n : ‖(WithLp.toLp 2 x : Plane)‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq]
    rwa [n] at h

/-- The matrix for a continuous stream. -/
theorem CoarseInvChar.proof : CoarseInvChar.Stmt := by
  intro z l hl ν hν ψ hψc
  have hψ := memLp_stream (z := z) (l := l) hψc
  obtain ⟨symm, form, diag⟩ := coarseInv_props hl hν hψ
  have htr : (coarseInv (openSquare z l) ν ψ).trace =
      responseForm (openSquare z l) ν ψ (EuclideanSpace.single 0 1) +
        responseForm (openSquare z l) ν ψ (EuclideanSpace.single 1 1) := by
    rw [Matrix.trace_fin_two, diag, diag]
  have h0 := responseForm_bounds hl hν hψ (EuclideanSpace.single 0 1)
  have h1 := responseForm_bounds hl hν hψ (EuclideanSpace.single 1 1)
  refine ⟨symm, fun e => ?_, htr, ?_, ?_⟩
  · have hs : ∑ i, ∑ j, e i * coarseInv (openSquare z l) ν ψ i j * e j =
        responseForm (openSquare z l) ν ψ e := by
      rw [← form e]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    obtain ⟨u, p, -, -, hg, -⟩ := exists_maximizer hl hν hψ e
    have hF : responseForm (openSquare z l) ν ψ e = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
      hg.csSup_eq
    rw [hs, hF]
    exact hg.isLUB
  · rw [htr]
    exact add_nonneg h0.1 h1.1
  · rw [htr]
    have n : ∀ i : Fin 2, ‖(EuclideanSpace.single i (1 : ℝ) : Plane)‖ = 1 := fun i => by simp
    have a := h0.2
    have b := h1.2
    rw [n, one_pow, mul_one] at a b
    linarith

/-- Continuity in the stream. -/
theorem ResponseContinuous.proof : ResponseContinuous.Stmt := by
  intro z l hl ν ε hν ψ ψ' hψ hψ' hε e
  rw [abs_sub_le_iff]
  refine ⟨responseForm_sub_le hl hν hψ' hψ ?_ e, responseForm_sub_le hl hν hψ hψ' hε e⟩
  filter_upwards [hε] with x hx
  rwa [abs_sub_comm]

/-- Measurability in the stream. -/
theorem ResponseMeasurable.proof : ResponseMeasurable.Stmt := by
  intro Ω _ ψ hm hc z l hl ν hν e
  have := isFiniteMeasure_openSquare z l
  obtain ⟨K, hK⟩ : ∃ K : Set Plane, K = closure (openSquare z l) := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ (isBounded_openSquare z l).isCompact_closure
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  obtain ⟨G, hG⟩ : ∃ G : Ω → C(K, ℝ), ∀ o (x : K), G o x = ψ o x :=
    ⟨fun o => ⟨fun x => ψ o x, (hc o).comp continuous_subtype_val⟩, fun _ _ => rfl⟩
  have hGm : Measurable G := ContinuousMap.measurable_iff_eval.2 fun x => by
    simp only [hG]
    exact hm x
  obtain ⟨ext, hext⟩ : ∃ ext : C(K, ℝ) → Plane → ℝ, ∀ g,
      ext g = Function.extend Subtype.val g 0 := ⟨_, fun _ => rfl⟩
  have val : ∀ g x (hx : x ∈ K), ext g x = g ⟨x, hx⟩ := fun g x hx => by
    rw [hext]
    exact Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩
  have hsub : ∀ x ∈ openSquare z l, x ∈ K := fun x hx => hK ▸ subset_closure hx
  have hae : ∀ g g' : C(K, ℝ), ∀ᵐ x ∂volume.restrict (openSquare z l),
      |ext g' x - ext g x| ≤ dist g' g := fun g g' =>
    ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet fun x hx => by
      rw [val _ x (hsub x hx), val _ x (hsub x hx), ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist _
  have hmem : ∀ g : C(K, ℝ), MemLp (ext g) ∞ (volume.restrict (openSquare z l)) := fun g => by
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    have hmeas : Measurable (ext g) := by
      rw [hext]
      exact (MeasurableEmbedding.subtype_coe hKm).measurable_extend g.continuous.measurable
        measurable_const
    refine memLp_top_of_bound hmeas.aestronglyMeasurable ‖g‖
      (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet fun x hx => ?_)
    rw [val _ x (hsub x hx)]
    exact g.norm_coe_le_norm _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(K, ℝ) → ℝ, ∀ g, Φ g = responseForm (openSquare z l) ν (ext g) e :=
    ⟨_, fun _ => rfl⟩
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun g => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun g' => ((1 + dist g' g / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2)) (fun g' => ?_) ?_)
    · rw [hΦ, hΦ, Real.norm_eq_abs]
      exact ResponseContinuous.proof z l hl ν (dist g' g) hν (ext g) (ext g') (hmem g) (hmem g')
        (hae g g') e
    · have h : Continuous fun g' => ((1 + dist g' g / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2) := by
        fun_prop
      simpa using h.tendsto g
  have eq : ∀ o, responseForm (openSquare z l) ν (ψ o) e = Φ (G o) := fun o => by
    have h := ResponseContinuous.proof z l hl ν 0 hν (ext (G o)) (ψ o) (hmem _)
      (memLp_stream (hc o))
      (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet fun x hx => by
        rw [val _ x (hsub x hx), hG, sub_self, abs_zero]) e
    rw [zero_div, add_zero, one_pow, sub_self, zero_mul] at h
    rw [hΦ]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  simp only [eq]
  exact hΦc.measurable.comp hGm

end PlanarASD
