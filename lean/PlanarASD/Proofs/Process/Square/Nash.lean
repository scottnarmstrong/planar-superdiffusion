module

public import PlanarASD.Proofs.Process.Square.Order
public import PlanarASD.Proofs.Process.Square.Dual
public import PlanarASD.Statements.Background.Process.Estimates
import PlanarASD.Proofs.PDE.Resolvent.Nash

/-! # The bound of Nash for the semigroup in a square

Proof of `EvolutionNash.Stmt` (§12.1). The maximum
principle and duality give `‖𝖳'_t g‖₁ ≤ ‖g‖₁` for the adjoint semigroup; Nash's inequality and the
energy identity give `y' ≤ -cνy²` for `y = ‖𝖳'_t g‖₂²`; duality gives the bound from `L²` to
`L^∞`. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

namespace SquareSemi

/-- A nonnegative function with `y' = -2νD` and `y² ≤ A D` decays like `A / (2νt)`. -/
theorem le_of_nash_ode {y D : ℝ → ℝ} {ν A t : ℝ} (hν : 0 < ν) (ht : 0 < t) (hA : 0 ≤ A)
    (hy : Continuous y) (hy0 : ∀ s, 0 ≤ y s) (hD : ∀ s, 0 ≤ D s)
    (hd : ∀ s, 0 < s → HasDerivAt y (-(2 * ν * D s)) s) (hN : ∀ s, 0 < s → y s ^ 2 ≤ A * D s) :
    y t ≤ A / (2 * ν * t) := by
  rcases (hy0 t).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  have hanti : AntitoneOn y (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hy.continuousOn (fun s hs => ?_)
      fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hd s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s hs.1).deriv, neg_nonpos]
      exact mul_nonneg (by positivity) (hD s)
  have hy' : ∀ s ∈ Icc 0 t, 0 < y s := fun s hs =>
    hpos.trans_le (hanti hs (right_mem_Icc.2 ht.le) hs.2)
  have hA' : 0 < A := by
    refine hA.lt_of_ne fun h => ?_
    have := hN t ht
    rw [← h, zero_mul] at this
    exact absurd this (not_le.2 (pow_pos hpos 2))
  have hmono : MonotoneOn (fun s => (y s)⁻¹ - 2 * ν / A * s) (Icc 0 t) := by
    have hder : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => (y s)⁻¹ - 2 * ν / A * s)
        (-(-(2 * ν * D s)) / y s ^ 2 - 2 * ν / A * 1) s := fun s hs =>
      ((hd s hs.1).inv (hy' s (Ioo_subset_Icc_self hs)).ne').sub
        ((hasDerivAt_id s).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      ((hy.continuousOn.inv₀ fun s hs => (hy' s hs).ne').sub
        (continuous_const.mul continuous_id).continuousOn) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hder s hs).deriv, neg_neg, mul_one, sub_nonneg,
        div_le_div_iff₀ hA' (pow_pos (hy' s (Ioo_subset_Icc_self hs)) 2)]
      have := mul_le_mul_of_nonneg_left (hN s hs.1) (by positivity : (0 : ℝ) ≤ 2 * ν)
      linarith
  have h1 := hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
  dsimp only at h1
  have h2 : 0 ≤ (y 0)⁻¹ := inv_nonneg.2 (hy0 0)
  have h3 : 2 * ν * t / A ≤ (y t)⁻¹ := by
    have e : 2 * ν * t / A = 2 * ν / A * t := by ring
    rw [e]
    linarith
  have h4 := inv_anti₀ (by positivity) h3
  rwa [inv_inv, inv_div] at h4

variable {l ν M M' : ℝ} {ψ : Plane → ℝ} {z : Plane}

/-- `|g| ≤ 1` implies `|𝖳_t g| ≤ 1`. -/
theorem abs_semigroup_le_one (h : Setting (openSquare z l) ν ψ M) (hψ : Continuous ψ) (t : ℝ)
    {g : HU (openSquare z l)} (hg : ∀ᵐ x ∂(volume.restrict (openSquare z l)), |g x| ≤ 1) :
    ∀ᵐ x ∂(volume.restrict (openSquare z l)), |orbit h g t x| ≤ 1 := by
  have hp : (g ⊔ 0 : HU (openSquare z l)) ∈ unitSet (openSquare z l) := by
    change ∀ᵐ x ∂(volume.restrict (openSquare z l)), _
    filter_upwards [hg, Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 2 (volume.restrict (openSquare z l))]
      with x h1 h2 h3
    rw [h2, Pi.sup_apply, h3, Pi.zero_apply]
    exact ⟨le_sup_right, sup_le (le_abs_self _ |>.trans h1) zero_le_one⟩
  have hn : (-g ⊔ 0 : HU (openSquare z l)) ∈ unitSet (openSquare z l) := by
    change ∀ᵐ x ∂(volume.restrict (openSquare z l)), _
    filter_upwards [hg, Lp.coeFn_sup (-g) 0, Lp.coeFn_neg g,
      Lp.coeFn_zero ℝ 2 (volume.restrict (openSquare z l))] with x h1 h2 h3 h4
    rw [h2, Pi.sup_apply, h3, h4, Pi.neg_apply, Pi.zero_apply]
    exact ⟨le_sup_right, sup_le (neg_le_abs _ |>.trans h1) zero_le_one⟩
  have e : g = (g ⊔ 0) - (-g ⊔ 0) := (posPart_sub_negPart g).symm
  have a := semigroup_mem_unitSet h hψ t.toNNReal hp
  have b := semigroup_mem_unitSet h hψ t.toNNReal hn
  have e' : orbit h g t = orbit h (g ⊔ 0) t - orbit h (-g ⊔ 0) t := by
    rw [← orbit_sub, ← e]
  rw [e']
  filter_upwards [a, b, Lp.coeFn_sub (orbit h (g ⊔ 0) t) (orbit h (-g ⊔ 0) t)] with x h1 h2 h3
  rw [h3, Pi.sub_apply, abs_le]
  change (0 ≤ orbit h (g ⊔ 0) t x ∧ orbit h (g ⊔ 0) t x ≤ 1) at h1
  change (0 ≤ orbit h (-g ⊔ 0) t x ∧ orbit h (-g ⊔ 0) t x ≤ 1) at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The adjoint semigroup is a contraction in `L¹`. -/
theorem integral_abs_orbit_le (h : Setting (openSquare z l) ν ψ M)
    (h' : Setting (openSquare z l) ν (fun x => -ψ x) M') (hψ : Continuous ψ)
    (G : HU (openSquare z l)) (t : ℝ) :
    ∫ x in openSquare z l, |orbit h' G t x| ≤ ∫ x in openSquare z l, |G x| := by
  have := Spaces.isFiniteMeasure_openSquare z l
  set w := orbit h' G t with hw
  set s : Plane → ℝ := fun x => if 0 ≤ w x then 1 else -1 with hs
  have hsm : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable w).measurable)
      measurable_const measurable_const
  have hs1 : ∀ x, |s x| = 1 := fun x => by
    rw [hs]
    dsimp only
    split_ifs <;> simp
  have hsL : MemLp s 2 (volume.restrict (openSquare z l)) :=
    (memLp_const (1 : ℝ)).of_le hsm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, hs1 x, norm_one])
  set S := hsL.toLp s with hS
  have hT := abs_semigroup_le_one h hψ t (g := S) (by
    filter_upwards [hsL.coeFn_toLp] with x hx
    rw [hx, hs1 x])
  have e : ∫ x in openSquare z l, |w x| = ∫ x in openSquare z l, G x * orbit h S t x := by
    have e1 : ∫ x in openSquare z l, |w x| = ⟪orbit h S 0, w⟫ := by
      rw [orbit_zero, inner_HU hsL.coeFn_toLp (ae_eq_refl _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      rw [hs]
      dsimp only
      split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (not_le.1 hx)]
    rw [e1, orbit_zero, hw, ← inner_orbit_dual h h' hψ, real_inner_comm,
      inner_HU (ae_eq_refl _) (ae_eq_refl _)]
  rw [e]
  have hi : Integrable (fun x => G x * orbit h S t x) (volume.restrict (openSquare z l)) :=
    (Lp.memLp G).integrable_mul (Lp.memLp (orbit h S t))
  refine integral_mono_ae hi ((Lp.memLp G).integrable one_le_two).abs ?_
  filter_upwards [hT] with x hx
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

/-- The bound from `L¹` to `L²` for the adjoint semigroup. -/
theorem norm_orbit_sq_le {C : ℝ} (hC : 0 < C)
    (hN : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      IntegrableOn u U →
      (∫ x in U, u x ^ 2) ^ 2 ≤ C * (∫ x in U, |u x|) ^ 2 * ∫ x in U, ‖p x‖ ^ 2)
    (h : Setting (openSquare z l) ν ψ M) (h' : Setting (openSquare z l) ν (fun x => -ψ x) M')
    (hψ : Continuous ψ) (G : HU (openSquare z l)) {t : ℝ} (ht : 0 < t) :
    ‖orbit h' G t‖ ^ 2 ≤ C * (∫ x in openSquare z l, |G x|) ^ 2 / (2 * ν * t) := by
  have := Spaces.isFiniteMeasure_openSquare z l
  refine le_of_nash_ode (y := fun s => ‖orbit h' G s‖ ^ 2) (D := fun s => ‖gradOrbit h' G s‖ ^ 2)
    h.pos ht (mul_nonneg hC.le (sq_nonneg _)) ((continuous_orbit h' G).norm.pow 2)
    (fun s => sq_nonneg _) (fun s => sq_nonneg _) (fun s hs => ?_) fun s hs => ?_
  · have d := (energy_deriv h' G hs).neg
    have e : (-fun r => -‖orbit h' G r‖ ^ 2) = fun r => ‖orbit h' G r‖ ^ 2 :=
      funext fun r => neg_neg _
    rwa [e] at d
  · have hV := mem_V.1 (orbit_mem_V h' G hs)
    have e1 : ‖orbit h' G s‖ ^ 2 = ∫ x in openSquare z l, orbit h' G s x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_HU (ae_eq_refl _) (ae_eq_refl _)]
      simp only [sq]
    have e2 : ‖gradOrbit h' G s‖ ^ 2 = ∫ x in openSquare z l, ‖gradOrbit h' G s x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_KU (ae_eq_refl _) (ae_eq_refl _)]
      simp only [real_inner_self_eq_norm_sq]
    have a := hN _ _ _ h.isOpen hV ((Lp.memLp (orbit h' G s)).integrable one_le_two)
    rw [← e1, ← e2] at a
    refine a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (sq_nonneg _))
    exact pow_le_pow_left₀ (integral_nonneg fun x => abs_nonneg _)
      (integral_abs_orbit_le h h' hψ G s) 2

/-- A function of `L²` whose integrals against `g` are bounded by `B ‖g‖₁` is bounded by `B`. -/
theorem ae_le_of_integral_mul_le {μ : Measure Plane} [IsFiniteMeasure μ] (w : Lp ℝ 2 μ) {B : ℝ}
    (hw : ∀ G : Lp ℝ 2 μ, ∫ x, w x * G x ∂μ ≤ B * ∫ x, |G x| ∂μ) : ∀ᵐ x ∂μ, w x ≤ B := by
  set A : Set Plane := {x | B < w x} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable w).measurable
  have hg : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const (1 : ℝ)).indicator hAm
  have h1 := hw (hg.toLp _)
  have e1 : ∫ x, w x * hg.toLp _ x ∂μ = ∫ x in A, w x ∂μ := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ A <;> simp [h]
  have e2 : ∫ x, |hg.toLp _ x| ∂μ = ∫ _ in A, (1 : ℝ) ∂μ := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ A <;> simp [h]
  rw [e1, e2, ← integral_const_mul] at h1
  simp only [mul_one] at h1
  have hi : IntegrableOn (fun x => w x - B) A μ :=
    (((Lp.memLp w).integrable one_le_two).sub (integrable_const B)).integrableOn
  have h2 : ∫ x in A, (w x - B) ∂μ ≤ 0 := by
    rw [integral_sub ((Lp.memLp w).integrable one_le_two).integrableOn
      (integrable_const B).integrableOn]
    linarith
  have h3 : 0 ≤ᵐ[μ.restrict A] fun x => w x - B := by
    filter_upwards [ae_restrict_mem hAm] with x hx
    exact sub_nonneg.2 (le_of_lt hx)
  have h4 := (integral_eq_zero_iff_of_nonneg_ae h3 hi).1
    (le_antisymm h2 (integral_nonneg_of_ae h3))
  have h5 : ∀ᵐ x ∂μ, x ∉ A := by
    have h6 : ∀ᵐ x ∂(μ.restrict A), False := by
      filter_upwards [h4, ae_restrict_mem hAm] with x hx hxA
      have : B < w x := hxA
      rw [Pi.zero_apply, sub_eq_zero] at hx
      exact this.ne' hx
    rw [ae_restrict_iff' hAm] at h6
    exact h6
  filter_upwards [h5] with x hx
  exact not_lt.1 hx

end SquareSemi

open SquareSemi

/-- The bound of Nash for the semigroup in a square, §12.1: from `L²` to `L^∞`. -/
theorem EvolutionNash.proof : EvolutionNash.Stmt := by
  obtain ⟨C, hC, hN⟩ := NashInequality.proof
  refine ⟨√(C / 2), Real.sqrt_pos.2 (half_pos hC), fun ν l t ψ f u z hν ht hψ hf hu => ?_⟩
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  set h' := setting_square hν hs.neg
  have := Spaces.isFiniteMeasure_openSquare z l
  obtain ⟨p, hu⟩ := hu
  set F := hf.toLp f with hF
  set K : ℝ := √(C / (2 * ν * t)) with hK
  have hbound : ∀ G : HU (openSquare z l), |⟪orbit h F t, G⟫| ≤
      K * ‖F‖ * ∫ x in openSquare z l, |G x| := by
    intro G
    have h1 := norm_orbit_sq_le hC hN h h' hψ G ht
    have h0 : 0 ≤ ∫ x in openSquare z l, |G x| := integral_nonneg fun x => abs_nonneg _
    have h2 : ‖orbit h' G t‖ ≤ K * ∫ x in openSquare z l, |G x| := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h0)).1 ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg hC.le (by positivity)), div_mul_eq_mul_div]
      exact h1
    rw [inner_orbit_dual h h' hψ]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have e : ∀ G : HU (openSquare z l),
      ∫ x in openSquare z l, orbit h F t x * G x = ⟪orbit h F t, G⟫ := fun G =>
    (inner_HU (ae_eq_refl _) (ae_eq_refl _)).symm
  have up : ∀ᵐ x ∂(volume.restrict (openSquare z l)), orbit h F t x ≤ K * ‖F‖ := by
    refine ae_le_of_integral_mul_le _ fun G => ?_
    rw [e]
    exact (le_abs_self _).trans (hbound G)
  have down : ∀ᵐ x ∂(volume.restrict (openSquare z l)), (-orbit h F t) x ≤ K * ‖F‖ := by
    refine ae_le_of_integral_mul_le _ fun G => ?_
    have e' : ∫ x in openSquare z l, (-orbit h F t) x * G x = -⟪orbit h F t, G⟫ := by
      rw [← inner_neg_left]
      exact (inner_HU (ae_eq_refl _) (ae_eq_refl _)).symm
    rw [e']
    exact (neg_le_abs _).trans (hbound G)
  have hb : ∀ᵐ x ∂(volume.restrict (openSquare z l)), ‖u t x‖ ≤ K * ‖F‖ := by
    filter_upwards [up, down, Lp.coeFn_neg (orbit h F t), evolution_eq_orbit h hf hu ht.le]
      with x h1 h2 h3 h4
    rw [h3, Pi.neg_apply] at h2
    rw [h4, Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.1 h2, h1⟩
  have hmeas : AEStronglyMeasurable (u t) (volume.restrict (openSquare z l)) :=
    (hu.memLp t ht.le).aestronglyMeasurable
  have e2 : eLpNorm f 2 (volume.restrict (openSquare z l)) = ‖F‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hKe : K = √(C / 2) * (ν * t) ^ (-(1 / 2) : ℝ) := by
    have hνt : 0 < ν * t := mul_pos hν ht
    rw [hK, Real.rpow_neg hνt.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (half_pos hC).le]
    congr 1
    field_simp
  refine (eLpNorm_le_of_ae_bound hmeas hb).trans (le_of_eq ?_)
  rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, e2, ← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg
      (mul_pos hν ht).le _)), hKe]

end PlanarASD
