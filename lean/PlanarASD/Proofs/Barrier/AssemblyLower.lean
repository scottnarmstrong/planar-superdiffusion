module

public import PlanarASD.Statements.Barrier.Lower
public import PlanarASD.Statements.Section3.Barrier
public import PlanarASD.Statements.Section3.LowerBound
public import PlanarASD.Statements.Inverse.Elementary
public import PlanarASD.Statements.Background.PDE.Response
public import PlanarASD.Defs.Scales
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Proposition 8.1 from Proposition 3.3 and `BarrierResponse`, §8.4. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

namespace BarrierAsm

/-- The inequality of Cauchy and Schwarz in the form of the proof of Proposition 8.1. -/
theorem measure_sq_le {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} {X Y : Ω → ℝ≥0∞}
    (hX : AEMeasurable X κ) (hY : AEMeasurable Y κ) (h : ∀ᵐ ω ∂κ, 1 ≤ X ω * Y ω) :
    κ univ ^ 2 ≤ (∫⁻ ω, X ω ∂κ) * ∫⁻ ω, Y ω ∂κ := by
  have h1 : κ univ ≤ ∫⁻ ω, ((fun ω => X ω ^ (1 / 2 : ℝ)) * fun ω => Y ω ^ (1 / 2 : ℝ)) ω ∂κ := by
    rw [← lintegral_one]
    refine lintegral_mono_ae (h.mono fun ω hω => ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.one_le_rpow hω (by norm_num)
  have h2 := h1.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq κ Real.HolderConjugate.two_two
    (hX.pow_const _) (hY.pow_const _))
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e] at h2
  calc κ univ ^ 2 ≤ _ := pow_le_pow_left' h2 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
      simp only [Nat.cast_ofNat, e]

theorem isCompact_closedSquare (z : Plane) (l : ℝ) : IsCompact (closedSquare z l) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [closedSquare, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨|l|, fun x hx => ?_⟩
    rw [mem_closedBall_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
    have h0 := hx 0
    have h1 := hx 1
    have hl := le_abs_self l
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    exact ⟨abs_nonneg _, by nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]⟩

theorem memLp_square (z : Plane) (l : ℝ) {f : Plane → ℝ} (hf : Continuous f) :
    MemLp f ∞ (volume.restrict (openSquare z l)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedSquare z l).exists_bound_of_continuousOn hf.continuousOn
  have ho : MeasurableSet (openSquare z l) := by
    simp only [openSquare, ofPred_forall]
    exact MeasurableSet.iInter fun i => (isOpen_lt (by fun_prop) continuous_const).measurableSet
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem ho).mono fun x hx => hC x fun i => (hx i).le)

/-- `e₁·C_ν(S)e₁` for a square of side one: it is a random variable with the mean `c(ν)`. -/
theorem lintegral_response (hF : CoarseInvForm.Stmt) (hM : InverseMean.Stmt) {φ : Plane → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) (z : Plane) {ν : ℝ}
    (hν : 0 < ν) :
    AEMeasurable (fun ω => ENNReal.ofReal
      (responseForm (openSquare z 1) ν (ψ ω) (EuclideanSpace.single 0 1))) P ∧
    ∫⁻ ω, ENNReal.ofReal (responseForm (openSquare z 1) ν (ψ ω) (EuclideanSpace.single 0 1)) ∂P =
      ENNReal.ofReal (meanInv P (fun ω => ψ ω) ν) := by
  have hb : ∀ ω, MemLp (ψ ω) ∞ (volume.restrict (openSquare z 1)) := fun ω =>
    memLp_square z 1 (ψ ω).continuous
  have he : ∀ ω, responseForm (openSquare z 1) ν (ψ ω) (EuclideanSpace.single 0 1) =
      coarseInv (openSquare z 1) ν (ψ ω) 0 0 := fun ω => by
    rw [← (hF z 1 one_pos ν hν (ψ ω) (hb ω)).1]
    simp [Matrix.mulVec, dotProduct]
  have hp : ∀ ω, 0 ≤ coarseInv (openSquare z 1) ν (ψ ω) 0 0 := fun ω =>
    (hF z 1 one_pos ν hν (ψ ω) (hb ω)).2.1.posSemidef.diag_nonneg
  obtain ⟨hi, hm⟩ := hM φ μ hφ hμ γ hγ Ω P ψ hψ z ν hν 0 0
  simp only [he]
  refine ⟨hi.aemeasurable.ennreal_ofReal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp), hm]
  simp

theorem rpow_neg_le {r t F : ℝ} (hr : 0 < r) (h1 : r ≤ t) (h2 : t ≤ 3 * r) :
    t ^ (-F) ≤ 3 ^ |F| * r ^ (-F) := by
  have ht : 0 < t := hr.trans_le h1
  rcases le_total 0 F with hF | hF
  · calc t ^ (-F) ≤ r ^ (-F) := Real.rpow_le_rpow_of_nonpos hr h1 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (by norm_num) (abs_nonneg F))
  · calc t ^ (-F) ≤ (3 * r) ^ (-F) := Real.rpow_le_rpow ht.le h2 (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hr.le, abs_of_nonpos hF]

end BarrierAsm

open BarrierAsm

/-- **Proposition 8.1**, the lower bound for `c(ν)`. -/
theorem LowerBound.proof_of (hB : Barrier.Stmt) (hR : RingPositive.Stmt)
    (hL : BarrierResponse.Stmt) (hF : CoarseInvForm.Stmt) (hM : InverseMean.Stmt)
    (hMo : MeanInvMonotone.Stmt) : LowerBound.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  obtain ⟨V, q, hV, ⟨C, hC, hcost⟩, -⟩ := hB φ μ hφ hμ γ hγ α hα
  obtain ⟨p, hp, hring⟩ := hR φ μ hφ hμ γ hγ
  set F := excess γ α
  have hg := hγ.1
  -- small viscosities
  let c₁ : ℝ := p ^ 2 / (C * 3 ^ |F|)
  have hc₁ : 0 < c₁ := by positivity
  have small : EveryStream φ μ γ fun P ψ => ∀ ν : ℝ, 0 < ν → ν < (1 / 9 : ℝ) ^ γ →
      c₁ * ν ^ (-(F / γ)) ≤ meanInv P (fun ω => ψ ω) ν := by
    intro Ω _ P _ ψ hψ ν hν hν9
    let t : ℝ := ν ^ (1 / γ)
    have ht : 0 < t := by positivity
    have htν : t ^ γ = ν := by
      rw [← Real.rpow_mul hν.le, one_div_mul_cancel hg.ne', Real.rpow_one]
    have ht9 : t < 1 / 9 := (Real.rpow_lt_rpow_iff ht.le (by norm_num) hg).1 (by rwa [htν])
    obtain ⟨hr3, hr1, hr2⟩ := triadicFloor_spec ht
    set r := triadicFloor t
    have hr0 : 0 < r := by obtain ⟨n, hn⟩ := hr3; rw [hn]; positivity
    have hr27 : r ≤ 1 / 27 := by
      obtain ⟨n, hn⟩ := hr3
      have h1 : (3 : ℝ) ^ n < 3 ^ (-2 : ℤ) := by rw [← hn]; norm_num; linarith
      have h2 : n ≤ -3 := by have := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h1; omega
      rw [hn]
      calc (3 : ℝ) ^ n ≤ 3 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h2
        _ = _ := by norm_num
    have hband : ν ∈ band γ r := by
      rw [← htν]
      exact ⟨Real.rpow_le_rpow hr0.le hr1 hg.le, Real.rpow_lt_rpow ht.le hr2 hg⟩
    obtain ⟨G, hG, hG1, hG2⟩ := hcost Ω P ψ hψ r hr3 hr27 ν hband
    obtain ⟨hX, hXc⟩ := lintegral_response hF hM hφ hμ hγ hψ (EuclideanSpace.single 0 1) hν
    have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
    have hA : MeasurableSet {ω | ψ ω ∈ ringEvent} := hψm isClosed_ringEvent.measurableSet
    have key := measure_sq_le (κ := P.restrict {ω | ψ ω ∈ ringEvent}) hX.restrict
      (hG.comp hψm).aemeasurable ((ae_restrict_mem hA).mono fun ω hω =>
        (hL _ _ (hV r hr3 hr27 _ hω).1 (ψ ω) ν hν).trans (mul_le_mul_right (hG1 _ hω) _))
    rw [Measure.restrict_apply_univ] at key
    have key2 : ENNReal.ofReal (p ^ 2) ≤
        ENNReal.ofReal (meanInv P (fun ω => ψ ω) ν * (C * r ^ F)) := by
      have hm0 : 0 ≤ meanInv P (fun ω => ψ ω) ν := (hMo Ω P ψ hψm ν hν).1.le
      rw [ENNReal.ofReal_mul hm0, ENNReal.ofReal_pow hp.le, ← hXc]
      exact (pow_le_pow_left' (hring Ω P ψ hψ) 2).trans
        (key.trans (mul_le_mul' (setLIntegral_le_lintegral _ _) hG2))
    have hm := (hMo Ω P ψ hψm ν hν).1
    have key3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key2
    have e1 : ν ^ (-(F / γ)) = t ^ (-F) := by
      rw [← Real.rpow_mul hν.le]; congr 1; ring
    have e2 : r ^ F * r ^ (-F) = 1 := by rw [← Real.rpow_add hr0]; simp
    rw [e1]
    calc c₁ * t ^ (-F) ≤ c₁ * (3 ^ |F| * r ^ (-F)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le hr0 hr1 hr2.le) hc₁.le
      _ = p ^ 2 * (r ^ (-F) / C) := by simp only [c₁]; field_simp
      _ ≤ meanInv P (fun ω => ψ ω) ν * (C * r ^ F) * (r ^ (-F) / C) :=
          mul_le_mul_of_nonneg_right key3 (by positivity)
      _ = meanInv P (fun ω => ψ ω) ν * (r ^ F * r ^ (-F)) := by field_simp
      _ = _ := by rw [e2, mul_one]
  -- the other viscosities
  let ν₀ : ℝ := (1 / 9 : ℝ) ^ γ / 2
  have hν₀ : 0 < ν₀ := by positivity
  let a : ℝ := ν₀ ^ (-(F / γ))
  have ha : 0 < a := by positivity
  refine ⟨min c₁ (ν₀ * (c₁ * a) / (1 + a)), by positivity, fun Ω _ P _ ψ hψ ν hν => ?_⟩
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hνp : 0 < ν ^ (-(F / γ)) := Real.rpow_pos_of_pos hν.1 _
  rcases lt_or_ge ν ((1 / 9 : ℝ) ^ γ) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hνp.le).trans
      (small Ω P ψ hψ ν hν.1 h)
  have h0 : ν₀ ≤ ν := by simp only [ν₀]; linarith [show 0 < (1 / 9 : ℝ) ^ γ by positivity]
  have h1 := small Ω P ψ hψ ν₀ hν₀ (half_lt_self (by positivity))
  have h2 := ((hMo Ω P ψ hψm ν₀ hν₀).2.2 (ν / ν₀) ((one_le_div hν₀).2 h0)).2
  rw [div_mul_cancel₀ _ hν₀.ne'] at h2
  have h3 := (hMo Ω P ψ hψm ν hν.1).1
  have h4 : ν ^ (-(F / γ)) ≤ 1 + a := by
    rcases le_total 0 (-(F / γ)) with hs | hs
    · linarith [Real.rpow_le_one hν.1.le hν.2 hs]
    · linarith [Real.rpow_le_rpow_of_nonpos hν₀ h0 hs]
  calc _ ≤ ν₀ * (c₁ * a) / (1 + a) * (1 + a) :=
        mul_le_mul (min_le_right _ _) h4 hνp.le (by positivity)
    _ = ν₀ * (c₁ * a) := by field_simp
    _ ≤ ν₀ * meanInv P (fun ω => ψ ω) ν₀ := mul_le_mul_of_nonneg_left h1 hν₀.le
    _ ≤ ν * meanInv P (fun ω => ψ ω) ν := h2
    _ ≤ _ := mul_le_of_le_one_left h3.le hν.2

end PlanarASD
