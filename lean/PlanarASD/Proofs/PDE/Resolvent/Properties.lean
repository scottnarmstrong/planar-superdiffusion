module

public import PlanarASD.Proofs.PDE.Resolvent.Equation
public import PlanarASD.Statements.Background.Process.Resolvent
import PlanarASD.Proofs.PDE.Resolvent.Truncation
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness, order, duality and stability for the Dirichlet problem

Proofs of `ResolventUnique.Stmt`, `ResolventMaximum.Stmt`, `ResolventComparison.Stmt`,
`ResolventDuality.Stmt`, `ResolventStability.Stmt` (§12.1). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

namespace Resolvent

variable {U : Set Plane} {ν lam : ℝ} {ψ : Plane → ℝ}

/-- The equation of a solution, tested with `H¹₀`. -/
theorem solution_eqn {z : Plane} {l : ℝ} (hψ : Continuous ψ) {f u : Plane → ℝ}
    {p : Plane → Plane} (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hu : IsH10 (openSquare z l) u p) (h : ∀ φ, IsTest (openSquare z l) φ →
      lam * (∫ x in openSquare z l, u x * φ x) + ∫ x in openSquare z l, ⟪flux ν ψ p x, ∇ φ x⟫ =
        ∫ x in openSquare z l, f x * φ x) {w : Plane → ℝ} {r : Plane → Plane}
    (hw : IsH10 (openSquare z l) w r) :
    lam * (∫ x in openSquare z l, u x * w x) + ∫ x in openSquare z l, ⟪flux ν ψ p x, r x⟫ =
      ∫ x in openSquare z l, f x * w x :=
  eq_of_isTest hu.memLp (memLp_flux (memLp_top_of_continuous hψ z l) hu.gradMemLp) hf h hw

/-- The difference of two solutions tested with `H¹₀`. Nothing is assumed about `f`. -/
theorem sub_eqn {f u v : Plane → ℝ} {p q : Plane → Plane} (hψ : MemLp ψ ∞ (volume.restrict U))
    (hu : MemLp u 2 (volume.restrict U)) (hp : MemLp p 2 (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (h1 : ∀ φ, IsTest U φ →
      lam * (∫ x in U, u x * φ x) + ∫ x in U, ⟪flux ν ψ p x, ∇ φ x⟫ = ∫ x in U, f x * φ x)
    (h2 : ∀ φ, IsTest U φ →
      lam * (∫ x in U, v x * φ x) + ∫ x in U, ⟪flux ν ψ q x, ∇ φ x⟫ = ∫ x in U, f x * φ x)
    {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r) :
    lam * (∫ x in U, (u x - v x) * w x) +
      ∫ x in U, ⟪flux ν ψ (fun y => p y - q y) x, r x⟫ = 0 := by
  have h := eq_of_isTest (lam := lam) (f := fun _ => 0) (hu.sub hv)
    (memLp_flux (ν := ν) hψ (hp.sub hq)) (by simp) (fun φ hφ => ?_) hw
  · simp only [zero_mul, integral_zero] at h
    exact h
  have m1 := memLp_of_isTest hφ 2 (volume.restrict U)
  have m2 := memLp_gradient_of_isTest hφ 2 (volume.restrict U)
  have e1 : ∫ x in U, (u - v) x * φ x = (∫ x in U, u x * φ x) - ∫ x in U, v x * φ x := by
    rw [← integral_sub (integrable_mul_of_memLp hu m1) (integrable_mul_of_memLp hv m1)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [sub_mul])
  have e2 : ∫ x in U, ⟪flux ν ψ (p - q) x, ∇ φ x⟫ =
      (∫ x in U, ⟪flux ν ψ p x, ∇ φ x⟫) - ∫ x in U, ⟪flux ν ψ q x, ∇ φ x⟫ := by
    rw [← integral_sub (integrable_inner_of_memLp (memLp_flux hψ hp) m2)
      (integrable_inner_of_memLp (memLp_flux hψ hq) m2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪flux ν ψ (fun y => p y - q y) x, ∇ φ x⟫ = _
    rw [flux_sub, inner_sub_left]
  rw [e1, e2]
  have := h1 φ hφ
  have := h2 φ hφ
  simp only [zero_mul, integral_zero]
  linarith

/-- The solution is nonnegative if the right side is. -/
theorem nonneg_of_eqn (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam) {f u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH10 U u p) (hf0 : 0 ≤ᵐ[volume.restrict U] f)
    (h : ∀ w r, IsH10 U w r →
      lam * (∫ x in U, u x * w x) + ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, f x * w x) :
    0 ≤ᵐ[volume.restrict U] u := by
  have hw := isH10_negPart hu
  have e := h _ _ hw
  have e1 : ∫ x in U, u x * max (-u x) 0 = -∫ x in U, max (-u x) 0 ^ 2 := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rcases le_total (u x) 0 with hx | hx
    · simp only [max_eq_left (neg_nonneg.2 hx)]; ring
    · simp [max_eq_right (neg_nonpos.2 hx)]
  have e2 : ∫ x in U, ⟪flux ν ψ p x, (if u x < 0 then (1 : ℝ) else 0) • -p x⟫ =
      -(ν * ∫ x in U, ‖(if u x < 0 then (1 : ℝ) else 0) • -p x‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    split_ifs
    · rw [one_smul, inner_neg_right, inner_flux_self, norm_neg]
    · simp
  have e3 : 0 ≤ ∫ x in U, f x * max (-u x) 0 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf0] with x hx
    exact mul_nonneg hx (le_max_right _ _)
  rw [e1, e2] at e
  filter_upwards [eq_zero_of_energy hU hν hlam hw (by linarith)] with x hx
  have h1 := le_max_left (-u x) 0
  rw [hx] at h1
  simpa using h1

/-- The weak gradient is unique. -/
theorem grad_unique (hU : IsOpen U) {u : Plane → ℝ} {p q : Plane → Plane} (hp : IsH1 U u p)
    (hq : IsH1 U u q) : p =ᵐ[volume.restrict U] q := by
  have key (i : Fin 2) : ∀ᵐ x ∂volume.restrict U, p x i - q x i = 0 := by
    have m : MemLp (fun x => p x i - q x i) 2 (volume.restrict U) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hp.gradMemLp).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hq.gradMemLp)
    rw [ae_restrict_iff' hU.measurableSet]
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc hgs => ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict (m.locallyIntegrable (by simp))
    have ht : IsTest U g := ⟨hg, hgc, hgs⟩
    have mg := memLp_of_isTest ht 2 (volume.restrict U)
    have e1 := hp.weakGrad g ht i
    have e2 := hq.weakGrad g ht i
    have e3 : ∫ x, g x • (p x i - q x i) = ∫ x in U, (p x i - q x i) * g x := by
      rw [setIntegral_isTest ht]
      simp only [smul_eq_mul, mul_comm]
    rw [e3]
    simp only [sub_mul]
    have i1 : Integrable (fun x => p x i * g x) (volume.restrict U) := integrable_mul_of_memLp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hp.gradMemLp) mg
    have i2 : Integrable (fun x => q x i * g x) (volume.restrict U) := integrable_mul_of_memLp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hq.gradMemLp) mg
    rw [integral_sub i1 i2]
    linarith
  filter_upwards [key 0, key 1] with x h0 h1
  ext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

end Resolvent

open Resolvent

/-- Uniqueness for the Dirichlet problem. -/
theorem ResolventUnique.proof : ResolventUnique.Stmt := by
  rintro ν lam l ψ f u v z hν hψ hlam ⟨p, hu, h1⟩ ⟨q, hv, h2⟩
  have hw := isH10_sub hu hv
  have e := sub_eqn (memLp_top_of_continuous hψ z l) hu.memLp hu.gradMemLp hv.memLp hv.gradMemLp
    h1 h2 hw
  have h0 := eq_zero_of_energy (volume_openSquare_ne_top z l) hν hlam hw (by
    rw [← integral_const_mul ν]
    simp only [inner_flux_self] at e
    simpa only [sq] using e.le)
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-- The maximum principle for the resolvent. -/
theorem ResolventMaximum.proof : ResolventMaximum.Stmt := by
  rintro ν lam l ψ f u z hν hψ hlam hfm hf0 hf1 ⟨p, hu, h⟩
  have hU := volume_openSquare_ne_top z l
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.lt_top⟩
  have hf : MemLp f 2 (volume.restrict (openSquare z l)) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have H w r (hw : IsH10 (openSquare z l) w r) := solution_eqn hψ hf hu h hw
  have hw := isH10_sub_posPart hu (inv_nonneg.2 hlam.le)
  have e := H _ _ hw
  have e2 : ∫ x in openSquare z l, ⟪flux ν ψ p x, (if lam⁻¹ < u x then (1 : ℝ) else 0) • p x⟫ =
      ν * ∫ x in openSquare z l, ‖(if lam⁻¹ < u x then (1 : ℝ) else 0) • p x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    split_ifs
    · rw [one_smul, inner_flux_self]
    · simp
  have i1 := (integrable_mul_of_memLp hu.memLp hw.memLp).const_mul lam
  have i2 := integrable_mul_of_memLp hf hw.memLp
  have e3 : lam * ∫ x in openSquare z l, max (u x - lam⁻¹) 0 ^ 2 ≤
      lam * (∫ x in openSquare z l, u x * max (u x - lam⁻¹) 0) -
        ∫ x in openSquare z l, f x * max (u x - lam⁻¹) 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_mono (hw.memLp.integrable_sq.const_mul lam) (i1.sub i2) fun x => ?_
    dsimp only
    rcases le_total (u x) lam⁻¹ with hx | hx
    · simp [max_eq_right (sub_nonpos.2 hx)]
    · rw [max_eq_left (sub_nonneg.2 hx)]
      have h1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
      nlinarith [mul_nonneg (sub_nonneg.2 (hf1 x)) (sub_nonneg.2 hx)]
  have h0 := eq_zero_of_energy hU hν hlam.le hw (by linarith)
  filter_upwards [h0, nonneg_of_eqn hU hν hlam.le hu (ae_of_all _ hf0) H] with x hx hx0
  refine ⟨hx0, ?_⟩
  have h1 := le_max_left (u x - lam⁻¹) 0
  rw [hx] at h1
  have h2 : u x ≤ lam⁻¹ := by simpa using h1
  calc lam * u x ≤ lam * lam⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hlam.ne'

/-- For `f ≥ 0` the solution increases with the square. -/
theorem ResolventComparison.proof : ResolventComparison.Stmt := by
  rintro ν lam l l' ψ f u v z z' hν hψ hlam hUV hf hf0 ⟨p, hu, h1⟩ ⟨q, hv, h2⟩
  have hv0 := nonneg_of_eqn (volume_openSquare_ne_top z' l') hν hlam hv (ae_of_all _ hf0)
    fun w r hw => solution_eqn hψ hf hv h2 hw
  have hle := Measure.restrict_mono_set (volume : Measure Plane) hUV
  -- the gradient of `v` vanishes where `v = 0`
  have hq : ∀ᵐ x ∂volume.restrict (openSquare z' l'), (if 0 < v x then (1 : ℝ) else 0) • q x =
      q x := by
    refine grad_unique (isOpen_openSquare z' l') (isH10_congr (isH10_posPart hv) ?_
      (EventuallyEq.refl _ _)).toIsH1 hv.toIsH1
    filter_upwards [hv0] with x hx
    exact max_eq_left hx
  have hw := isH10_sub_posPart_of_subset hUV hu hv hv0
  have h2' : ∀ φ, IsTest (openSquare z l) φ →
      lam * (∫ x in openSquare z l, v x * φ x) + ∫ x in openSquare z l, ⟪flux ν ψ q x, ∇ φ x⟫ =
        ∫ x in openSquare z l, f x * φ x := by
    intro φ hφ
    have hφ' := isTest_mono hUV hφ
    have h := h2 φ hφ'
    rw [setIntegral_isTest hφ', setIntegral_isTest hφ'] at h
    rw [setIntegral_isTest hφ, setIntegral_isTest hφ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [gradient_eq_zero hφ' hx, inner_zero_right])] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [gradient_eq_zero hφ hx, inner_zero_right])]
    exact h
  have e := sub_eqn (memLp_top_of_continuous hψ z l) hu.memLp hu.gradMemLp
    (hv.memLp.mono_measure hle) (hv.gradMemLp.mono_measure hle) h1 h2' hw
  have e1 : ∫ x in openSquare z l, (u x - v x) * max (u x - v x) 0 =
      ∫ x in openSquare z l, max (u x - v x) 0 ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rcases le_total (u x - v x) 0 with hx | hx
    · simp [max_eq_right hx]
    · simp only [max_eq_left hx]; ring
  have e2 : ∫ x in openSquare z l, ⟪flux ν ψ (fun y => p y - q y) x,
        (if 0 < u x - v x then (1 : ℝ) else 0) • (p x - (if 0 < v x then (1 : ℝ) else 0) • q x)⟫ =
      ν * ∫ x in openSquare z l, ‖(if 0 < u x - v x then (1 : ℝ) else 0) •
        (p x - (if 0 < v x then (1 : ℝ) else 0) • q x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hle hq] with x hx
    rw [hx]
    split_ifs
    · rw [one_smul]
      exact inner_flux_self (fun y => p y - q y) x
    · simp
  rw [e1, e2] at e
  filter_upwards [eq_zero_of_energy (volume_openSquare_ne_top z l) hν hlam hw e.le] with x hx
  have h1 := le_max_left (u x - v x) 0
  rw [hx] at h1
  simpa using h1

/-- Duality: the adjoint belongs to the stream `-ψ`. -/
theorem ResolventDuality.proof : ResolventDuality.Stmt := by
  rintro ν lam l ψ f g u v z _ hψ hf hg ⟨p, hu, h1⟩ ⟨q, hv, h2⟩
  have e1 := solution_eqn hψ hf hu h1 hv
  have e2 := solution_eqn hψ.neg hg hv h2 hu
  rw [← e1, ← e2]
  congr 1
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [inner_flux, inner_flux, inner_rot_left (q x), real_inner_comm (p x), Pi.neg_apply]
    ring

/-- Stability of the resolvent in the stream. -/
theorem ResolventStability.proof : ResolventStability.Stmt := by
  rintro ν lam l δ ψ ψ' f u u' z hν hψ hψ' hlam hδ hf ⟨p, hu, h1⟩ ⟨p', hu', h2⟩
  have hU := isOpen_openSquare z l
  rcases (openSquare z l).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · simp [h0]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀ hx₀)
  have hv := isH10_sub hu' hu
  have m := memLp_flux (ν := ν) (memLp_top_of_continuous hψ z l) hu.gradMemLp
  have m' := memLp_flux (ν := ν) (memLp_top_of_continuous hψ' z l) hu'.gradMemLp
  have e1 := solution_eqn hψ hf hu h1 hv
  have e2 := solution_eqn hψ' hf hu' h2 hv
  have e3 := solution_eqn hψ hf hu h1 hu
  -- the energy of `u`
  have k1 : ν * ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤
      (4 * lam)⁻¹ * ∫ x in openSquare z l, f x ^ 2 := by
    simp only [inner_flux_self, integral_const_mul] at e3
    have : ∫ x in openSquare z l, f x * u x ≤ ∫ x in openSquare z l,
        ((4 * lam)⁻¹ * f x ^ 2 + lam * (u x * u x)) := by
      refine integral_mono (integrable_mul_of_memLp hf hu.memLp)
        ((hf.integrable_sq.const_mul _).add
          ((integrable_mul_of_memLp hu.memLp hu.memLp).const_mul _)) fun x => ?_
      have : (4 * lam)⁻¹ * f x ^ 2 + lam * (u x * u x) - f x * u x =
          (4 * lam)⁻¹ * (f x - 2 * lam * u x) ^ 2 := by field_simp; ring
      have h' : 0 ≤ (4 * lam)⁻¹ * (f x - 2 * lam * u x) ^ 2 := by positivity
      dsimp only
      linarith
    rw [integral_add (hf.integrable_sq.const_mul _)
      ((integrable_mul_of_memLp hu.memLp hu.memLp).const_mul _), integral_const_mul,
      integral_const_mul] at this
    linarith
  -- the energy of the difference
  have k2 : lam * ∫ x in openSquare z l, (u' x - u x) ^ 2 ≤
      δ ^ 2 / (4 * ν) * ∫ x in openSquare z l, ‖p x‖ ^ 2 := by
    have a1 : ∫ x in openSquare z l, (u' x - u x) ^ 2 =
        (∫ x in openSquare z l, u' x * (u' x - u x)) -
          ∫ x in openSquare z l, u x * (u' x - u x) := by
      rw [← integral_sub (integrable_mul_of_memLp hu'.memLp hv.memLp)
        (integrable_mul_of_memLp hu.memLp hv.memLp)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have i1 := integrable_inner_of_memLp m hv.gradMemLp
    have i2 := integrable_inner_of_memLp m' hv.gradMemLp
    have a2 : (∫ x in openSquare z l, ⟪flux ν ψ p x, p' x - p x⟫) -
        (∫ x in openSquare z l, ⟪flux ν ψ' p' x, p' x - p x⟫) ≤
          δ ^ 2 / (4 * ν) * ∫ x in openSquare z l, ‖p x‖ ^ 2 := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      refine integral_mono_ae (i1.sub i2) (hu.gradMemLp.norm.integrable_sq.const_mul _) ?_
      refine ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_
      dsimp only
      have b1 : ⟪flux ν ψ p x, p' x - p x⟫ - ⟪flux ν ψ' p' x, p' x - p x⟫ =
          -(ν * ‖p' x - p x‖ ^ 2) - (ψ' x - ψ x) * ⟪rot (p x), p' x - p x⟫ := by
        have c1 : ⟪rot (p' x), p' x - p x⟫ = ⟪rot (p x), p' x - p x⟫ := by
          have := inner_rot_self (p' x - p x)
          rw [rot_sub, inner_sub_left] at this
          linarith
        rw [inner_flux, inner_flux, c1, ← real_inner_self_eq_norm_sq, inner_sub_left]
        ring
      have b2 : -((ψ' x - ψ x) * ⟪rot (p x), p' x - p x⟫) ≤ δ * (‖p x‖ * ‖p' x - p x‖) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        refine mul_le_mul (hδ x hx) ?_ (abs_nonneg _) hδ0
        simpa only [norm_rot] using abs_real_inner_le_norm (rot (p x)) (p' x - p x)
      have b3 : δ ^ 2 / (4 * ν) * ‖p x‖ ^ 2 + ν * ‖p' x - p x‖ ^ 2 -
          δ * (‖p x‖ * ‖p' x - p x‖) =
          (4 * ν)⁻¹ * (δ * ‖p x‖ - 2 * ν * ‖p' x - p x‖) ^ 2 := by field_simp; ring
      have b4 : 0 ≤ (4 * ν)⁻¹ * (δ * ‖p x‖ - 2 * ν * ‖p' x - p x‖) ^ 2 := by positivity
      rw [b1]
      linarith
    rw [a1]
    linarith
  set c := δ / (4 * ν * lam) with hc
  have hc0 : 0 ≤ c := by positivity
  have k3 : ∫ x in openSquare z l, (u' x - u x) ^ 2 ≤ c ^ 2 * ∫ x in openSquare z l, f x ^ 2 := by
    have d1 : ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤
        ν⁻¹ * ((4 * lam)⁻¹ * ∫ x in openSquare z l, f x ^ 2) := by
      rwa [← div_eq_inv_mul, le_div_iff₀' hν]
    have d2 := k2.trans (mul_le_mul_of_nonneg_left d1 (by positivity))
    rw [← le_div_iff₀' hlam] at d2
    refine d2.trans (le_of_eq ?_)
    rw [hc]; field_simp
  have r1 := toReal_eLpNorm_sq hv.memLp
  have r2 := toReal_eLpNorm_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at r1 r2
  rw [← r1, ← r2, ← mul_pow] at k3
  have k4 := le_of_sq_le_sq k3 (by positivity)
  rw [← ENNReal.ofReal_toReal hv.memLp.ne, ← ENNReal.ofReal_toReal hf.ne,
    ← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal k4

end PlanarASD
