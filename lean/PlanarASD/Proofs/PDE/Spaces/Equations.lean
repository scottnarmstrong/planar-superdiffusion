module

public import PlanarASD.Statements.Background.PDE.Equations
public import PlanarASD.Proofs.PDE.Spaces.Basic
public import PlanarASD.Proofs.PDE.Spaces.Rot
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Existence
import PlanarASD.Proofs.PDE.Spaces.PositivePart

/-! The background statements on the equation `-∇·((νI + ψJ)∇u) = f + ∇·g`:
the Dirichlet problem, the dependence on the stream and the weak maximum principle. Lax-Milgram is
in `Proofs/PDE/Resolvent/Existence.lean`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

variable {U : Set Plane} {ν : ℝ} {ψ : Plane → ℝ}

/-- The flux of an `L²` field is in `L²` if the stream is bounded. -/
theorem memLp_flux {κ : Measure Plane} {p : Plane → Plane} (hψ : MemLp ψ ∞ κ)
    (hp : MemLp p 2 κ) : MemLp (flux ν ψ p) 2 κ :=
  (hp.const_smul ν).add (hψ.smul (r := 2) (memLp_rot hp))

theorem flux_add (p q : Plane → Plane) (x : Plane) :
    flux ν ψ (p + q) x = flux ν ψ p x + flux ν ψ q x := by
  simp only [flux, Pi.add_apply, rot_add, smul_add]
  abel

theorem flux_sub (p q : Plane → Plane) (x : Plane) :
    flux ν ψ (p - q) x = flux ν ψ p x - flux ν ψ q x := by
  simp only [flux, Pi.sub_apply, rot_sub, smul_sub]
  abel

/-- `(νI + ψJ)ξ · ξ = ν|ξ|²`. -/
theorem inner_flux_self (p : Plane → Plane) (x : Plane) :
    ⟪flux ν ψ p x, p x⟫ = ν * ‖p x‖ ^ 2 := by
  rw [flux, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_rot_self,
    real_inner_self_eq_norm_sq, mul_zero, add_zero]

theorem integrable_inner {κ : Measure Plane} {f g : Plane → Plane} (hf : MemLp f 2 κ)
    (hg : MemLp g 2 κ) : Integrable (fun x => ⟪f x, g x⟫) κ := by
  refine (MemLp.integrable_mul (p := 2) (q := 2) hf.norm hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)

end Spaces

open Spaces

/-- The Dirichlet problem. -/
theorem DirichletProblem.proof : DirichletProblem.Stmt := by
  intro U hU hb ν hν ψ hψ V pV hV f g hf hg
  have hvol : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hFV : MemLp (flux ν ψ pV) 2 (volume.restrict U) := memLp_flux hψ hV.gradMemLp
  have hG : MemLp (fun x => g x + flux ν ψ pV x) 2 (volume.restrict U) := hg.add hFV
  obtain ⟨v, pv, hv, heq⟩ :=
    Resolvent.exists_solution_div (lam := 0) hvol hν le_rfl hψ hf hG
  have e1 : V + v - V = v := add_sub_cancel_left V v
  have e2 : pV + pv - pV = pv := add_sub_cancel_left pV pv
  have eqn : ∀ w r, IsH10 U w r →
      ∫ x in U, ⟪flux ν ψ (pV + pv) x, r x⟫ = ∫ x in U, (f x * w x - ⟪g x, r x⟫) := by
    intro w r hw
    have h := heq w r hw
    rw [zero_mul, zero_add] at h
    have a := integrable_inner hFV hw.gradMemLp
    have b := integrable_inner (memLp_flux (ν := ν) hψ hv.gradMemLp) hw.gradMemLp
    have c := integrable_inner hg hw.gradMemLp
    have d : Integrable (fun x => f x * w x) (volume.restrict U) := hf.integrable_mul hw.memLp
    have l : ∫ x in U, ⟪flux ν ψ (pV + pv) x, r x⟫ =
        (∫ x in U, ⟪flux ν ψ pV x, r x⟫) + ∫ x in U, ⟪flux ν ψ pv x, r x⟫ := by
      rw [← integral_add a b]
      simp only [flux_add, inner_add_left]
    have m : ∫ x in U, ⟪g x + flux ν ψ pV x, r x⟫ =
        (∫ x in U, ⟪g x, r x⟫) + ∫ x in U, ⟪flux ν ψ pV x, r x⟫ := by
      rw [← integral_add c a]
      simp only [inner_add_left]
    rw [l, h, m, integral_sub d c]
    ring
  refine ⟨V + v, pV + pv, by rwa [e1, e2], hV.add hv.toIsH1, eqn, fun u' p' hd' heq' => ?_⟩
  have hd : IsH10 U (u' - (V + v)) (p' - (pV + pv)) := by
    have h := hd'.sub hv
    rwa [sub_sub, sub_sub] at h
  have hp' : MemLp p' 2 (volume.restrict U) := by
    have h := hd'.gradMemLp.add hV.gradMemLp
    rwa [sub_add_cancel] at h
  have h0 : ∫ x in U, ⟪flux ν ψ (p' - (pV + pv)) x, (p' - (pV + pv)) x⟫ = 0 := by
    have a := integrable_inner (memLp_flux (ν := ν) hψ hp') hd.gradMemLp
    have b := integrable_inner (memLp_flux (ν := ν) hψ (hV.add hv.toIsH1).gradMemLp) hd.gradMemLp
    have h := (heq' _ _ hd).trans (eqn _ _ hd).symm
    simp only [flux_sub, inner_sub_left]
    rw [integral_sub a b, h, sub_self]
  simp only [inner_flux_self] at h0
  rw [integral_const_mul] at h0
  have h1 : ∫ x in U, ‖(p' - (pV + pv)) x‖ ^ 2 = 0 :=
    (mul_eq_zero.1 h0).resolve_left hν.ne'
  have hu := Resolvent.eq_zero_of_energy (lam := 0) hvol hν le_rfl hd (by
    rw [h1, zero_mul, mul_zero, add_zero])
  have hp := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (hd.gradMemLp.integrable_norm_pow two_ne_zero)).1 h1
  constructor
  · filter_upwards [hu] with x hx
    exact sub_eq_zero.1 hx
  · filter_upwards [hp] with x hx
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))

/-- The dependence on the stream: two streams, the same boundary values. -/
theorem SolutionStability.proof : SolutionStability.Stmt := by
  intro U _ _ ν ε hν ψ ψ' hψ hψ' hε u u' p p' hu hu' hd
  set d : Plane → Plane := p' - p with hddef
  have hdm : MemLp d 2 (volume.restrict U) := hd.gradMemLp
  have a := integrable_inner (memLp_flux (ν := ν) hψ' hu'.gradMemLp) hdm
  have b := integrable_inner (memLp_flux (ν := ν) hψ hu.gradMemLp) hdm
  have e1 : ∫ x in U, ⟪flux ν ψ p x, d x⟫ = 0 := by
    simpa using hu.eqn _ _ hd
  have e2 : ∫ x in U, ⟪flux ν ψ' p' x, d x⟫ = 0 := by
    simpa using hu'.eqn _ _ hd
  have id : Integrable (fun x => ‖d x‖ ^ 2) (volume.restrict U) :=
    hdm.integrable_norm_pow two_ne_zero
  have ip : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict U) :=
    hu.gradMemLp.integrable_norm_pow two_ne_zero
  have key : ∫ x in U, ν * ‖d x‖ ^ 2 ≤
      ∫ x in U, ((⟪flux ν ψ' p' x, d x⟫ - ⟪flux ν ψ p x, d x⟫) +
        (ν / 2 * ‖d x‖ ^ 2 + ε ^ 2 / (2 * ν) * ‖p x‖ ^ 2)) := by
    refine integral_mono_ae (id.const_mul ν)
      ((a.sub b).add ((id.const_mul _).add (ip.const_mul _))) ?_
    filter_upwards [hε] with x hx
    have hp' : p' x = p x + d x := by simp [hddef]
    have h1 : ⟪flux ν ψ' p' x, d x⟫ - ⟪flux ν ψ p x, d x⟫ =
        ν * ‖d x‖ ^ 2 + (ψ' x - ψ x) * ⟪rot (p x), d x⟫ := by
      simp only [flux, hp', rot_add, inner_add_left, real_inner_smul_left, inner_rot_self,
        real_inner_self_eq_norm_sq]
      ring
    have h2 : |(ψ' x - ψ x) * ⟪rot (p x), d x⟫| ≤ |ε| * (‖p x‖ * ‖d x‖) := by
      rw [abs_mul]
      refine mul_le_mul (hx.trans (le_abs_self ε)) ?_ (abs_nonneg _) (abs_nonneg _)
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_rot])
    have h3 : |ε| * (‖p x‖ * ‖d x‖) ≤ ν / 2 * ‖d x‖ ^ 2 + ε ^ 2 / (2 * ν) * ‖p x‖ ^ 2 := by
      have h4 : 0 ≤ (ν * ‖d x‖ - |ε| * ‖p x‖) ^ 2 / (2 * ν) := by positivity
      have h5 : (ν * ‖d x‖ - |ε| * ‖p x‖) ^ 2 / (2 * ν) =
          ν / 2 * ‖d x‖ ^ 2 + ε ^ 2 / (2 * ν) * ‖p x‖ ^ 2 - |ε| * (‖p x‖ * ‖d x‖) := by
        rw [← sq_abs ε]
        field_simp
        ring
      linarith
    change ν * ‖d x‖ ^ 2 ≤ (⟪flux ν ψ' p' x, d x⟫ - ⟪flux ν ψ p x, d x⟫) +
      (ν / 2 * ‖d x‖ ^ 2 + ε ^ 2 / (2 * ν) * ‖p x‖ ^ 2)
    rw [h1]
    linarith [(abs_le.1 (h2.trans h3)).1]
  have i1 : Integrable (fun x => ⟪flux ν ψ' p' x, d x⟫ - ⟪flux ν ψ p x, d x⟫)
      (volume.restrict U) := a.sub b
  have i2 : Integrable (fun x => ν / 2 * ‖d x‖ ^ 2 + ε ^ 2 / (2 * ν) * ‖p x‖ ^ 2)
      (volume.restrict U) := (id.const_mul _).add (ip.const_mul _)
  rw [integral_add i1 i2, integral_sub a b, e1, e2,
    integral_add (id.const_mul _) (ip.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, sub_zero, zero_add] at key
  change ν ^ 2 * ∫ x in U, ‖d x‖ ^ 2 ≤ ε ^ 2 * ∫ x in U, ‖p x‖ ^ 2
  have h := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 2 * ν by positivity)
  have e : 2 * ν * (ν / 2 * (∫ x in U, ‖d x‖ ^ 2) +
      ε ^ 2 / (2 * ν) * ∫ x in U, ‖p x‖ ^ 2) =
      ν ^ 2 * (∫ x in U, ‖d x‖ ^ 2) + ε ^ 2 * ∫ x in U, ‖p x‖ ^ 2 := by
    field_simp
  rw [e] at h
  linarith

/-- The weak maximum principle. -/
theorem WeakMaximum.proof : WeakMaximum.Stmt := by
  intro U hU hb ν hν ψ _ u p hu hsub M hM
  have hvol : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨r, hr⟩ := hM
  have hsubM : IsH1 U (fun x => u x - M) p := by
    have h := hu.sub (IsH1.const M)
    rwa [sub_zero] at h
  have hpos := hsubM.posPart hU
  have e : r =ᵐ[volume.restrict U] {x | 0 < u x - M}.indicator p :=
    hr.toIsH1.grad_unique hU hpos
  have h0 := hsub _ _ hr (Eventually.of_forall fun x => le_max_right _ _)
  have h1 : ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ν * ∫ x in U, ‖r x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [e] with x hx
    by_cases h : x ∈ {x | 0 < u x - M}
    · rw [indicator_of_mem h] at hx
      rw [hx, inner_flux_self]
    · rw [indicator_of_notMem h] at hx
      simp [hx]
  have h2 := Resolvent.eq_zero_of_energy (lam := 0) hvol hν le_rfl hr (by
    rw [zero_mul, zero_add, ← h1]
    exact h0)
  filter_upwards [h2] with x hx
  have : u x - M ≤ 0 := by
    have h3 := le_max_left (u x - M) 0
    rw [show max (u x - M) 0 = 0 from hx] at h3
    exact h3
  linarith

end PlanarASD
