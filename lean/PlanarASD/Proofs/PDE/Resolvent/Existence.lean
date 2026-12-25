module

public import PlanarASD.Proofs.PDE.Resolvent.Equation
public import PlanarASD.Statements.Background.Process.Resolvent
import PlanarASD.Proofs.PDE.Resolvent.Space
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Existence for the Dirichlet problem

Proof of `ResolventExists.Stmt` (§12.1). The form
`a(u, v) + λ (u, v)` is bounded and coercive on `H10Space U`, by Poincaré's inequality and because
`Jξ · ξ = 0`; then Lax-Milgram. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

namespace Resolvent

/-- Lax-Milgram for a form `λ (P₁ x, P₁ y) + (A P₂ x, P₂ y)`. -/
private theorem exists_of_coercive {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (P₁ : V →L[ℝ] E) (P₂ : V →L[ℝ] F) (A : F →L[ℝ] F) (lam : ℝ) {c : ℝ}
    (hc : 0 < c) (h : ∀ x, c * ‖x‖ ^ 2 ≤ lam * ‖P₁ x‖ ^ 2 + ⟪A (P₂ x), P₂ x⟫) (t : E) (s : F) :
    ∃ v, ∀ y, lam * ⟪P₁ v, P₁ y⟫ + ⟪A (P₂ v), P₂ y⟫ = ⟪t, P₁ y⟫ - ⟪s, P₂ y⟫ := by
  let T : V →L[ℝ] ℝ := (innerSL ℝ t).comp P₁ - (innerSL ℝ s).comp P₂
  have hT (y : V) : T y = ⟪t, P₁ y⟫ - ⟪s, P₂ y⟫ := rfl
  let B : V →L[ℝ] V →L[ℝ] ℝ := lam • (innerSL ℝ).bilinearComp P₁ P₁ +
    (innerSL ℝ).bilinearComp (A.comp P₂) P₂
  have hB (x y : V) : B x y = lam * ⟪P₁ x, P₁ y⟫ + ⟪A (P₂ x), P₂ y⟫ := rfl
  have co : IsCoercive B := ⟨c, hc, fun x => by
    rw [hB, mul_assoc, ← sq, real_inner_self_eq_norm_sq]; exact h x⟩
  refine ⟨co.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm T),
    fun y => ?_⟩
  rw [← hB, ← hT, ← co.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    InnerProductSpace.toDual_symm_apply]

variable {U : Set Plane} {ν lam : ℝ} {ψ : Plane → ℝ}

/-- Multiplication of a field in `L²` by the matrix `νI + ψJ`. -/
private noncomputable def fluxL (ν : ℝ) {μ : Measure Plane} (hψ : MemLp ψ ∞ μ) :
    Lp Plane 2 μ →L[ℝ] Lp Plane 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun p => (memLp_flux (ν := ν) hψ (Lp.memLp p)).toLp _
      map_add' := fun p q => by
        refine Lp.ext ?_
        filter_upwards [(memLp_flux (ν := ν) hψ (Lp.memLp (p + q))).coeFn_toLp,
          (memLp_flux (ν := ν) hψ (Lp.memLp p)).coeFn_toLp,
          (memLp_flux (ν := ν) hψ (Lp.memLp q)).coeFn_toLp, Lp.coeFn_add p q,
          Lp.coeFn_add ((memLp_flux (ν := ν) hψ (Lp.memLp p)).toLp _)
            ((memLp_flux (ν := ν) hψ (Lp.memLp q)).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        simp only [flux, h4, Pi.add_apply]
        have : rot (p x + q x) = rot (p x) + rot (q x) := by
          have := rot_sub (p x + q x) (q x)
          rw [add_sub_cancel_right] at this
          rw [this, sub_add_cancel]
        rw [this, smul_add, smul_add]; abel
      map_smul' := fun c p => by
        refine Lp.ext ?_
        filter_upwards [(memLp_flux (ν := ν) hψ (Lp.memLp (c • p))).coeFn_toLp,
          (memLp_flux (ν := ν) hψ (Lp.memLp p)).coeFn_toLp, Lp.coeFn_smul c p,
          Lp.coeFn_smul c ((memLp_flux (ν := ν) hψ (Lp.memLp p)).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]
        simp only [flux, h3, Pi.smul_apply, rot_smul, smul_add]
        rw [smul_comm ν c, smul_comm (ψ x) c] }
    (|ν| + (eLpNorm ψ ∞ μ).toReal) fun p => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_flux (ν := ν) hψ (Lp.memLp p)).coeFn_toLp,
        ae_le_eLpNormEssSup (f := ψ) (μ := μ)] with x h1 h2
      have h3 : ‖ψ x‖ ≤ (eLpNorm ψ ∞ μ).toReal := by
        rw [← toReal_enorm]
        refine ENNReal.toReal_mono hψ.ne ?_
        rwa [eLpNorm_exponent_top hψ.aestronglyMeasurable]
      change ‖(memLp_flux (ν := ν) hψ (Lp.memLp p)).toLp _ x‖ ≤ _
      rw [h1, flux]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_rot, add_mul, Real.norm_eq_abs]
      gcongr

private theorem coeFn_fluxL {μ : Measure Plane} (hψ : MemLp ψ ∞ μ) (p : Lp Plane 2 μ) :
    fluxL ν hψ p =ᵐ[μ] flux ν ψ p :=
  (memLp_flux (ν := ν) hψ (Lp.memLp p)).coeFn_toLp

private theorem inner_fluxL {μ : Measure Plane} (hψ : MemLp ψ ∞ μ) (p : Lp Plane 2 μ)
    {r : Plane → Plane} (hr : MemLp r 2 μ) :
    ⟪fluxL ν hψ p, hr.toLp r⟫ = ∫ x, ⟪flux ν ψ p x, r x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hr.coeFn_toLp, coeFn_fluxL (ν := ν) hψ p] with a ha hb
  rw [ha, hb]

private theorem inner_fluxL_self {μ : Measure Plane} (hψ : MemLp ψ ∞ μ) (p : Lp Plane 2 μ) :
    ⟪fluxL ν hψ p, p⟫ = ν * ‖p‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp _), ← integral_const_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fluxL (ν := ν) hψ p] with a ha
  rw [ha, inner_flux_self]

private theorem inner_real_toLp {μ : Measure Plane} (g : Lp ℝ 2 μ) {w : Plane → ℝ}
    (hw : MemLp w 2 μ) : ⟪g, hw.toLp w⟫ = ∫ x, g x * w x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with a ha
  simp [ha, mul_comm]

private theorem norm_sq_real {μ : Measure Plane} (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp _)]; simp

private theorem norm_sq_field {μ : Measure Plane} (g : Lp Plane 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp _)]

private theorem coercive_aux {n a b s K : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hn : n = a + b) (h : a ≤ K * b) (hs : s = ν * b) :
    ν / (K + 1) * n ≤ lam * a + s := by
  have h1 : n / (K + 1) ≤ b := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : ν / (K + 1) * n = ν * (n / (K + 1)) := by ring
  rw [h2, hs]
  linarith [mul_le_mul_of_nonneg_left h1 hν.le, mul_nonneg hlam ha]

private theorem form_coercive (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (hψ : MemLp ψ ∞ (volume.restrict U)) (x : H10Space U) :
    ν / (sobolevConst ^ 2 * (volume U).toReal + 1) * ‖x‖ ^ 2 ≤
      lam * ‖H10Space.fst U x‖ ^ 2 + ⟪fluxL ν hψ (H10Space.snd U x), H10Space.snd U x⟫ := by
  have h1 := poincare_integral (H10Space.isH10 x) hU
  rw [← norm_sq_real (H10Space.fst U x), ← norm_sq_field (H10Space.snd U x)] at h1
  exact coercive_aux hν hlam (by positivity) (sq_nonneg _) (H10Space.norm_sq x) h1
    (inner_fluxL_self (ν := ν) hψ (H10Space.snd U x))

private theorem exists_weak (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (hψ : MemLp ψ ∞ (volume.restrict U)) (t : Lp ℝ 2 (volume.restrict U))
    (s : Lp Plane 2 (volume.restrict U)) :
    ∃ v : H10Space U, ∀ y, lam * ⟪H10Space.fst U v, H10Space.fst U y⟫ +
      ⟪fluxL ν hψ (H10Space.snd U v), H10Space.snd U y⟫ =
        ⟪t, H10Space.fst U y⟫ - ⟪s, H10Space.snd U y⟫ :=
  exists_of_coercive (H10Space.fst U) (H10Space.snd U) (fluxL ν hψ) lam
    (div_pos hν (by positivity)) (form_coercive hU hν hlam hψ) t s

/-- The Dirichlet problem `λ u - ∇·((νI + ψJ)∇u) = f + ∇·g`, `u ∈ H¹₀(U)`, in a set of finite
measure, with a bounded stream and `λ ≥ 0`. -/
theorem exists_solution_div (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (hψ : MemLp ψ ∞ (volume.restrict U)) {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {g : Plane → Plane} (hg : MemLp g 2 (volume.restrict U)) :
    ∃ u p, IsH10 U u p ∧ ∀ w r, IsH10 U w r →
      lam * (∫ x in U, u x * w x) + ∫ x in U, ⟪flux ν ψ p x, r x⟫ =
        (∫ x in U, f x * w x) - ∫ x in U, ⟪g x, r x⟫ := by
  obtain ⟨v, hv⟩ := exists_weak hU hν hlam hψ (hf.toLp f) (hg.toLp g)
  refine ⟨H10Space.fst U v, H10Space.snd U v, H10Space.isH10 v, fun w r hw => ?_⟩
  have h : lam * ⟪H10Space.fst U v, hw.memLp.toLp w⟫ +
      ⟪fluxL ν hψ (H10Space.snd U v), hw.gradMemLp.toLp r⟫ =
        ⟪hf.toLp f, hw.memLp.toLp w⟫ - ⟪hg.toLp g, hw.gradMemLp.toLp r⟫ :=
    hv (H10Space.mk hw)
  have a1 := inner_real_toLp (H10Space.fst U v) hw.memLp
  have a2 := inner_fluxL (ν := ν) hψ (H10Space.snd U v) hw.gradMemLp
  have a3 : ⟪hf.toLp f, hw.memLp.toLp w⟫ = ∫ x in U, f x * w x := by
    rw [inner_toLp_eq]
    exact integral_congr_ae (ae_of_all _ fun a => by simp [mul_comm])
  have a4 := inner_toLp_eq hg hw.gradMemLp
  exact (congrArg₂ (fun s t => lam * s + t) a1.symm a2.symm).trans
    (h.trans (congrArg₂ (fun s t => s - t) a3 a4))

/-- The same without a divergence on the right side. -/
theorem exists_solution (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (hψ : MemLp ψ ∞ (volume.restrict U)) {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃ u p, IsH10 U u p ∧ ∀ w r, IsH10 U w r →
      lam * (∫ x in U, u x * w x) + ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, f x * w x := by
  simpa using exists_solution_div (g := fun _ => 0) hU hν hlam hψ hf (by simp)

end Resolvent

/-- Existence for the Dirichlet problem in a square. -/
theorem ResolventExists.proof : ResolventExists.Stmt := by
  intro ν lam l ψ f z hν hψ hlam _ hf
  obtain ⟨u, p, hu, h⟩ := Resolvent.exists_solution (Resolvent.volume_openSquare_ne_top z l) hν
    hlam (Resolvent.memLp_top_of_continuous hψ z l) hf
  exact ⟨u, p, hu, fun φ hφ => h _ _ (Resolvent.isH10_of_isTest hφ)⟩

end PlanarASD
