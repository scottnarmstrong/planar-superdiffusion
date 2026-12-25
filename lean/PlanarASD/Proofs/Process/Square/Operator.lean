module

public import PlanarASD.Proofs.Process.Square.Space
public import MarkovProcess.Semigroup.ResolventGeneration

/-! # The resolvent in `L²(U)` and the semigroup it generates

Tool for §12.1. From the `Setting` we get the operators
`sol h α: f ↦ (R_α f, ∇R_α f)`, the contractive resolvent family, and the semigroup of
`MarkovProcess` (`ContractiveResolvent.generatedSemigroup`). -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.SquareSemi

variable {U : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M)

/-- `x` solves `λu - 𝓛_ν u = f`. -/
@[expose] def Solves (lam : ℝ) (f : HU U) (x : HU U × KU U) : Prop :=
  x ∈ V U ∧ ∀ y ∈ V U, lam * ⟪x.1, y.1⟫ + form ν h.stream x.2 y.2 = ⟪f, y.1⟫

variable {h}

theorem Solves.energy {lam : ℝ} {f : HU U} {x : HU U × KU U} (hx : Solves h lam f x) :
    lam * ‖x.1‖ ^ 2 + ν * ‖x.2‖ ^ 2 = ⟪f, x.1⟫ := by
  rw [← hx.2 x hx.1, form_self, real_inner_self_eq_norm_sq]

theorem Solves.add {lam : ℝ} {f g : HU U} {x y : HU U × KU U} (hx : Solves h lam f x)
    (hy : Solves h lam g y) : Solves h lam (f + g) (x + y) := by
  refine ⟨(V U).add_mem hx.1 hy.1, fun z hz => ?_⟩
  rw [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left, form_add_left,
    ← hx.2 z hz, ← hy.2 z hz]
  ring

theorem Solves.smul {lam : ℝ} {f : HU U} {x : HU U × KU U} (c : ℝ) (hx : Solves h lam f x) :
    Solves h lam (c • f) (c • x) := by
  refine ⟨(V U).smul_mem c hx.1, fun z hz => ?_⟩
  rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_left, form_smul_left,
    ← hx.2 z hz]
  ring

theorem Solves.sub {lam : ℝ} {f g : HU U} {x y : HU U × KU U} (hx : Solves h lam f x)
    (hy : Solves h lam g y) : Solves h lam (f - g) (x - y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem Solves.eq_zero {lam : ℝ} (hlam : 0 < lam) {x : HU U × KU U} (hx : Solves h lam 0 x) :
    x = 0 := by
  have e := hx.energy
  rw [inner_zero_left] at e
  have a : 0 ≤ lam * ‖x.1‖ ^ 2 := by positivity
  have b : 0 ≤ ν * ‖x.2‖ ^ 2 := mul_nonneg h.pos.le (sq_nonneg _)
  have a0 : lam * ‖x.1‖ ^ 2 = 0 := by linarith
  have b0 : ν * ‖x.2‖ ^ 2 = 0 := by linarith
  refine Prod.ext (norm_eq_zero.1 ?_) (norm_eq_zero.1 ?_)
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 a0).resolve_left hlam.ne')
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 b0).resolve_left h.pos.ne')

theorem Solves.unique {lam : ℝ} (hlam : 0 < lam) {f : HU U} {x y : HU U × KU U}
    (hx : Solves h lam f x) (hy : Solves h lam f y) : x = y := by
  have := hx.sub hy
  rw [sub_self] at this
  exact sub_eq_zero.1 (this.eq_zero hlam)

theorem Solves.norm_fst_le {lam : ℝ} (hlam : 0 < lam) {f : HU U} {x : HU U × KU U}
    (hx : Solves h lam f x) : ‖x.1‖ ≤ lam⁻¹ * ‖f‖ := by
  have e := hx.energy
  have b : 0 ≤ ν * ‖x.2‖ ^ 2 := mul_nonneg h.pos.le (sq_nonneg _)
  have c := real_inner_le_norm f x.1
  have d : lam * ‖x.1‖ * ‖x.1‖ ≤ ‖f‖ * ‖x.1‖ := by nlinarith
  rw [le_inv_mul_iff₀ hlam]
  rcases (norm_nonneg x.1).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right d h0

theorem Solves.norm_le {lam : ℝ} (hlam : 0 < lam) {f : HU U} {x : HU U × KU U}
    (hx : Solves h lam f x) : ‖x‖ ≤ (lam⁻¹ + √(lam⁻¹ * ν⁻¹)) * ‖f‖ := by
  have h1 := hx.norm_fst_le hlam
  have hi : 0 ≤ lam⁻¹ * ν⁻¹ := mul_nonneg (inv_nonneg.2 hlam.le) (inv_nonneg.2 h.pos.le)
  have h2 : ‖x.2‖ ≤ √(lam⁻¹ * ν⁻¹) * ‖f‖ := by
    have e := hx.energy
    have a : 0 ≤ lam * ‖x.1‖ ^ 2 := by positivity
    have c : ν * ‖x.2‖ ^ 2 ≤ lam⁻¹ * ‖f‖ ^ 2 := by
      have := (real_inner_le_norm f x.1).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg f))
      nlinarith
    have d : ‖x.2‖ ^ 2 ≤ (√(lam⁻¹ * ν⁻¹) * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hi, mul_assoc, mul_comm ν⁻¹, ← mul_assoc,
        le_mul_inv_iff₀ h.pos, mul_comm]
      exact c
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 d
  rw [Prod.norm_def, add_mul]
  exact max_le (h1.trans (le_add_of_nonneg_right (by positivity)))
    (h2.trans (le_add_of_nonneg_left (by positivity)))

variable (h)

theorem exists_solves {lam : ℝ} (hlam : 0 < lam) (f : HU U) : ∃ x, Solves h lam f x :=
  h.solve lam hlam f

/-- `f ↦ (R_λ f, ∇R_λ f)`. -/
noncomputable def sol (lam : PositiveShift) : HU U →L[ℝ] HU U × KU U :=
  LinearMap.mkContinuous
    { toFun := fun f => (exists_solves h lam.2 f).choose
      map_add' := fun f g => Solves.unique lam.2 (exists_solves h lam.2 (f + g)).choose_spec
        ((exists_solves h lam.2 f).choose_spec.add (exists_solves h lam.2 g).choose_spec)
      map_smul' := fun c f => Solves.unique lam.2 (exists_solves h lam.2 (c • f)).choose_spec
        ((exists_solves h lam.2 f).choose_spec.smul c) }
    ((lam : ℝ)⁻¹ + √((lam : ℝ)⁻¹ * ν⁻¹))
    fun f => (exists_solves h lam.2 f).choose_spec.norm_le lam.2

theorem solves_sol (lam : PositiveShift) (f : HU U) : Solves h lam f (sol h lam f) :=
  (exists_solves h lam.2 f).choose_spec

/-- `R_λ` in `L²(U)`. -/
@[expose] noncomputable def res (lam : PositiveShift) : HU U →L[ℝ] HU U :=
  (ContinuousLinearMap.fst ℝ (HU U) (KU U)).comp (sol h lam)

/-- `∇R_λ`. -/
@[expose] noncomputable def grad (lam : PositiveShift) : HU U →L[ℝ] KU U :=
  (ContinuousLinearMap.snd ℝ (HU U) (KU U)).comp (sol h lam)

theorem sol_apply (lam : PositiveShift) (f : HU U) : sol h lam f = (res h lam f, grad h lam f) :=
  rfl

theorem res_mem (lam : PositiveShift) (f : HU U) : (res h lam f, grad h lam f) ∈ V U :=
  (solves_sol h lam f).1

theorem res_eqn (lam : PositiveShift) (f : HU U) {y : HU U × KU U} (hy : y ∈ V U) :
    (lam : ℝ) * ⟪res h lam f, y.1⟫ + form ν h.stream (grad h lam f) y.2 = ⟪f, y.1⟫ :=
  (solves_sol h lam f).2 y hy

theorem eq_res {lam : PositiveShift} {f : HU U} {x : HU U × KU U} (hx : Solves h lam f x) :
    x.1 = res h lam f :=
  congrArg Prod.fst (hx.unique lam.2 (solves_sol h lam f))

/-- `f` is determined by `R_λ f`. -/
theorem eq_zero_of_res_eq_zero {lam : PositiveShift} {f : HU U} (hf : res h lam f = 0) :
    f = 0 := by
  have h0 : grad h lam f = 0 := by
    have e := (solves_sol h lam f).energy
    change (lam : ℝ) * ‖res h lam f‖ ^ 2 + ν * ‖grad h lam f‖ ^ 2 = ⟪f, res h lam f⟫ at e
    rw [hf, norm_zero, inner_zero_right] at e
    have : ν * ‖grad h lam f‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1
      ((pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 this).resolve_left h.pos.ne'))
  refine eq_zero_of_inner_test h.isOpen fun φ hφ => ?_
  rw [← res_eqn h lam f (test_mem_V hφ), hf, h0, inner_zero_left, mul_zero, zero_add,
    form_zero_left]

theorem res_identity (a b : PositiveShift) :
    res h a - res h b = ((b : ℝ) - (a : ℝ)) • (res h a).comp (res h b) := by
  ext1 f
  have key : Solves h a f (sol h b f + ((b : ℝ) - a) • sol h a (res h b f)) := by
    refine ⟨(V U).add_mem (solves_sol h b f).1 ((V U).smul_mem _ (solves_sol h a _).1),
      fun y hy => ?_⟩
    have e1 := res_eqn h b f hy
    have e2 := res_eqn h a (res h b f) hy
    simp only [sol_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_left, real_inner_smul_left, form_add_left, form_smul_left]
    linear_combination e1 + ((b : ℝ) - a) * e2
  have e := eq_res h key
  simp only [sol_apply, Prod.fst_add, Prod.smul_fst] at e
  simp only [_root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply]
  rw [← e]
  abel

theorem denseRange_res (lam : PositiveShift) : DenseRange (res h lam) := by
  have key : ((res h lam).toLinearMap.range).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have h0 : ⟪g, res h lam g⟫ = 0 := by
      rw [real_inner_comm]
      exact hg _ ⟨g, rfl⟩
    have hz : sol h lam g = 0 := by
      have e := (solves_sol h lam g).energy
      change (lam : ℝ) * ‖res h lam g‖ ^ 2 + ν * ‖grad h lam g‖ ^ 2 = ⟪g, res h lam g⟫ at e
      rw [h0] at e
      have a : 0 ≤ (lam : ℝ) * ‖res h lam g‖ ^ 2 := mul_nonneg lam.2.le (sq_nonneg _)
      have b : 0 ≤ ν * ‖grad h lam g‖ ^ 2 := mul_nonneg h.pos.le (sq_nonneg _)
      have a0 : (lam : ℝ) * ‖res h lam g‖ ^ 2 = 0 := by linarith
      have ha : res h lam g = 0 := norm_eq_zero.1
        ((pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 a0).resolve_left lam.2.ne'))
      have := eq_zero_of_res_eq_zero h ha
      rw [this, map_zero]
    refine eq_zero_of_inner_test h.isOpen fun φ hφ => ?_
    rw [← (solves_sol h lam g).2 _ (test_mem_V hφ), hz, Prod.fst_zero, Prod.snd_zero,
      inner_zero_left, mul_zero, zero_add, form_zero_left]
  rw [DenseRange]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 key

/-- The resolvent family of `𝓛_ν` with zero boundary values. -/
@[expose] noncomputable def family : ContractiveResolvent (HU U) where
  operator := res h
  resolvent_identity := res_identity h
  opNorm_le_inv lam := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 lam.2.le)
    fun f => (solves_sol h lam f).norm_fst_le lam.2
  denseRange := denseRange_res h

/-- The semigroup `𝖳_t^U`. -/
@[expose] noncomputable def semigroup : StronglyContinuousContractionSemigroup (HU U) :=
  (family h).generatedSemigroup

theorem resolvent_semigroup (lam : PositiveShift) : (semigroup h).resolvent lam = res h lam :=
  (family h).resolvent_generatedSemigroup lam

end PlanarASD.SquareSemi
