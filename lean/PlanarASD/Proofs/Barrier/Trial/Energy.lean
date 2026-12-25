module

public import PlanarASD.Statements.Barrier.Lower
public import PlanarASD.Proofs.Inverse.AssemblyBasic
public import PlanarASD.Proofs.PDE.Spaces.Equations
public import PlanarASD.Proofs.PDE.Spaces.Response
public import PlanarASD.Proofs.PDE.Spaces.Skew

/-! The common step of the two lower bounds for `c` (Proposition 8.1 and Lemma 8.2): on a square
of side one a solution with `(∫∇u)₁ = ±1` gives `e₁·C_ν(S)e₁ ≥ Σ⁻¹`, where `Σ` is its energy; and
the solution with prescribed boundary values has the mean gradient of those values. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Trial

/-- The unit vector `e₁`. -/
@[expose] noncomputable def e₁ : Plane := EuclideanSpace.single 0 1

theorem inner_e₁ (v : Plane) : ⟪e₁, v⟫ = v 0 := by
  simp [e₁, EuclideanSpace.inner_single_left]

/-- The solution of the Dirichlet problem on a square of side one. Its mean gradient is that of the
boundary values. -/
theorem exists_solution (c : Plane) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ)) {V : Plane → ℝ}
    {pV : Plane → Plane} (hV : IsH1 (openSquare c 1) V pV) :
    ∃ u p, IsWeakSolution (openSquare c 1) ν f 0 u p ∧
      IsH10 (openSquare c 1) (u - V) (p - pV) ∧
      ∫ x in openSquare c 1, p x = ∫ x in openSquare c 1, pV x := by
  have hb : Bornology.IsBounded (openSquare c 1) := Spaces.isBounded_openSquare c 1
  have hf : MemLp f ∞ (volume.restrict (openSquare c 1)) :=
    InverseAsm.memLp_top_of_continuousOn f.continuous.continuousOn
  have := InverseAsm.isFiniteMeasure_square c one_pos
  obtain ⟨u, p, h10, h1, heq, -⟩ := DirichletProblem.proof _ (InverseAsm.isOpen_openSquare c 1) hb
    ν hν f hf V pV hV (fun _ => 0) (fun _ => 0) MemLp.zero MemLp.zero
  refine ⟨u, p, ⟨h1, fun w r hw => ?_⟩, h10, ?_⟩
  · rw [heq w r hw]
    simp
  have h0 := H10MeanGrad.proof _ (InverseAsm.isOpen_openSquare c 1) hb _ _ h10
  have i1 : Integrable p (volume.restrict (openSquare c 1)) := h1.gradMemLp.integrable one_le_two
  have i2 : Integrable pV (volume.restrict (openSquare c 1)) :=
    hV.gradMemLp.integrable one_le_two
  simp only [Pi.sub_apply] at h0
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  exact h0

private theorem rot_smul' (t : ℝ) (v : Plane) : rot (t • v) = t • rot v := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rot]

private theorem solution_smul {U : Set Plane} {ν : ℝ} {ψ u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakSolution U ν ψ 0 u p) (t : ℝ) : IsWeakSolution U ν ψ 0 (t • u) (t • p) := by
  refine ⟨h.toIsH1.const_smul t, fun w r hw => ?_⟩
  have e : ∀ x, ⟪flux ν ψ (t • p) x, r x⟫ = t * ⟪flux ν ψ p x, r x⟫ := fun x => by
    have : flux ν ψ (t • p) x = t • flux ν ψ p x := by
      simp only [flux, Pi.smul_apply, rot_smul']
      module
    rw [this, real_inner_smul_left]
  simp only [e]
  rw [integral_const_mul, h.eqn w r hw]
  simp

/-- `e₁·C_ν(S)e₁ ≥ Σ⁻¹`, written as a product, proof of Proposition 8.1. -/
theorem one_le_responseForm_mul (c : Plane) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsWeakSolution (openSquare c 1) ν f 0 u p) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hp : (∫ x in openSquare c 1, p x) 0 = σ) :
    0 < responseForm (openSquare c 1) ν f e₁ ∧ 0 < ν * ∫ x in openSquare c 1, ‖p x‖ ^ 2 ∧
      1 ≤ responseForm (openSquare c 1) ν f e₁ *
        (ν * ∫ x in openSquare c 1, ‖p x‖ ^ 2) := by
  set S := openSquare c 1 with hS
  set E := ν * ∫ x in S, ‖p x‖ ^ 2 with hE
  have hf : MemLp f ∞ (volume.restrict S) :=
    InverseAsm.memLp_top_of_continuousOn f.continuous.continuousOn
  have havg : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Plane → F),
      ⨍ x in S, g x = ∫ x in S, g x := by
    intro F _ _ g
    rw [hS, InverseAsm.setAverage_square c one_pos]
    norm_num
  have hE0 : 0 ≤ E := mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)
  -- the multiples of `u` in (1.9)
  have key : ∀ t : ℝ, 2 * t - t ^ 2 * E ≤ responseForm S ν f e₁ := by
    intro t
    have hmax := (ResponseAttained.proof c 1 one_pos ν hν f hf e₁).1.2
    refine hmax ⟨(t * σ) • u, (t * σ) • p, solution_smul hu _, ?_⟩
    rw [havg, havg, inner_e₁]
    have h1 : (∫ x in S, ((t * σ) • p) x) 0 = t * σ * σ := by
      simp only [Pi.smul_apply]
      rw [integral_smul, PiLp.smul_apply, hp, smul_eq_mul]
    have h2 : ∫ x in S, ‖((t * σ) • p) x‖ ^ 2 = t ^ 2 * ∫ x in S, ‖p x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show ‖(t * σ) • p x‖ ^ 2 = t ^ 2 * ‖p x‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hσ, mul_one]
    rw [h1, h2, hE, mul_assoc t σ σ, ← sq σ, hσ]
    ring
  have hEpos : 0 < E := by
    refine lt_of_le_of_ne hE0 fun h => ?_
    have h1 := key (|responseForm S ν f e₁| + 1)
    rw [← h] at h1
    linarith [le_abs_self (responseForm S ν f e₁), abs_nonneg (responseForm S ν f e₁)]
  have h := key E⁻¹
  have e : 2 * E⁻¹ - E⁻¹ ^ 2 * E = E⁻¹ := by
    field_simp
    ring
  rw [e] at h
  have hpos : 0 < responseForm S ν f e₁ := (inv_pos.mpr hEpos).trans_le h
  refine ⟨hpos, hEpos, ?_⟩
  have := mul_le_mul_of_nonneg_right h hE0
  rwa [inv_mul_cancel₀ hEpos.ne'] at this

end PlanarASD.Trial
