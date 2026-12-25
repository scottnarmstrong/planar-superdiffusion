module

public import PlanarASD.Proofs.Inverse.AssemblyBasic
public import PlanarASD.Statements.Background.PDE.Equations
public import PlanarASD.Statements.Background.PDE.Response
public import PlanarASD.Statements.Background.PDE.Spaces
public import PlanarASD.Statements.Inverse.Variational

/-! Assembly of §5.1: Lemmas 5.1 and 5.2, from `DirichletProblem`, `H10MeanGrad` and
`ResponseAttained`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace InverseAsm

section
variable {κ : Measure Plane} {ν : ℝ} {ψ : Plane → ℝ} {p q : Plane → Plane}

theorem memLp_defect (hψ : MemLp ψ ∞ κ) (hp : MemLp p 2 κ) (hq : MemLp q 2 κ) :
    MemLp (fun x => q x - ψ x • rot (p x)) 2 κ := hq.sub (memLp_stream hψ hp)

theorem integrable_cost (hψ : MemLp ψ ∞ κ) (hp : MemLp p 2 κ) (hq : MemLp q 2 κ) :
    Integrable (costDensity ν ψ p q) κ :=
  ((integrable_sq hp).const_mul ν).add ((integrable_sq (memLp_defect hψ hp hq)).const_mul ν⁻¹)

end

/-- The solution of the homogeneous equation with given boundary values. -/
theorem exists_solution (hD : DirichletProblem.Stmt) {U : Set Plane} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ν : ℝ} (hν : 0 < ν) {ψ : Plane → ℝ}
    (hψ : MemLp ψ ∞ (volume.restrict U)) {V : Plane → ℝ} {pV : Plane → Plane} (hV : IsH1 U V pV) :
    ∃ u p, IsWeakSolution U ν ψ 0 u p ∧ IsH10 U (u - V) (p - pV) := by
  obtain ⟨u, p, h1, h2, h3, -⟩ := hD U hU hb ν hν ψ hψ V pV hV 0 0 MemLp.zero MemLp.zero
  exact ⟨u, p, ⟨h2, fun w r hw => by simpa using h3 w r hw⟩, h1⟩

end InverseAsm

/-- Lemma 5.1. -/
theorem Replacement.proof : Replacement.Stmt := by
  intro z l ν hl hν ψ hψ V u pV q p hV hq hdiv hu hw
  have hψ' := memLp_top_of_continuousOn hψ
  have h1 : ∫ x in openSquare z l, ⟪flux ν ψ p x, (p - pV) x⟫ = 0 := by
    simpa using hu.eqn _ _ hw
  have h2 : ∫ x in openSquare z l, ⟪q x, (p - pV) x⟫ = 0 := inner_H10_eq_zero hq hdiv hw
  have i1 := integrable_inner (memLp_flux (ν := ν) hψ' hu.gradMemLp) hw.gradMemLp
  have i2 := integrable_inner hq hw.gradMemLp
  have i3 := (integrable_sq hu.gradMemLp).const_mul ν
  have i4 := integrable_cost (ν := ν) hψ' hV.gradMemLp hq
  have key : ∫ x in openSquare z l, (ν * ‖p x‖ ^ 2 + 2 * ⟪q x, (p - pV) x⟫) ≤
      ∫ x in openSquare z l, (costDensity ν ψ pV q x + 2 * ⟪flux ν ψ p x, (p - pV) x⟫) := by
    refine integral_mono (i3.add (i2.const_mul 2)) (i4.add (i1.const_mul 2)) fun x => ?_
    have hs : 0 ≤ ν⁻¹ * ‖q x - ψ x • rot (pV x) - ν • (p x - pV x)‖ ^ 2 := by positivity
    have e : costDensity ν ψ pV q x + 2 * ⟪flux ν ψ p x, (p - pV) x⟫ -
        (ν * ‖p x‖ ^ 2 + 2 * ⟪q x, (p - pV) x⟫) =
        ν⁻¹ * ‖q x - ψ x • rot (pV x) - ν • (p x - pV x)‖ ^ 2 := by
      simp only [costDensity, flux, norm_sq_eq, inner_eq, Pi.sub_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot_zero', rot_one']
      field_simp
      ring
    dsimp only
    linarith
  rw [integral_add i3 (i2.const_mul 2), integral_add i4 (i1.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul, h1, h2] at key
  linarith

/-- The set of values in (5.2). -/
@[expose] def InverseAsm.pairValues (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ) (e : Plane) : Set ℝ :=
  {m | ∃ (V : Plane → ℝ) (pV q : Plane → Plane), IsH1 (openSquare z l) V pV ∧
    MemLp q 2 (volume.restrict (openSquare z l)) ∧
    (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ = 0) ∧
    m = 2 * ⟪e, ⨍ x in openSquare z l, pV x⟫ - ⨍ x in openSquare z l, costDensity ν ψ pV q x}

/-- Proof of Lemma 5.2: every solution gives an admissible pair with the same value. -/
theorem InverseAsm.mem_pairValues (hD : DirichletProblem.Stmt) (hM : H10MeanGrad.Stmt) {z : Plane}
    {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) {ψ : Plane → ℝ} (hψ : ContinuousOn ψ (closedSquare z l))
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsWeakSolution (openSquare z l) ν ψ 0 u p)
    (e : Plane) : 2 * ⟪e, ⨍ x in openSquare z l, p x⟫ - ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 ∈
      pairValues z l ν ψ e := by
  have hψ' := memLp_top_of_continuousOn hψ
  have hψn : MemLp (fun x => -ψ x) ∞ (volume.restrict (openSquare z l)) := hψ'.neg
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_square z hl
  obtain ⟨u', p', hu', hw⟩ := exists_solution hD (isOpen_openSquare z l) (isBounded_openSquare z l)
    hν hψn hu.toIsH1
  have hwr : IsH10 (openSquare z l) ((-2⁻¹ : ℝ) • (u' - u) + (0 : ℝ) • (u' - u))
    ((-2⁻¹ : ℝ) • (p' - p) + (0 : ℝ) • (p' - p)) := IsH10.lin hw hw _ _
  set r : Plane → Plane := (-2⁻¹ : ℝ) • (p' - p) + (0 : ℝ) • (p' - p) with hr
  have hV : IsH1 (openSquare z l) ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • u')
    ((2⁻¹ : ℝ) • p + (2⁻¹ : ℝ) • p') := IsH1.lin hu.toIsH1 hu'.toIsH1 _ _
  set pV : Plane → Plane := (2⁻¹ : ℝ) • p + (2⁻¹ : ℝ) • p' with hpV
  have f1 := memLp_flux (ν := ν) hψ' hu.gradMemLp
  have f2 := memLp_flux (ν := ν) hψn hu'.gradMemLp
  have hrx : ∀ x, r x = (2⁻¹ : ℝ) • (p x - p' x) := fun x => by
    ext i; simp [hr]; ring
  have hVx : ∀ x, pV x = (2⁻¹ : ℝ) • (p x + p' x) := fun x => by
    ext i; simp [hpV]
  refine ⟨_, pV, fun x => ν • r x + ψ x • rot (pV x), hV,
    (hwr.gradMemLp.const_smul ν).add (memLp_stream hψ' hV.gradMemLp), fun φ hφ => ?_, ?_⟩
  · have e1 : ∫ x in openSquare z l, ⟪flux ν ψ p x, ∇ φ x⟫ = 0 := by
      simpa using hu.eqn _ _ (IsTest.isH10 hφ)
    have e2 : ∫ x in openSquare z l, ⟪flux ν (fun x => -ψ x) p' x, ∇ φ x⟫ = 0 := by
      simpa using hu'.eqn _ _ (IsTest.isH10 hφ)
    have i1 := integrable_inner f1 (test_memLp_grad hφ)
    have i2 := integrable_inner f2 (test_memLp_grad hφ)
    have : ∀ x, ⟪ν • r x + ψ x • rot (pV x), ∇ φ x⟫ =
        2⁻¹ * (⟪flux ν ψ p x, ∇ φ x⟫ - ⟪flux ν (fun x => -ψ x) p' x, ∇ φ x⟫) := fun x => by
      rw [hrx, hVx]
      simp only [flux, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rot_zero', rot_one']
      ring
    simp only [this]
    rw [integral_const_mul, integral_sub i1 i2, e1, e2]; simp
  · have e1 : ∫ x in openSquare z l, ⟪flux ν ψ p x, r x⟫ = 0 := by simpa using hu.eqn _ _ hwr
    have e2 : ∫ x in openSquare z l, ⟪flux ν (fun x => -ψ x) p' x, r x⟫ = 0 := by
      simpa using hu'.eqn _ _ hwr
    have i1 := integrable_inner f1 hwr.gradMemLp
    have i2 := integrable_inner f2 hwr.gradMemLp
    have hm : ∫ x in openSquare z l, pV x = ∫ x in openSquare z l, p x := by
      have h0 := hM _ (isOpen_openSquare z l) (isBounded_openSquare z l) _ _ hwr
      have : ∀ x, pV x = p x - r x := fun x => by rw [hrx, hVx]; ext i; simp; ring
      simp only [this]
      rw [integral_sub (hu.gradMemLp.integrable one_le_two) (hwr.gradMemLp.integrable one_le_two),
        h0, sub_zero]
    have hc : ∫ x in openSquare z l, costDensity ν ψ pV (fun x => ν • r x + ψ x • rot (pV x)) x =
        ν * ∫ x in openSquare z l, ‖p x‖ ^ 2 := by
      have : ∀ x, costDensity ν ψ pV (fun x => ν • r x + ψ x • rot (pV x)) x = ν * ‖p x‖ ^ 2 -
          (⟪flux ν ψ p x, r x⟫ + ⟪flux ν (fun x => -ψ x) p' x, r x⟫) := fun x => by
        simp only [costDensity, add_sub_cancel_right]
        rw [hrx, hVx]
        simp only [flux, norm_sq_eq, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, rot_zero', rot_one']
        field_simp
        ring
      have i3 : Integrable (fun x => ⟪flux ν ψ p x, r x⟫ +
        ⟪flux ν (fun x => -ψ x) p' x, r x⟫) (volume.restrict (openSquare z l)) := i1.add i2
      simp only [this]
      rw [integral_sub ((integrable_sq hu.gradMemLp).const_mul ν) i3,
        integral_add i1 i2, e1, e2, integral_const_mul]
      simp
    rw [setAverage_square z hl, setAverage_square z hl, setAverage_square z hl,
      setAverage_square z hl, hm, hc]
    simp only [smul_eq_mul]; ring

/-- Lemma 5.2, the formula. -/
theorem Unconstrained.proof_of (hD : DirichletProblem.Stmt) (hM : H10MeanGrad.Stmt)
    (hA : ResponseAttained.Stmt) : Unconstrained.Stmt := by
  intro z l ν hl hν ψ hψ e
  have hψ' := memLp_top_of_continuousOn hψ
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_square z hl
  obtain ⟨hG, u₀, p₀, hu₀, a1, a2⟩ := hA z l hl ν hν ψ hψ' e
  constructor
  · rintro m ⟨V, pV, q, hV, hq, hdiv, rfl⟩
    obtain ⟨u, p, hu, hw⟩ := exists_solution hD (isOpen_openSquare z l) (isBounded_openSquare z l)
      hν hψ' hV
    have h1 := Replacement.proof z l ν hl hν ψ hψ V u pV q p hV hq hdiv hu hw
    have h2 : ∫ x in openSquare z l, p x = ∫ x in openSquare z l, pV x := by
      have h0 := hM _ (isOpen_openSquare z l) (isBounded_openSquare z l) _ _ hw
      simp only [Pi.sub_apply] at h0
      rwa [integral_sub (hu.gradMemLp.integrable one_le_two)
        (hV.gradMemLp.integrable one_le_two), sub_eq_zero] at h0
    refine le_trans ?_ (hG.2 ⟨u, p, hu, rfl⟩)
    rw [setAverage_square z hl, setAverage_square z hl, setAverage_square z hl,
      setAverage_square z hl, h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (l ^ 2)⁻¹)
    simp only [smul_eq_mul]
    linarith
  · intro b hb
    have h1 := hb (mem_pairValues hD hM hl hν hψ hu₀ e)
    rw [a1, a2] at h1
    linarith

section Consequences
variable {z : Plane} {l ν : ℝ} {ψ : Plane → ℝ} {e : Plane}

theorem InverseAsm.costDensity_scale (c : ℝ) (p q : Plane → Plane) (x : Plane) :
    costDensity ν ψ (c • p) (c • q) x = c ^ 2 * costDensity ν ψ p q x := by
  simp only [costDensity, Pi.smul_apply, rot_smul]
  rw [smul_comm (ψ x) c, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- Scaling of an admissible pair. -/
theorem InverseAsm.scale_mem {V : Plane → ℝ} {pV q : Plane → Plane}
    (hV : IsH1 (openSquare z l) V pV) (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hdiv : ∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪q x, ∇ φ x⟫ = 0) (c : ℝ) :
    2 * (c * ⟪e, ⨍ x in openSquare z l, pV x⟫) -
      c ^ 2 * ⨍ x in openSquare z l, costDensity ν ψ pV q x ∈ pairValues z l ν ψ e := by
  have h := IsH1.lin hV hV c 0
  simp only [zero_smul, add_zero] at h
  refine ⟨_, _, c • q, h, hq.const_smul c, fun φ hφ => ?_, ?_⟩
  · simp only [Pi.smul_apply, real_inner_smul_left]
    rw [integral_const_mul, hdiv φ hφ, mul_zero]
  · simp only [costDensity_scale, Pi.smul_apply]
    rw [average_const_mul, setAverage_eq (f := fun x => c • pV x), integral_smul, smul_comm,
      ← setAverage_eq, inner_smul_right]

end Consequences

/-- Lemma 5.2, the sign of the stream. -/
theorem SignSymmetry.proof_of (hU : Unconstrained.Stmt) : SignSymmetry.Stmt := by
  intro z l ν hl hν ψ hψ
  have key : ∀ e, responseForm (openSquare z l) ν (fun x => -ψ x) e =
      responseForm (openSquare z l) ν ψ e := by
    intro e
    have h1 := hU z l ν hl hν _ hψ.neg e
    have h2 := hU z l ν hl hν ψ hψ e
    change IsLUB (pairValues z l ν (fun x => -ψ x) e) _ at h1
    change IsLUB (pairValues z l ν ψ e) _ at h2
    have sub : ∀ χ : Plane → ℝ, pairValues z l ν (fun x => -χ x) e ⊆ pairValues z l ν χ e := by
      rintro χ m ⟨V, pV, q, hV, hq, hdiv, rfl⟩
      refine ⟨V, pV, fun x => -q x, hV, hq.neg, fun φ hφ => ?_, ?_⟩
      · simp only [inner_neg_left, integral_neg, hdiv φ hφ, neg_zero]
      · have : ∀ x, costDensity ν χ pV (fun x => -q x) x =
            costDensity ν (fun x => -χ x) pV q x := fun x => by
          simp only [costDensity, neg_smul, sub_neg_eq_add]
          rw [← norm_neg (-q x - χ x • rot (pV x)), neg_sub, sub_neg_eq_add, add_comm (q x)]
        simp only [this]
    have h3 := sub fun x => -ψ x
    simp only [neg_neg] at h3
    rw [Subset.antisymm (sub ψ) h3] at h1
    exact h1.unique h2
  ext i j
  simp only [coarseInv, key]

/-- Lemma 5.2 and Lemma 5.3, monotonicity in the viscosity. -/
theorem ViscosityMonotone.proof_of (hU : Unconstrained.Stmt) : ViscosityMonotone.Stmt := by
  intro z l ν ν' hl hν hνν ψ hψ e
  have hν' : 0 < ν' := hν.trans_le hνν
  have hψ' := memLp_top_of_continuousOn hψ
  have h1 := hU z l ν hl hν ψ hψ e
  have h2 := hU z l ν' hl hν' ψ hψ e
  have hc1 : ν / ν' ≤ 1 := (div_le_one hν').2 hνν
  have hc0 : 0 < ν / ν' := div_pos hν hν'
  have hc2 : (ν / ν') ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
  have mono : ∀ {f g : Plane → ℝ}, IntegrableOn f (openSquare z l) →
      IntegrableOn g (openSquare z l) → (∀ x, f x ≤ g x) →
      ⨍ x in openSquare z l, f x ≤ ⨍ x in openSquare z l, g x := by
    intro f g hf hg h
    rw [setAverage_square z hl, setAverage_square z hl]
    exact smul_le_smul_of_nonneg_left (integral_mono hf hg h) (by positivity)
  constructor
  · rw [inv_mul_le_iff₀ hν']
    refine h2.2 ?_
    rintro m ⟨V, pV, q, hV, hq, hdiv, rfl⟩
    have h3 := h1.1 (scale_mem (e := e) (ν := ν) (ψ := ψ) hV hq hdiv (ν / ν'))
    have h4 := mono ((integrable_cost (ν := ν) hψ' hV.gradMemLp hq).const_mul (ν' * ν⁻¹ *
      (ν / ν') ^ 2)) (integrable_cost (ν := ν') hψ' hV.gradMemLp hq) fun x => by
        have e1 : ν' * ν⁻¹ * (ν / ν') ^ 2 * costDensity ν ψ pV q x =
            (ν / ν') ^ 2 * (ν' * ‖pV x‖ ^ 2) + ν'⁻¹ * ‖q x - ψ x • rot (pV x)‖ ^ 2 := by
          simp only [costDensity]; field_simp
        rw [e1, costDensity]
        have := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ ν' * ‖pV x‖ ^ 2)
        linarith
    rw [average_const_mul] at h4
    calc _ ≤ 2 * ⟪e, ⨍ x in openSquare z l, pV x⟫ - ν' * ν⁻¹ * (ν / ν') ^ 2 *
          ⨍ x in openSquare z l, costDensity ν ψ pV q x := by linarith
      _ = ν' * (ν⁻¹ * (2 * (ν / ν' * ⟪e, ⨍ x in openSquare z l, pV x⟫) - (ν / ν') ^ 2 *
          ⨍ x in openSquare z l, costDensity ν ψ pV q x)) := by field_simp
      _ ≤ _ := by gcongr
  · rw [← le_div_iff₀' hν]
    refine h1.2 ?_
    rintro m ⟨V, pV, q, hV, hq, hdiv, rfl⟩
    have h3 := h2.1 (scale_mem (e := e) (ν := ν') (ψ := ψ) hV hq hdiv (ν / ν'))
    have h4 := mono ((integrable_cost (ν := ν') hψ' hV.gradMemLp hq).const_mul (ν' * ν⁻¹ *
      (ν / ν') ^ 2)) (integrable_cost (ν := ν) hψ' hV.gradMemLp hq) fun x => by
        have e1 : ν' * ν⁻¹ * (ν / ν') ^ 2 * costDensity ν' ψ pV q x =
            ν * ‖pV x‖ ^ 2 + (ν / ν') ^ 2 * (ν⁻¹ * ‖q x - ψ x • rot (pV x)‖ ^ 2) := by
          simp only [costDensity]; field_simp
        rw [e1, costDensity]
        have := mul_le_mul_of_nonneg_right hc2
          (by positivity : 0 ≤ ν⁻¹ * ‖q x - ψ x • rot (pV x)‖ ^ 2)
        linarith
    rw [average_const_mul] at h4
    rw [le_div_iff₀' hν]
    calc _ ≤ ν * (2 * ⟪e, ⨍ x in openSquare z l, pV x⟫ - ν' * ν⁻¹ * (ν / ν') ^ 2 *
          ⨍ x in openSquare z l, costDensity ν' ψ pV q x) := by gcongr
      _ = ν' * (2 * (ν / ν' * ⟪e, ⨍ x in openSquare z l, pV x⟫) - (ν / ν') ^ 2 *
          ⨍ x in openSquare z l, costDensity ν' ψ pV q x) := by field_simp
      _ ≤ _ := by gcongr

end PlanarASD
