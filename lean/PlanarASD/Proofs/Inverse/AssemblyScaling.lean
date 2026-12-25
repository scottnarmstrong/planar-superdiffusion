module

public import PlanarASD.Proofs.Inverse.AssemblyFixed
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Basic.Real.Pointwise

/-! Assembly of Lemma 5.3, scaling and rotation for one stream: the change of variables
`x ↦ z + l R x`, where `R` is a linear isometry that commutes with `J`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace Pointwise

namespace PlanarASD

open InverseAsm

namespace InverseAsm

/-- The similarity `x ↦ z + l R x`. -/
@[expose] def sim (R : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) (l : ℝ) (x : Plane) : Plane := z + l • R x

variable {R : Plane ≃ₗᵢ[ℝ] Plane} {z : Plane} {l : ℝ}

theorem sim_sim (hl : 0 < l) (x : Plane) :
    sim R z l (sim R.symm (-(l⁻¹ • R.symm z)) l⁻¹ x) = x := by
  simp only [sim, map_add, map_neg, map_smul, LinearIsometryEquiv.apply_symm_apply]
  rw [smul_add, smul_neg, smul_inv_smul₀ hl.ne', smul_inv_smul₀ hl.ne']; abel

theorem sim_sim' (hl : 0 < l) (x : Plane) :
    sim R.symm (-(l⁻¹ • R.symm z)) l⁻¹ (sim R z l x) = x := by
  simp only [sim, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rw [smul_add, inv_smul_smul₀ hl.ne']; abel

theorem continuous_sim : Continuous (sim R z l) := by unfold sim; fun_prop

theorem contDiff_sim {n : WithTop ℕ∞} : ContDiff ℝ n (sim R z l) := by
  unfold sim
  exact contDiff_const.add (R.contDiff.const_smul l)

/-- The similarity as a homeomorphism. -/
@[expose] noncomputable def simHomeo (R : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) (hl : 0 < l) :
    Plane ≃ₜ Plane where
  toFun := sim R z l
  invFun := sim R.symm (-(l⁻¹ • R.symm z)) l⁻¹
  left_inv := sim_sim' hl
  right_inv := sim_sim hl
  continuous_toFun := continuous_sim
  continuous_invFun := continuous_sim

theorem measurableEmbedding_sim (hl : 0 < l) : MeasurableEmbedding (sim R z l) :=
  (simHomeo R z hl).measurableEmbedding

theorem map_sim (hl : 0 < l) :
    (volume : Measure Plane).map (sim R z l) = ENNReal.ofReal (l ^ 2)⁻¹ • volume := by
  have h1 : sim R z l = (fun x => z + x) ∘ (fun x => l • x) ∘ R := rfl
  have m1 : Measurable fun x : Plane => z + x := measurable_const_add z
  have m2 : Measurable fun x : Plane => l • x := measurable_const_smul l
  have m3 : Measurable R := R.continuous.measurable
  rw [h1, ← Measure.map_map m1 (m2.comp m3), ← Measure.map_map m2 m3,
    R.measurePreserving.map_eq, Measure.map_addHaar_smul volume hl.ne',
    Measure.map_smul _ m1.aemeasurable, (measurePreserving_add_left volume z).map_eq,
    finrank_euclideanSpace_fin,
    abs_of_pos (by positivity)]

theorem map_sim_restrict (hl : 0 < l) (V : Set Plane) :
    (volume.restrict {x | sim R z l x ∈ V}).map (sim R z l) =
      ENNReal.ofReal (l ^ 2)⁻¹ • volume.restrict V := by
  rw [← Measure.restrict_smul, ← map_sim (R := R) (z := z) hl,
    (measurableEmbedding_sim hl).restrict_map]
  rfl

theorem integral_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hl : 0 < l)
    (V : Set Plane) (g : Plane → E) :
    ∫ x in {x | sim R z l x ∈ V}, g (sim R z l x) = (l ^ 2)⁻¹ • ∫ y in V, g y := by
  rw [← (measurableEmbedding_sim hl).integral_map, map_sim_restrict hl, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem memLp_sim {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {V : Set Plane}
    {g : Plane → E} (hg : MemLp g 2 (volume.restrict V)) :
    MemLp (fun x => g (sim R z l x)) 2 (volume.restrict {x | sim R z l x ∈ V}) := by
  have h := hg.smul_measure (c := ENNReal.ofReal (l ^ 2)⁻¹) ENNReal.ofReal_ne_top
  rw [← map_sim_restrict (R := R) (z := z) hl] at h
  exact ((measurableEmbedding_sim hl).memLp_map_measure_iff).1 h

theorem tendsto_sim {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {V : Set Plane}
    {g : ℕ → Plane → E} (hm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict V))
    (hg : Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => g n (sim R z l x)) 2
      (volume.restrict {x | sim R z l x ∈ V})) atTop (𝓝 0) := by
  have h1 : ∀ n, eLpNorm (fun x => g n (sim R z l x)) 2 (volume.restrict {x | sim R z l x ∈ V}) =
      ENNReal.ofReal (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (g n) 2 (volume.restrict V) := by
    intro n
    rw [← smul_eq_mul, ← eLpNorm_smul_measure_of_ne_top (by simp) _ _ (hm n),
      ← map_sim_restrict (R := R) (z := z) hl, (measurableEmbedding_sim hl).eLpNorm_map_measure]
    rfl
  simp only [h1]
  have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) hg
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
  rwa [mul_zero] at this

theorem fderiv_sim {f : Plane → ℝ} (hf : Differentiable ℝ f) (x e : Plane) :
    fderiv ℝ (fun x => f (sim R z l x)) x e = l * fderiv ℝ f (sim R z l x) (R e) := by
  have h1 : HasFDerivAt (sim R z l) (l • (R.toContinuousLinearEquiv : Plane →L[ℝ] Plane)) x := by
    unfold sim
    exact (R.toContinuousLinearEquiv.hasFDerivAt.const_smul l).const_add z
  have h2 := (hf (sim R z l x)).hasFDerivAt.comp x h1
  have h3 : fderiv ℝ (fun x => f (sim R z l x)) x = _ := h2.fderiv
  rw [h3]
  simp

theorem inner_grad (f : Plane → ℝ) (x v : Plane) : ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  simp [gradient]

theorem grad_sim {f : Plane → ℝ} (hf : Differentiable ℝ f) (x : Plane) :
    ∇ (fun x => f (sim R z l x)) x = l • R.symm (∇ f (sim R z l x)) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_grad, fderiv_sim hf, real_inner_smul_left, ← inner_grad]
  congr 1
  rw [← R.inner_map_map (R.symm _) v, R.apply_symm_apply]

theorem isTest_sim (hl : 0 < l) {V : Set Plane} {φ : Plane → ℝ} (h : IsTest V φ) :
    IsTest {x | sim R z l x ∈ V} fun x => φ (sim R z l x) where
  contDiff := h.contDiff.comp contDiff_sim
  compact := h.compact.comp_homeomorph (simHomeo R z hl)
  support := by
    have := tsupport_comp_eq_preimage φ (simHomeo R z hl)
    change tsupport (φ ∘ simHomeo R z hl) ⊆ _
    rw [this]
    exact fun x hx => h.support hx

/-- The weak gradient in any direction. -/
theorem weakGrad_dir {V : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 V u p)
    {φ : Plane → ℝ} (hφ : IsTest V φ) (v : Plane) :
    ∫ x in V, u x * fderiv ℝ φ x v = -∫ x in V, ⟪p x, v⟫ * φ x := by
  have h0 := h.weakGrad φ hφ 0
  have h1 := h.weakGrad φ hφ 1
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have e1 : ∀ x, u x * fderiv ℝ φ x v = v 0 * (u x * fderiv ℝ φ x (EuclideanSpace.single 0 1)) +
      v 1 * (u x * fderiv ℝ φ x (EuclideanSpace.single 1 1)) := fun x => by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have e2 : ∀ x, ⟪p x, v⟫ * φ x = v 0 * (p x 0 * φ x) + v 1 * (p x 1 * φ x) := fun x => by
    rw [inner_eq]; ring
  have i1 : ∀ i : Fin 2, Integrable (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict V) := fun i => h.memLp.integrable_mul (test_memLp_fderiv hφ _)
  have i2 : ∀ i : Fin 2, Integrable (fun x => p x i * φ x) (volume.restrict V) :=
    fun i => (memLp_coord h.gradMemLp i).integrable_mul (test_memLp hφ)
  simp only [e1, e2]
  rw [integral_add ((i1 0).const_mul _) ((i1 1).const_mul _), integral_add ((i2 0).const_mul _)
    ((i2 1).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, h0, h1]
  ring

theorem memLp_grad_sim (hl : 0 < l) {V : Set Plane} {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict V)) :
    MemLp (fun x => l • R.symm (p (sim R z l x))) 2 (volume.restrict {x | sim R z l x ∈ V}) :=
  ((R.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane).comp_memLp' (memLp_sim hl hp)).const_smul l

theorem isH1_sim (hl : 0 < l) {V : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 V u p) : IsH1 {x | sim R z l x ∈ V} (fun x => u (sim R z l x))
      fun x => l • R.symm (p (sim R z l x)) where
  memLp := memLp_sim hl h.memLp
  gradMemLp := memLp_grad_sim hl h.gradMemLp
  weakGrad φ hφ i := by
    set e : Plane := EuclideanSpace.single i 1
    set Ψ := sim R.symm (-(l⁻¹ • R.symm z)) l⁻¹ with hΨ
    have hφ' : IsTest V fun y => φ (Ψ y) := by
      have := isTest_sim (R := R.symm) (z := -(l⁻¹ • R.symm z)) (inv_pos.2 hl) hφ
      simpa only [mem_ofPred_eq, sim_sim hl, ofPred_mem_eq] using this
    have hd := hφ'.contDiff.differentiable (by simp)
    have e1 : ∀ x, fderiv ℝ φ x e = l * fderiv ℝ (fun y => φ (Ψ y)) (sim R z l x) (R e) := by
      intro x
      rw [← fderiv_sim hd]
      simp only [hΨ, sim_sim' hl]
    have e2 : ∀ x, (l • R.symm (p (sim R z l x))) i * φ x =
        l * (⟪p (sim R z l x), R e⟫ * φ (Ψ (sim R z l x))) := by
      intro x
      have : ⟪p (sim R z l x), R e⟫ = R.symm (p (sim R z l x)) i := by
        rw [← R.symm.inner_map_map, R.symm_apply_apply, EuclideanSpace.inner_single_right]; simp
      rw [this, hΨ, sim_sim' hl, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 := weakGrad_dir h hφ' (R e)
    have a1 := integral_sim (R := R) (z := z) hl V
      fun y => u y * (l * fderiv ℝ (fun y => φ (Ψ y)) y (R e))
    have a2 := integral_sim (R := R) (z := z) hl V fun y => l * (⟪p y, R e⟫ * φ (Ψ y))
    simp only [e1, e2]
    rw [a1, a2, integral_const_mul, ← smul_neg, ← mul_neg, ← h1, ← integral_const_mul]
    congr 2; ext y; ring

theorem tendsto_smul_iso {κ : Measure Plane} {g : ℕ → Plane → Plane}
    (hm : ∀ n, AEStronglyMeasurable (g n) κ)
    (h : Tendsto (fun n => eLpNorm (g n) 2 κ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => l • R.symm (g n x)) 2 κ) atTop (𝓝 0) := by
  have e2 : ∀ n, eLpNorm (fun x => l • R.symm (g n x)) 2 κ ≤ ‖l‖ₑ * eLpNorm (g n) 2 κ := by
    intro n
    have h1 := eLpNorm_const_smul_le (c := l) (f := fun x => R.symm (g n x)) (p := 2) (μ := κ)
    have h2 : eLpNorm (fun x => R.symm (g n x)) 2 κ = eLpNorm (g n) 2 κ :=
      eLpNorm_congr_norm_ae (R.symm.continuous.comp_aestronglyMeasurable (hm n)) (hm n)
        (Eventually.of_forall fun x => R.symm.norm_map _)
    rw [h2] at h1
    exact h1
  have h5 := ENNReal.Tendsto.const_mul (a := ‖l‖ₑ) h (Or.inr enorm_ne_top)
  rw [mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) e2

theorem isH10_sim (hl : 0 < l) {V : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 V u p) : IsH10 {x | sim R z l x ∈ V} (fun x => u (sim R z l x))
      fun x => l • R.symm (p (sim R z l x)) := by
  obtain ⟨φ, h1, h2, h3⟩ := h.approx
  have m1 : ∀ n, MemLp (fun x => φ n x - u x) 2 (volume.restrict V) :=
    fun n => (test_memLp (h1 n)).sub h.memLp
  have m2 : ∀ n, MemLp (fun x => ∇ (φ n) x - p x) 2 (volume.restrict V) :=
    fun n => (test_memLp_grad (h1 n)).sub h.gradMemLp
  have h4 := tendsto_sim (R := R) (z := z) (g := fun n x => φ n x - u x) hl
    (fun n => (m1 n).aestronglyMeasurable) h2
  have h5 := tendsto_sim (R := R) (z := z) (g := fun n x => ∇ (φ n) x - p x) hl
    (fun n => (m2 n).aestronglyMeasurable) h3
  have h6 := tendsto_smul_iso (R := R) (l := l)
    (g := fun n x => ∇ (φ n) (sim R z l x) - p (sim R z l x))
    (fun n => (memLp_sim (R := R) (z := z) hl (m2 n)).aestronglyMeasurable) h5
  refine ⟨isH1_sim hl h.toIsH1, fun n x => φ n (sim R z l x), fun n => isTest_sim hl (h1 n),
    h4, ?_⟩
  refine h6.congr fun n => ?_
  congr 1
  ext1 x
  rw [grad_sim ((h1 n).contDiff.differentiable (by simp)), map_sub, smul_sub]

theorem sol_sim (hR : ∀ x, R (rot x) = rot (R x)) (hl : 0 < l) {m : ℝ} (hm : 0 < m)
    {V : Set Plane} {ν : ℝ} {ψ u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakSolution V ν ψ 0 u p) :
    IsWeakSolution {x | sim R z l x ∈ V} (ν / m) (fun x => m⁻¹ * ψ (sim R z l x)) 0
      (fun x => m / l * u (sim R z l x)) (fun x => m • R.symm (p (sim R z l x))) where
  toIsH1 := by
    have h1 := isH1_sim (R := R) (z := z) hl h.toIsH1
    have h2 := IsH1.lin h1 h1 (m / l) 0
    simp only [zero_smul, add_zero] at h2
    have e : (m / l) • (fun x => l • R.symm (p (sim R z l x))) =
        fun x => m • R.symm (p (sim R z l x)) := by
      ext1 x; rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ _ hl.ne']
    rwa [e] at h2
  eqn w r hw := by
    set Ψ := sim R.symm (-(l⁻¹ • R.symm z)) l⁻¹ with hΨ
    have hw' := isH10_sim (R := R.symm) (z := -(l⁻¹ • R.symm z)) (inv_pos.2 hl) hw
    simp only [mem_ofPred_eq, sim_sim hl, ofPred_mem_eq] at hw'
    have h1 := h.eqn _ _ hw'
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h1 ⊢
    have e1 : ∀ x, ⟪flux (ν / m) (fun x => m⁻¹ * ψ (sim R z l x))
        (fun x => m • R.symm (p (sim R z l x))) x, r x⟫ =
        l * ⟪flux ν ψ p (sim R z l x), l⁻¹ • R.symm.symm (r (Ψ (sim R z l x)))⟫ := by
      intro x
      have hR' : ∀ x, rot (R.symm x) = R.symm (rot x) := fun x => by
        rw [R.eq_symm_apply, hR, R.apply_symm_apply]
      have e2 : flux (ν / m) (fun x => m⁻¹ * ψ (sim R z l x))
          (fun x => m • R.symm (p (sim R z l x))) x = R.symm (flux ν ψ p (sim R z l x)) := by
        simp only [flux, rot_smul, hR', map_add, map_smul, smul_smul]
        congr 2 <;> field_simp
      rw [e2, hΨ, sim_sim' hl, inner_smul_right, mul_inv_cancel_left₀ hl.ne',
        LinearIsometryEquiv.symm_symm, ← R.inner_map_map, R.apply_symm_apply]
    simp only [e1]
    rw [integral_sim hl V fun y => l * ⟪flux ν ψ p y, l⁻¹ • R.symm.symm (r (Ψ y))⟫,
      integral_const_mul, hΨ, h1, mul_zero, smul_zero]

theorem average_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hl : 0 < l)
    (V : Set Plane) (g : Plane → E) :
    ⨍ x in {x | sim R z l x ∈ V}, g (sim R z l x) = ⨍ y in V, g y := by
  have h1 : (volume.restrict V).real univ = l ^ 2 *
      (volume.restrict {x | sim R z l x ∈ V}).real univ := by
    have h2 := congrArg (fun κ : Measure Plane => κ.real univ)
      (map_sim_restrict (R := R) (z := z) hl V)
    simp only [measureReal_ennreal_smul_apply] at h2
    rw [ENNReal.toReal_ofReal (by positivity), map_measureReal_apply
      continuous_sim.measurable MeasurableSet.univ, preimage_univ] at h2
    rw [h2]; field_simp
  rw [average_eq, average_eq, h1, integral_sim hl, smul_smul, mul_inv, mul_comm]

theorem values_sim (hR : ∀ x, R (rot x) = rot (R x)) (hl : 0 < l) {m : ℝ} (hm : 0 < m)
    {V : Set Plane} {ν : ℝ} {ψ : Plane → ℝ} (e : Plane) :
    m • responseValues V ν ψ (R e) ⊆
      responseValues {x | sim R z l x ∈ V} (ν / m) (fun x => m⁻¹ * ψ (sim R z l x)) e := by
  rintro _ ⟨_, ⟨u, p, hu, rfl⟩, rfl⟩
  refine ⟨_, _, sol_sim hR hl hm hu, ?_⟩
  have a1 := average_sim (R := R) (z := z) hl V fun y => m • R.symm (p y)
  have a2 := average_sim (R := R) (z := z) hl V fun y => ‖m • R.symm (p y)‖ ^ 2
  have a3 : ∀ y, ‖m • R.symm (p y)‖ ^ 2 = m ^ 2 * ‖p y‖ ^ 2 := fun y => by
    rw [norm_smul, R.symm.norm_map, mul_pow, Real.norm_eq_abs, sq_abs]
  have a4 : ⨍ y in V, m • R.symm (p y) = m • R.symm (⨍ y in V, p y) := by
    rw [average_eq, average_eq, integral_smul, map_smul, smul_comm]
    congr 2
    exact R.symm.toContinuousLinearEquiv.integral_comp_comm p
  rw [a1, a2, a4]
  simp only [a3, smul_eq_mul]
  rw [average_const_mul, inner_smul_right, ← R.inner_map_map e, R.apply_symm_apply]
  field_simp

/-- The change of variables for the quadratic form. -/
theorem form_sim (hR : ∀ x, R (rot x) = rot (R x)) (hl : 0 < l) {m : ℝ} (hm : 0 < m)
    {V : Set Plane} {ν : ℝ} {ψ : Plane → ℝ} (e : Plane) :
    responseForm {x | sim R z l x ∈ V} (ν / m) (fun x => m⁻¹ * ψ (sim R z l x)) e =
      m * responseForm V ν ψ (R e) := by
  have h2 : ∀ x, R.symm (rot x) = rot (R.symm x) := fun x => by
    rw [R.symm_apply_eq, hR, R.apply_symm_apply]
  have h3 := values_sim (R := R.symm) (z := -(l⁻¹ • R.symm z)) h2 (inv_pos.2 hl) (inv_pos.2 hm)
    (V := {x | sim R z l x ∈ V}) (ν := ν / m) (ψ := fun x => m⁻¹ * ψ (sim R z l x)) (R e)
  simp only [mem_ofPred_eq, sim_sim hl, ofPred_mem_eq, inv_inv, mul_inv_cancel_left₀ hm.ne',
    R.symm_apply_apply, div_inv_eq_mul, div_mul_cancel₀ _ hm.ne'] at h3
  have h4 : responseValues {x | sim R z l x ∈ V} (ν / m) (fun x => m⁻¹ * ψ (sim R z l x)) e =
      m • responseValues V ν ψ (R e) := by
    refine Subset.antisymm ?_ (values_sim hR hl hm e)
    rwa [Set.smul_set_subset_iff₀ (inv_ne_zero hm.ne'), inv_inv] at h3
  rw [responseForm, h4, Real.sSup_smul_of_nonneg hm.le]; rfl

/-- The rotation `J` as a linear isometry. -/
@[expose] noncomputable def rotIso : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := rot
  invFun := fun x => -rot x
  map_add' := rot_add
  map_smul' := rot_smul
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' := norm_rot

theorem rotIso_apply (x : Plane) : rotIso x = rot x := rfl

end InverseAsm

/-- Lemma 5.3, scaling for one stream. -/
theorem InverseScaling.proof_of (hC : ConstantInvariance.Stmt) : InverseScaling.Stmt := by
  intro z l ν m hl hν hm ψ hψ
  rw [← hC z l ν hl hν ψ hψ (-ψ z)]
  have hU : {x | sim (.refl ℝ Plane) z l x ∈ openSquare z l} = openSquare 0 1 := by
    ext x
    refine forall_congr' fun i => ?_
    simp only [sim, LinearIsometryEquiv.coe_refl, id, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, add_sub_cancel_left, sub_zero, abs_mul, abs_of_pos hl]
    rw [← mul_lt_mul_iff_right₀ hl (b := |x i|), mul_one_div]
  have key : ∀ e, responseForm (openSquare 0 1) (ν / m)
      (fun x => m⁻¹ * (ψ (z + l • x) - ψ z)) e =
        m * responseForm (openSquare z l) ν (fun x => ψ x + -ψ z) e := fun e => by
    have := form_sim (R := .refl ℝ Plane) (z := z) (fun _ => rfl) hl hm (V := openSquare z l)
      (ν := ν) (ψ := fun x => ψ x + -ψ z) e
    rw [hU] at this
    exact this
  ext i j
  simp only [coarseInv, Matrix.smul_apply, smul_eq_mul, key]
  field_simp

/-- Lemma 5.3, rotation for one stream. -/
theorem InverseRotation.proof_of (hF : CoarseInvForm.Stmt) : InverseRotation.Stmt := by
  intro l ν hl hν ψ hψ C
  obtain ⟨h1, h2, -⟩ := hF 0 l hl ν hν ψ (memLp_top_of_continuousOn hψ)
  have hs : C 0 1 = C 1 0 := by simpa using h2.isHermitian.apply 1 0
  have hU : {x | sim rotIso 0 1 x ∈ openSquare 0 l} = openSquare 0 l := by
    ext x
    simp only [sim, rotIso_apply, zero_add, one_smul, openSquare, mem_ofPred_eq, PiLp.zero_apply,
      sub_zero, Fin.forall_fin_two, rot_zero', rot_one', abs_neg]
    exact and_comm
  have key : ∀ e, responseForm (openSquare 0 l) ν (fun x => ψ (rot x)) e =
      (rot e).ofLp ⬝ᵥ C.mulVec (rot e).ofLp := fun e => by
    have := form_sim (R := rotIso) (z := 0) (fun _ => rfl) one_pos one_pos (V := openSquare 0 l)
      (ν := ν) (ψ := ψ) e
    rw [hU] at this
    rw [h1]
    simpa [sim, rotIso_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coarseInv, key, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs] <;> ring

end PlanarASD
