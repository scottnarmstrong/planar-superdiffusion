module

public import PlanarASD.Defs.Evolution
public import PlanarASD.Proofs.PDE.Spaces.Local
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! # `L²(U)`, `H¹₀(U)` and the form of the equation

Tool for §12.1. `H¹₀(U)` is a closed subspace `V U` of `L²(U) × L²(U; ℝ²)`; `skew` is the
multiplication by `ψJ`, and `form ν hs p q = ∫ (νI + ψJ)p · q` is the form of the generator. The
structure `Setting` collects what the semigroup needs: a bounded stream, Poincaré's inequality and
the solvability of `λu - 𝓛_ν u = f`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.SquareSemi

/-- `L²(U)`. -/
abbrev HU (U : Set Plane) : Type := Lp ℝ 2 (volume.restrict U)

/-- `L²(U; ℝ²)`. -/
abbrev KU (U : Set Plane) : Type := Lp Plane 2 (volume.restrict U)

/-- `H¹₀(U)`, as the space of the pairs `(u, ∇u)`. -/
@[expose] noncomputable def V (U : Set Plane) : Submodule ℝ (HU U × KU U) where
  carrier := {x | IsH10 U x.1 x.2}
  add_mem' {x y} hx hy := (IsH10.add hx hy).congr_ae
    (Lp.coeFn_add x.1 y.1).symm (Lp.coeFn_add x.2 y.2).symm
  zero_mem' := IsH10.zero.congr_ae (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  smul_mem' c x hx := (IsH10.const_smul hx c).congr_ae
    (Lp.coeFn_smul c x.1).symm (Lp.coeFn_smul c x.2).symm

variable {U : Set Plane}

theorem mem_V {x : HU U × KU U} : x ∈ V U ↔ IsH10 U x.1 x.2 := Iff.rfl

theorem isClosed_V : IsClosed (V U : Set (HU U × KU U)) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  refine IsH10.of_tendsto hx (Lp.memLp _) (Lp.memLp _) ?_ ?_
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hy.fst_nhds
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hy.snd_nhds

instance : CompleteSpace (V U) := isClosed_V.completeSpace_coe

/-- The element of `V U` given by a function of `H¹₀(U)`. -/
theorem mk_mem_V {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    (h.memLp.toLp u, h.gradMemLp.toLp p) ∈ V U :=
  h.congr_ae h.memLp.coeFn_toLp.symm h.gradMemLp.coeFn_toLp.symm

/-- The class of a test function. -/
noncomputable def testFun {φ : Plane → ℝ} (hφ : IsTest U φ) : HU U :=
  (hφ.isH10).memLp.toLp φ

/-- The class of the gradient of a test function. -/
noncomputable def testGrad {φ : Plane → ℝ} (hφ : IsTest U φ) : KU U :=
  (hφ.isH10).gradMemLp.toLp (∇ φ)

theorem coeFn_testFun {φ : Plane → ℝ} (hφ : IsTest U φ) :
    testFun hφ =ᵐ[volume.restrict U] φ :=
  MemLp.coeFn_toLp _

theorem coeFn_testGrad {φ : Plane → ℝ} (hφ : IsTest U φ) :
    testGrad hφ =ᵐ[volume.restrict U] ∇ φ :=
  MemLp.coeFn_toLp _

theorem test_mem_V {φ : Plane → ℝ} (hφ : IsTest U φ) : (testFun hφ, testGrad hφ) ∈ V U :=
  mk_mem_V hφ.isH10

/-- A closed property of the test pairs holds on `H¹₀(U)`. -/
theorem V_induction {P : HU U × KU U → Prop} (hP : IsClosed {x | P x})
    (h : ∀ (φ : Plane → ℝ) (hφ : IsTest U φ), P (testFun hφ, testGrad hφ))
    {x : HU U × KU U} (hx : x ∈ V U) : P x := by
  obtain ⟨φ, hφ, h1, h2⟩ := (mem_V.1 hx).approx
  have t1 : Tendsto (fun n => testFun (hφ n)) atTop (𝓝 x.1) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h1.congr fun n => eLpNorm_congr_ae ?_)
    filter_upwards [coeFn_testFun (hφ n)] with a ha
    simp [ha]
  have t2 : Tendsto (fun n => testGrad (hφ n)) atTop (𝓝 x.2) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h2.congr fun n => eLpNorm_congr_ae ?_)
    filter_upwards [coeFn_testGrad (hφ n)] with a ha
    simp [ha]
  exact hP.mem_of_tendsto (t1.prodMk_nhds t2) (Eventually.of_forall fun n => h _ (hφ n))

/-- The scalar product of `L²(U)` as an integral. -/
theorem inner_HU {a b : HU U} {f g : Plane → ℝ} (ha : a =ᵐ[volume.restrict U] f)
    (hb : b =ᵐ[volume.restrict U] g) : ⟪a, b⟫ = ∫ x in U, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  simp [h1, h2, mul_comm]

theorem inner_KU {a b : KU U} {f g : Plane → Plane} (ha : a =ᵐ[volume.restrict U] f)
    (hb : b =ᵐ[volume.restrict U] g) : ⟪a, b⟫ = ∫ x in U, ⟪f x, g x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]

/-- Test functions separate the points of `L²(U)`. -/
theorem eq_zero_of_inner_test (hU : IsOpen U) {g : HU U}
    (h : ∀ (φ : Plane → ℝ) (hφ : IsTest U φ), ⟪g, testFun hφ⟫ = 0) : g = 0 := by
  have hloc : LocallyIntegrableOn (g : Plane → ℝ) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp g).locallyIntegrable one_le_two)
  have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hs => by
    have ht : IsTest U φ := ⟨hφ, hc, hs⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      rw [ht.eq_zero_of_notMem hx, zero_smul]]
    rw [← h φ ht, real_inner_comm, inner_HU (coeFn_testFun ht) (ae_eq_refl _)]
    simp only [smul_eq_mul]
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [(ae_restrict_iff' hU.measurableSet).2 h0] with x hx
  exact hx

/-! ## The matrix `ψJ` -/

theorem inner_rot_swap (a b : Plane) : ⟪rot a, b⟫ = -⟪rot b, a⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, rot]; ring

theorem norm_rot_eq (a : Plane) : ‖rot a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [rot, Fin.sum_univ_two, add_comm]

theorem rot_add (a b : Plane) : rot (a + b) = rot a + rot b := by
  ext i; fin_cases i <;> simp [rot, add_comm]

theorem rot_const_smul (c : ℝ) (a : Plane) : rot (c • a) = c • rot a := by
  ext i; fin_cases i <;> simp [rot]

theorem continuous_rot' : Continuous rot := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- A stream bounded by `M` in `U`. -/
structure Stream (U : Set Plane) (ψ : Plane → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  meas : AEStronglyMeasurable ψ (volume.restrict U)
  bound : ∀ᵐ x ∂(volume.restrict U), |ψ x| ≤ M

variable {ν M : ℝ} {ψ : Plane → ℝ}

theorem Stream.neg (hs : Stream U ψ M) : Stream U (fun x => -ψ x) M :=
  ⟨hs.nonneg, hs.meas.neg, hs.bound.mono fun x hx => by rwa [abs_neg]⟩

theorem Stream.norm_le (hs : Stream U ψ M) (p : KU U) :
    ∀ᵐ x ∂(volume.restrict U), ‖ψ x • rot (p x)‖ ≤ M * ‖p x‖ := by
  filter_upwards [hs.bound] with x hx
  rw [norm_smul, norm_rot_eq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem Stream.memLp (hs : Stream U ψ M) (p : KU U) :
    MemLp (fun x => ψ x • rot (p x)) 2 (volume.restrict U) :=
  (Lp.memLp p).of_le_mul (hs.meas.smul (continuous_rot'.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable p))) (hs.norm_le p)

/-- Multiplication by `ψJ` in `L²(U; ℝ²)`. -/
noncomputable def skew (hs : Stream U ψ M) : KU U →L[ℝ] KU U :=
  LinearMap.mkContinuous
    { toFun := fun p => (hs.memLp p).toLp _
      map_add' := fun p q => by
        refine Lp.ext ?_
        filter_upwards [(hs.memLp (p + q)).coeFn_toLp, (hs.memLp p).coeFn_toLp,
          (hs.memLp q).coeFn_toLp, Lp.coeFn_add p q,
          Lp.coeFn_add ((hs.memLp p).toLp _) ((hs.memLp q).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, rot_add, smul_add]
      map_smul' := fun c p => by
        refine Lp.ext ?_
        filter_upwards [(hs.memLp (c • p)).coeFn_toLp, (hs.memLp p).coeFn_toLp,
          Lp.coeFn_smul c p, Lp.coeFn_smul c ((hs.memLp p).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, rot_const_smul,
          smul_comm] }
    M fun p => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(hs.memLp p).coeFn_toLp, hs.norm_le p] with x h1 h2
      change ‖(hs.memLp p).toLp _ x‖ ≤ _
      rwa [h1]

theorem coeFn_skew (hs : Stream U ψ M) (p : KU U) :
    skew hs p =ᵐ[volume.restrict U] fun x => ψ x • rot (p x) :=
  (hs.memLp p).coeFn_toLp

theorem norm_skew_le (hs : Stream U ψ M) (p : KU U) : ‖skew hs p‖ ≤ M * ‖p‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_skew hs p, hs.norm_le p] with x h1 h2
  rwa [h1]

theorem inner_skew_swap (hs : Stream U ψ M) (p q : KU U) :
    ⟪skew hs p, q⟫ = -⟪skew hs q, p⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_skew hs p, coeFn_skew hs q] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_left, inner_rot_swap, mul_neg]

theorem inner_skew_self (hs : Stream U ψ M) (p : KU U) : ⟪skew hs p, p⟫ = 0 := by
  have := inner_skew_swap hs p p
  linarith

/-- The form `∫ (νI + ψJ)p · q`. -/
@[expose] noncomputable def form (ν : ℝ) (hs : Stream U ψ M) (p q : KU U) : ℝ :=
  ν * ⟪p, q⟫ + ⟪skew hs p, q⟫

theorem form_self (hs : Stream U ψ M) (p : KU U) : form ν hs p p = ν * ‖p‖ ^ 2 := by
  rw [form, inner_skew_self, add_zero, real_inner_self_eq_norm_sq]

theorem form_add_left (hs : Stream U ψ M) (p p' q : KU U) :
    form ν hs (p + p') q = form ν hs p q + form ν hs p' q := by
  simp only [form, map_add, inner_add_left]; ring

theorem form_smul_left (hs : Stream U ψ M) (c : ℝ) (p q : KU U) :
    form ν hs (c • p) q = c * form ν hs p q := by
  simp only [form, map_smul, real_inner_smul_left]; ring

theorem form_sub_left (hs : Stream U ψ M) (p p' q : KU U) :
    form ν hs (p - p') q = form ν hs p q - form ν hs p' q := by
  simp only [form, map_sub, inner_sub_left]; ring

theorem form_zero_left (hs : Stream U ψ M) (q : KU U) : form ν hs 0 q = 0 := by
  simp only [form, map_zero, inner_zero_left, mul_zero, add_zero]

/-- The form as a linear functional of its first argument. -/
noncomputable def formL (ν : ℝ) (hs : Stream U ψ M) (q : KU U) : KU U →L[ℝ] ℝ :=
  ν • (innerSL ℝ q) + (innerSL ℝ q).comp (skew hs)

theorem formL_apply (hs : Stream U ψ M) (p q : KU U) : formL ν hs q p = form ν hs p q := by
  change ν * ⟪q, p⟫ + ⟪q, skew hs p⟫ = _
  rw [form, real_inner_comm p q, real_inner_comm (skew hs p) q]

theorem continuous_form_right (hs : Stream U ψ M) (p : KU U) :
    Continuous fun q => form ν hs p q :=
  ((continuous_const.inner continuous_id).const_mul ν).add (continuous_const.inner continuous_id)

/-- The form as an integral of the flux. -/
theorem integral_flux (hs : Stream U ψ M) {a b : KU U} {p q : Plane → Plane}
    (ha : a =ᵐ[volume.restrict U] p) (hb : b =ᵐ[volume.restrict U] q) :
    ∫ x in U, ⟪flux ν ψ p x, q x⟫ = form ν hs a b := by
  have e : form ν hs a b = ⟪ν • a + skew hs a, b⟫ := by
    rw [inner_add_left, real_inner_smul_left, form]
  rw [e]
  refine (inner_KU ?_ hb).symm
  filter_upwards [Lp.coeFn_add (ν • a) (skew hs a), Lp.coeFn_smul ν a, coeFn_skew hs a, ha]
    with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, flux]

/-! ## The setting -/

/-- What the semigroup of `U` needs. -/
structure Setting (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (M : ℝ) : Prop where
  pos : 0 < ν
  isOpen : IsOpen U
  stream : Stream U ψ M
  poincare : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ V U, ‖x.1‖ ≤ C * ‖x.2‖
  solve : ∀ lam : ℝ, 0 < lam → ∀ f : HU U, ∃ x ∈ V U, ∀ y ∈ V U,
    lam * ⟪x.1, y.1⟫ + form ν stream x.2 y.2 = ⟪f, y.1⟫

/-- An equation that holds for the test pairs holds on `H¹₀(U)`. -/
theorem eqn_of_test (hs : Stream U ψ M) {lam : ℝ} {a f : HU U} {p : KU U}
    (h : ∀ (φ : Plane → ℝ) (hφ : IsTest U φ),
      lam * ⟪a, testFun hφ⟫ + form ν hs p (testGrad hφ) = ⟪f, testFun hφ⟫)
    {y : HU U × KU U} (hy : y ∈ V U) :
    lam * ⟪a, y.1⟫ + form ν hs p y.2 = ⟪f, y.1⟫ :=
  V_induction (P := fun y => lam * ⟪a, y.1⟫ + form ν hs p y.2 = ⟪f, y.1⟫)
    (isClosed_eq (((continuous_const.inner continuous_fst).const_mul lam).add
      ((continuous_form_right hs p).comp continuous_snd))
      (continuous_const.inner continuous_fst)) h hy

end PlanarASD.SquareSemi
