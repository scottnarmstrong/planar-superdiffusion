module

public import PlanarASD.Statements.Background.PDE.Regularity
public import PlanarASD.Proofs.PDE.Smooth.Bootstrap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Proof of `InteriorSmooth.Stmt`: weak solutions with a smooth stream are smooth in the interior
(proof of Proposition 9.2).

Route taken: the Fourier transform of a cut-off solution (`Smooth/Bootstrap.lean`), not difference
quotients in `H²`. Here the weak equation is rewritten as
`∫ u (ν Δφ - ∂₁ψ ∂₀φ + ∂₀ψ ∂₁φ) = 0`, which does not involve the gradient of `u`, and the local
smooth versions are glued. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD.Smoothness

private theorem gradient_apply (φ : Plane → ℝ) (x : Plane) (i : Fin 2) :
    ∇ φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪∇ φ x, EuclideanSpace.single i 1⟫ = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, EuclideanSpace.inner_single_right]
  simp

private theorem isTest_partial {U : Set Plane} (i : Fin 2) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IsTest U fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  ⟨(hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply
      contDiff_const,
    hφ.compact.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hφ.support⟩

private theorem continuous_partial {φ : Plane → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    (hn : n ≠ 0) (i : Fin 2) :
    Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  (hφ.continuous_fderiv hn).clm_apply continuous_const

/-- A test function belongs to `H¹₀` with its gradient. -/
private theorem isH10_of_isTest {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IsH10 U φ (∇ φ) := by
  have hcont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hφ.contDiff.continuous_fderiv (by simp))
  have hsupp : HasCompactSupport (∇ φ) := by
    have : ∇ φ = (InnerProductSpace.toDual ℝ Plane).symm ∘ fderiv ℝ φ := rfl
    rw [this]
    exact (hφ.compact.fderiv ℝ).comp_left (map_zero _)
  refine ⟨⟨(hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact).restrict U,
    (hcont.memLp_of_hasCompactSupport hsupp).restrict U, fun χ hχ i => ?_⟩,
    fun _ => φ, fun _ => hφ, by simp, by simp⟩
  have hφd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
  have hχd : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have z1 : ∀ x ∉ U, φ x * fderiv ℝ χ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h), zero_mul]
  have z2 : ∀ x ∉ U, ∇ φ x i * χ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχ.support h), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  simp only [gradient_apply]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ (fun x _ => hφd x)
    (fun x _ => hχd x)
  · exact ((continuous_partial hφ.contDiff (by simp) i).mul
      hχ.contDiff.continuous).integrable_of_hasCompactSupport hχ.compact.mul_left
  · exact (hφ.contDiff.continuous.mul
      (continuous_partial hχ.contDiff (by simp) i)).integrable_of_hasCompactSupport
        hφ.compact.mul_right
  · exact (hφ.contDiff.continuous.mul
      hχ.contDiff.continuous).integrable_of_hasCompactSupport hφ.compact.mul_right

private theorem locallyIntegrableOn_of_isH1 {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH1 U u p) : LocallyIntegrableOn u U := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc => ?_
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  exact (hu.memLp.mono_measure (Measure.restrict_mono hK le_rfl)).integrable one_le_two

/-- The weak equation in the form that does not involve the gradient of `u`. -/
private theorem veryWeak_of_isWeakSolution {U : Set Plane} {ν : ℝ} {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsWeakSolution U ν ψ 0 u p) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x, u x *
      (ν * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 0 1)) x
              (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 1 1)) x
              (EuclideanSpace.single 1 1)) +
        -(fderiv ℝ ψ x (EuclideanSpace.single 1 1)) *
          fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        fderiv ℝ ψ x (EuclideanSpace.single 0 1) *
          fderiv ℝ φ x (EuclideanSpace.single 1 1)) = 0 := by
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with edef
  set d : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ φ x (e i) with ddef
  set dψ : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ ψ x (e i) with dψdef
  set dd : Fin 2 → Fin 2 → Plane → ℝ := fun i j x => fderiv ℝ (d j) x (e i) with dddef
  change ∫ x, u x * (ν * (dd 0 0 x + dd 1 1 x) + -(dψ 1 x) * d 0 x + dψ 0 x * d 1 x) = 0
  have hd : ∀ i, IsTest U (d i) := fun i => isTest_partial i hφ
  have hψd : ∀ i, Continuous (dψ i) := fun i => continuous_partial hψ (by simp) i
  have hψsm : ∀ i, IsTest U fun x => ψ x * d i x := fun i =>
    ⟨hψ.mul (hd i).contDiff, (hd i).compact.mul_left,
      (tsupport_mul_subset_right).trans (hd i).support⟩
  have hdd : ∀ i j, Continuous (dd i j) := fun i j => continuous_partial (hd j).contDiff (by simp) i
  -- symmetry of the second derivative
  have hsymm : ∀ x, dd 0 1 x = dd 1 0 x := by
    intro x
    have h2 : ContDiffAt ℝ 2 φ x :=
      hφ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hs := h2.isSymmSndFDerivAt (by simp)
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    have key : ∀ i j, dd i j x = fderiv ℝ (fderiv ℝ φ) x (e i) (e j) := by
      intro i j
      have : d j = fun y => fderiv ℝ φ y (e j) := rfl
      simp only [dddef, this]
      rw [fderiv_clm_apply hdf (differentiableAt_const _)]
      simp
    rw [key, key]
    exact hs _ _
  -- the weak gradient tested with derivatives of `φ`
  have hmem : ∀ {g : Plane → ℝ}, Continuous g → HasCompactSupport g → tsupport g ⊆ U →
      Integrable (fun x => u x * g x) (volume.restrict U) := by
    intro g hg hc _
    exact hu.memLp.integrable_mul ((hg.memLp_of_hasCompactSupport (p := 2) hc).restrict U)
  have hpint : ∀ (i : Fin 2) {g : Plane → ℝ}, Continuous g → HasCompactSupport g →
      Integrable (fun x => p x i * g x) (volume.restrict U) := by
    intro i g hg hc
    have hpi : MemLp (fun x => p x i) 2 (volume.restrict U) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu.gradMemLp
    exact hpi.integrable_mul ((hg.memLp_of_hasCompactSupport (p := 2) hc).restrict U)
  have A : ∀ i, ∫ x in U, u x * dd i i x = -∫ x in U, p x i * d i x := fun i =>
    hu.weakGrad _ (hd i) i
  have B : ∀ i j, ∫ x in U, u x * (dψ i x * d j x + ψ x * dd i j x) =
      -∫ x in U, p x i * (ψ x * d j x) := by
    intro i j
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
      (hu.weakGrad _ (hψsm j) i)
    have h1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (d j) x := (hd j).contDiff.differentiable (by simp) x
    have : fderiv ℝ (fun y => ψ y * d j y) x (e i) = dψ i x * d j x + ψ x * dd i j x := by
      rw [fderiv_fun_mul h1 h2]
      simp only [add_apply, smul_apply, smul_eq_mul, dψdef, dddef]
      ring
    exact congrArg (u x * ·) this.symm
  -- the equation tested with `φ`
  have hE := hu.eqn φ (∇ φ) (isH10_of_isTest hφ)
  simp only [Pi.zero_apply, zero_mul, integral_zero] at hE
  have hflux : ∀ x, ⟪flux ν ψ p x, ∇ φ x⟫ =
      ν * (p x 0 * d 0 x) + ν * (p x 1 * d 1 x) + p x 0 * (ψ x * d 1 x) -
        p x 1 * (ψ x * d 0 x) := by
    intro x
    simp only [flux, rot, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, gradient_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ddef, edef]
    ring
  have i0 := (hpint 0 (hd 0).contDiff.continuous (hd 0).compact).const_mul ν
  have i1 := (hpint 1 (hd 1).contDiff.continuous (hd 1).compact).const_mul ν
  have i2 := hpint 0 (hψsm 1).contDiff.continuous (hψsm 1).compact
  have i3 := hpint 1 (hψsm 0).contDiff.continuous (hψsm 0).compact
  rw [integral_congr_ae (Eventually.of_forall hflux), integral_sub ((i0.fun_add i1).fun_add i2) i3,
    integral_add (i0.fun_add i1) i2, integral_add i0 i1, integral_const_mul,
    integral_const_mul] at hE
  -- assemble
  have j : ∀ i, Integrable (fun x => u x * dd i i x) (volume.restrict U) := by
    intro i
    exact hmem (hdd i i) ((hd i).compact.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans (hd i).support)
  have k : ∀ i j, Integrable (fun x => u x * (dψ i x * d j x + ψ x * dd i j x))
      (volume.restrict U) := by
    intro i j
    refine hmem (((hψd i).mul (hd j).contDiff.continuous).add (hψ.continuous.mul (hdd i j)))
      ?_ ((tsupport_add _ _).trans (union_subset
        ((tsupport_mul_subset_right).trans (hd j).support)
        ((tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset ℝ _).trans
          (hd j).support))))
    exact ((hd j).compact.mul_left).add (((hd j).compact.fderiv_apply ℝ _).mul_left)
  have hzero : ∀ x ∉ U, u x * (ν * (dd 0 0 x + dd 1 1 x) + -(dψ 1 x) * d 0 x +
      dψ 0 x * d 1 x) = 0 := by
    intro x hx
    have z1 : ∀ i, d i x = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport fun h => hx ((hd i).support h)
    have z2 : ∀ i j, dd i j x = 0 := fun i j =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hx ((tsupport_fderiv_apply_subset ℝ _).trans (hd j).support h)
    simp [z1, z2]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hsum : ∀ x, u x * (ν * (dd 0 0 x + dd 1 1 x) + -(dψ 1 x) * d 0 x + dψ 0 x * d 1 x) =
      ν * (u x * dd 0 0 x) + ν * (u x * dd 1 1 x) +
        u x * (dψ 0 x * d 1 x + ψ x * dd 0 1 x) - u x * (dψ 1 x * d 0 x + ψ x * dd 1 0 x) := by
    intro x
    rw [hsymm x]
    ring
  rw [integral_congr_ae (Eventually.of_forall hsum),
    integral_sub ((((j 0).const_mul ν).fun_add ((j 1).const_mul ν)).fun_add (k 0 1)) (k 1 0),
    integral_add (((j 0).const_mul ν).fun_add ((j 1).const_mul ν)) (k 0 1),
    integral_add ((j 0).const_mul ν) ((j 1).const_mul ν), integral_const_mul, integral_const_mul,
    A 0, A 1, B 0 1, B 1 0]
  linear_combination -hE

/-- Local smooth versions of a function give one smooth version. -/
private theorem exists_contDiffOn_of_local {U : Set Plane} {u : Plane → ℝ}
    (h : ∀ x ∈ U, ∃ s : Set Plane, IsOpen s ∧ x ∈ s ∧ s ⊆ U ∧
      ∃ w : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w =ᵐ[volume.restrict s] u) :
    ∃ v : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ v =ᵐ[volume.restrict U] u := by
  classical
  choose s hs hxs hsU w hw hwu using h
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U => s x.1 x.2)
    fun x => hs _ _
  have hcover : U ⊆ ⋃ x ∈ T, s x.1 x.2 := by
    rw [hTU]
    exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxs x hx⟩
  set v : Plane → ℝ := fun y =>
    if h : ∃ x : U, x ∈ T ∧ y ∈ s x.1 x.2 then w h.choose.1 h.choose.2 y else 0 with hv
  have hvw : ∀ x : U, x ∈ T → EqOn v (w x.1 x.2) (s x.1 x.2) := by
    intro x hxT y hy
    have hex : ∃ x : U, x ∈ T ∧ y ∈ s x.1 x.2 := ⟨x, hxT, hy⟩
    simp only [hv, dite_eq_left hex]
    set x' := hex.choose with hx'
    have hy' : y ∈ s x'.1 x'.2 := hex.choose_spec.2
    have hae : w x'.1 x'.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] w x.1 x.2 := by
      have h1 : w x'.1 x'.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hwu x'.1 x'.2)
      have h2 : w x.1 x.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hwu x.1 x.2)
      exact h1.trans h2.symm
    exact Measure.eqOn_open_of_ae_eq hae ((hs _ _).inter (hs _ _))
      (hw _ _).continuous.continuousOn (hw _ _).continuous.continuousOn ⟨hy', hy⟩
  refine ⟨v, fun y hy => ?_, ?_⟩
  · obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp (hcover hy)
    refine ((hw x.1 x.2).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact eventually_of_mem ((hs _ _).mem_nhds hyx) (hvw x hxT)
  · refine ae_restrict_of_ae_restrict_of_subset hcover ?_
    refine (ae_restrict_biUnion_iff _ hT _).mpr fun x hxT => ?_
    filter_upwards [hwu x.1 x.2, ae_restrict_mem (hs x.1 x.2).measurableSet] with y h1 h2
    rw [hvw x hxT h2, h1]

end PlanarASD.Smoothness

namespace PlanarASD

open PlanarASD.Smoothness

/-- Interior smoothness for a smooth stream (proof of Proposition 9.2). The proof takes the Fourier
transform of cut-off solutions; see the module docstring. -/
theorem InteriorSmooth.proof : InteriorSmooth.Stmt := by
  intro U hU ν hν ψ hψ _ u p hu
  refine exists_contDiffOn_of_local fun x hx => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  set χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ with hχ
  have htest : IsTest U χ :=
    ⟨χ.contDiff, χ.hasCompactSupport, by rw [χ.tsupport_eq]; exact hrU⟩
  have hdψ : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
      fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1) := fun i =>
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  obtain ⟨w, hw, hwu⟩ := exists_contDiff_cutoff hν (hdψ 1).neg (hdψ 0)
    (locallyIntegrableOn_of_isH1 hU hu.toIsH1)
    (fun φ hφ => veryWeak_of_isWeakSolution hψ hu hφ) htest
  refine ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hrU, w, hw, ?_⟩
  filter_upwards [ae_restrict_of_ae hwu, ae_restrict_mem measurableSet_ball] with y h1 h2
  rw [h1, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall h2), one_mul]

end PlanarASD
