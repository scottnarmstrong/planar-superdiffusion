module

public import PlanarASD.Proofs.Contours.Lines.Increment
public import PlanarASD.Proofs.PDE.Spaces.Basic
public import PlanarASD.Statements.Background.PDE.Regularity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A weak solution which is smooth solves the equation in the classical sense, and the field
`ψ ∇ u - ν J ∇ u` is then curl free; proof of Proposition 9.2. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace ContDiff

namespace PlanarASD.CurveLines

/-- The `i`-th partial derivative. -/
@[expose] noncomputable def part (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

lemma grad_apply (u : Plane → ℝ) (x : Plane) (i : Fin 2) : ∇ u x i = part i u x :=
  (fderiv_apply_single u x i).symm

lemma contDiffOn_part {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} {m n : ℕ}
    (hf : ContDiffOn ℝ n f U) (h : m + 1 ≤ n) (i : Fin 2) : ContDiffOn ℝ m (part i f) U := by
  have h1 : ContDiffOn ℝ m (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by exact_mod_cast h)
  exact h1.clm_apply contDiffOn_const

lemma continuous_mul_of_support {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℝ}
    (hf : ContinuousOn f U) (hg : Continuous g) (hs : tsupport g ⊆ U) :
    Continuous fun x => f x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport g
  · exact (hf.continuousAt (hU.mem_nhds (hs hx))).mul hg.continuousAt
  · have h0 : (fun x => f x * g x) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
    exact (continuousAt_congr h0).2 continuousAt_const

/-- Integration by parts against a test function, for a function which is `C¹` in `U` only. -/
lemma integral_mul_part {U : Set Plane} (hU : IsOpen U) {G φ : Plane → ℝ}
    (hG : ContDiffOn ℝ 1 G U) (hφ : IsTest U φ) (i : Fin 2) :
    ∫ x, G x * part i φ x = -∫ x, part i G x * φ x := by
  have hGc : ContinuousOn G U := hG.continuousOn
  have hGd : ContinuousOn (part i G) U :=
    (contDiffOn_part hU (m := 0) (n := 1) hG le_rfl i).continuousOn
  have φc : Continuous φ := hφ.contDiff.continuous
  have dφc : Continuous (part i φ) :=
    (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have ds : tsupport (part i φ) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφ.support
  have dc : HasCompactSupport (part i φ) := hφ.compact.fderiv_apply ℝ _
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.single i (1 : ℝ)) ?_ ?_ ?_ (fun x hx => ?_)
    (fun x _ => hφ.contDiff.differentiable (by simp) x)
  · exact (continuous_mul_of_support hU hGd φc hφ.support).integrable_of_hasCompactSupport
      hφ.compact.mul_left
  · exact (continuous_mul_of_support hU hGc dφc ds).integrable_of_hasCompactSupport dc.mul_left
  · exact (continuous_mul_of_support hU hGc φc hφ.support).integrable_of_hasCompactSupport
      hφ.compact.mul_left
  · exact (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hφ.support hx))

/-- A continuous function which integrates to zero against all test functions vanishes. -/
lemma eq_zero_of_integral_test {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContinuousOn f U) (h : ∀ φ, IsTest U φ → ∫ x, f x * φ x = 0) : ∀ x ∈ U, f x = 0 := by
  have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrableOn hU.measurableSet (μ := volume)) fun g hg hgc hgs => by
      simpa [mul_comm] using h g ⟨hg, hgc, hgs⟩
  have h1 : f =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' hU.measurableSet).2 h0
  exact Measure.eqOn_open_of_ae_eq h1 hU hf continuousOn_const

/-- The weak gradient of a smooth function in `H¹` is its gradient. -/
lemma grad_ae_eq {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1 U u p) (hs : ContDiffOn ℝ 2 u U) : p =ᵐ[volume.restrict U] ∇ u := by
  have H : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict U, p x i = part i u x := by
    intro i
    have dc : ContinuousOn (part i u) U :=
      (contDiffOn_part hU (m := 1) (n := 2) hs le_rfl i).continuousOn
    have pi : MemLp (fun x => p x i) 2 (volume.restrict U) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu.gradMemLp
    have loc : LocallyIntegrableOn (fun x => p x i - part i u x) U volume := by
      refine LocallyIntegrableOn.sub ?_ (dc.locallyIntegrableOn hU.measurableSet)
      exact locallyIntegrableOn_of_locallyIntegrable_restrict (pi.locallyIntegrable one_le_two)
    have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc fun g hg hgc hgs => by
      have hgt : IsTest U g := ⟨hg, hgc, hgs⟩
      have out : ∀ x ∉ U, g x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hgs h)
      have a : Integrable (fun x => p x i * g x) (volume.restrict U) :=
        pi.integrable_mul ((hg.continuous.memLp_of_hasCompactSupport (p := 2) hgc).restrict U)
      have b : Integrable (fun x => part i u x * g x) (volume.restrict U) :=
        ((continuous_mul_of_support hU dc hg.continuous hgs).integrable_of_hasCompactSupport
          hgc.mul_left).integrableOn
      have e1 : ∫ x in U, u x * part i g x = -∫ x in U, p x i * g x := hu.weakGrad g hgt i
      have e2 : ∫ x in U, u x * part i g x = -∫ x in U, part i u x * g x := by
        have o1 : ∀ x ∉ U, u x * part i g x = 0 := fun x hx => by
          rw [part, fderiv_of_notMem_tsupport ℝ fun h => hx (hgs h)]
          simp
        have o2 : ∀ x ∉ U, part i u x * g x = 0 := fun x hx => by rw [out x hx, mul_zero]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero o1,
          setIntegral_eq_integral_of_forall_compl_eq_zero o2]
        exact integral_mul_part hU (hs.of_le one_le_two) hgt i
      have z : ∀ x ∉ U, g x • (p x i - part i u x) = 0 := fun x hx => by rw [out x hx, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
      calc ∫ x in U, g x • (p x i - part i u x)
          = ∫ x in U, (p x i * g x - part i u x * g x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [smul_eq_mul]
            ring
        _ = 0 := by
            rw [integral_sub a b]
            linarith
    filter_upwards [(ae_restrict_iff' hU.measurableSet).2 h0] with x hx
    exact sub_eq_zero.1 hx
  filter_upwards [H 0, H 1] with x h0 h1
  ext i
  rw [grad_apply]
  fin_cases i
  · exact h0
  · exact h1

lemma part_part {u : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    part i (part j u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : part j u = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) := rfl
  rw [part, e, fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

lemma part_comm {u : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 u x) :
    part 0 (part 1 u) x = part 1 (part 0 u) x := by
  rw [part_part h, part_part h]
  exact h.isSymmSndFDerivAt (by simp) _ _

lemma laplacian_eq {u : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian u x = part 0 (part 0 u) x + part 1 (part 1 u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [part_part h, part_part h]

/-- The equation in the classical sense. -/
lemma strong_equation {U : Set Plane} (hU : IsOpen U) {ν : ℝ} {ψ u : Plane → ℝ}
    {p : Plane → Plane} (hsol : IsWeakSolution U ν ψ 0 u p) (hu : ContDiffOn ℝ 2 u U)
    (hψ : ContDiffOn ℝ 1 ψ U) : ∀ x ∈ U,
    ν * (part 0 (part 0 u) x + part 1 (part 1 u) x) + part 1 ψ x * part 0 u x -
      part 0 ψ x * part 1 u x = 0 := by
  set G0 : Plane → ℝ := fun x => ν * part 0 u x - ψ x * part 1 u x with hG0
  set G1 : Plane → ℝ := fun x => ν * part 1 u x + ψ x * part 0 u x with hG1
  have d1 : ∀ i, ContDiffOn ℝ 1 (part i u) U := fun i =>
    contDiffOn_part hU (m := 1) (n := 2) hu le_rfl i
  have c0 : ContDiffOn ℝ 1 G0 U := (contDiffOn_const.mul (d1 0)).sub (hψ.mul (d1 1))
  have c1 : ContDiffOn ℝ 1 G1 U := (contDiffOn_const.mul (d1 1)).add (hψ.mul (d1 0))
  set D : Plane → ℝ := fun x => part 0 G0 x + part 1 G1 x with hD
  have Dc : ContinuousOn D U :=
    (contDiffOn_part hU (m := 0) (n := 1) c0 le_rfl 0).continuousOn.add
      (contDiffOn_part hU (m := 0) (n := 1) c1 le_rfl 1).continuousOn
  have D0 : ∀ x ∈ U, D x = 0 := by
    refine eq_zero_of_integral_test hU Dc fun φ hφ => ?_
    have φc : Continuous φ := hφ.contDiff.continuous
    have dφc : ∀ i, Continuous (part i φ) := fun i =>
      (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have ds : ∀ i, tsupport (part i φ) ⊆ U := fun i =>
      (tsupport_fderiv_apply_subset ℝ _).trans hφ.support
    have dc : ∀ i, HasCompactSupport (part i φ) := fun i => hφ.compact.fderiv_apply ℝ _
    have I1 : ∀ (G : Plane → ℝ), ContinuousOn G U → ∀ i, Integrable fun x => G x * part i φ x :=
      fun G hG i => (continuous_mul_of_support hU hG (dφc i) (ds i)).integrable_of_hasCompactSupport
        (dc i).mul_left
    have I2 : ∀ (G : Plane → ℝ), ContinuousOn G U → Integrable fun x => G x * φ x :=
      fun G hG => (continuous_mul_of_support hU hG φc hφ.support).integrable_of_hasCompactSupport
        hφ.compact.mul_left
    have weak : ∫ x, G0 x * part 0 φ x + G1 x * part 1 φ x = 0 := by
      have h := hsol.eqn φ (∇ φ) (IsTest.isH10 hφ)
      simp only [Pi.zero_apply, zero_mul, integral_zero] at h
      have out : ∀ x ∉ U, G0 x * part 0 φ x + G1 x * part 1 φ x = 0 := fun x hx => by
        have : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hx (hφ.support h)
        simp [part, this]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out, ← h]
      refine integral_congr_ae ?_
      filter_upwards [grad_ae_eq hU hsol.toIsH1 hu] with x hx
      simp only [flux, hx, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, rot_apply_zero, rot_apply_one,
        grad_apply, hG0, hG1]
      ring
    rw [integral_add (I1 G0 c0.continuousOn 0) (I1 G1 c1.continuousOn 1),
      integral_mul_part hU c0 hφ, integral_mul_part hU c1 hφ] at weak
    have e : ∫ x, D x * φ x = (∫ x, part 0 G0 x * φ x) + ∫ x, part 1 G1 x * φ x := by
      rw [← integral_add
        (I2 _ (contDiffOn_part hU (m := 0) (n := 1) c0 le_rfl 0).continuousOn)
        (I2 _ (contDiffOn_part hU (m := 0) (n := 1) c1 le_rfl 1).continuousOn)]
      exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
    linarith
  intro x hx
  have h := D0 x hx
  have du : ∀ i, DifferentiableAt ℝ (part i u) x := fun i =>
    ((d1 i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have dψ : DifferentiableAt ℝ ψ x :=
    (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have e0 : part 0 G0 x = ν * part 0 (part 0 u) x -
      (ψ x * part 0 (part 1 u) x + part 1 u x * part 0 ψ x) := by
    rw [part, hG0, fderiv_fun_sub ((du 0).const_mul ν) (dψ.fun_mul (du 1)),
      fderiv_const_mul (du 0), fderiv_fun_mul dψ (du 1)]
    rfl
  have e1 : part 1 G1 x = ν * part 1 (part 1 u) x +
      (ψ x * part 1 (part 0 u) x + part 0 u x * part 1 ψ x) := by
    rw [part, hG1, fderiv_fun_add ((du 1).const_mul ν) (dψ.fun_mul (du 0)),
      fderiv_const_mul (du 1), fderiv_fun_mul dψ (du 0)]
    rfl
  have sym := part_comm (hu.contDiffAt (hU.mem_nhds hx))
  simp only [hD, e0, e1, sym] at h
  linear_combination h

/-- The field `ψ ∇ u - ν J ∇ u` has a potential `v` in a convex open set, (9.5). -/
lemma exists_conjugate (curl : CurlFreePotential.Stmt) {U : Set Plane} (hU : IsOpen U)
    (hc : Convex ℝ U) {ν : ℝ} {ψ u : Plane → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hψ : ContDiffOn ℝ 1 ψ U)
    (eq : ∀ x ∈ U, ν * (part 0 (part 0 u) x + part 1 (part 1 u) x) + part 1 ψ x * part 0 u x -
      part 0 ψ x * part 1 u x = 0) :
    ∃ v : Plane → ℝ, ContDiffOn ℝ 2 v U ∧
      ∀ x ∈ U, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x) := by
  set F : Plane → Plane := fun x => ψ x • ∇ u x - ν • rot (∇ u x) with hF
  set F0 : Plane → ℝ := fun x => ψ x * part 0 u x + ν * part 1 u x with hF0
  set F1 : Plane → ℝ := fun x => ψ x * part 1 u x - ν * part 0 u x with hF1
  have a0 : ∀ x, F x 0 = F0 x := by
    intro x
    change ψ x * ∇ u x 0 - ν * (-∇ u x 1) = _
    rw [grad_apply, grad_apply, hF0]
    ring
  have a1 : ∀ x, F x 1 = F1 x := by
    intro x
    change ψ x * ∇ u x 1 - ν * (∇ u x 0) = _
    rw [grad_apply, grad_apply]
  have d1 : ∀ i, ContDiffOn ℝ 1 (part i u) U := fun i =>
    contDiffOn_part hU (m := 1) (n := 3) hu (by norm_num) i
  have c0 : ContDiffOn ℝ 1 F0 U := (hψ.mul (d1 0)).add (contDiffOn_const.mul (d1 1))
  have c1 : ContDiffOn ℝ 1 F1 U := (hψ.mul (d1 1)).sub (contDiffOn_const.mul (d1 0))
  have Fc : ContDiffOn ℝ 1 F U := by
    refine (contDiffOn_piLp 2).2 fun i => ?_
    fin_cases i
    · exact c0.congr fun x _ => a0 x
    · exact c1.congr fun x _ => a1 x
  have comp : ∀ x ∈ U, ∀ (i : Fin 2) (w : Plane),
      (fderiv ℝ F x w) i = fderiv ℝ (fun y => F y i) x w := by
    intro x hx i w
    have dF : DifferentiableAt ℝ F x :=
      (Fc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp x dF.hasFDerivAt
    exact (DFunLike.congr_fun h.fderiv w).symm
  obtain ⟨v, hv⟩ := curl U hU hc F Fc fun x hx => by
    rw [comp x hx, comp x hx]
    simp only [a0, a1]
    have du : ∀ i, DifferentiableAt ℝ (part i u) x := fun i =>
      ((d1 i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have dψ : DifferentiableAt ℝ ψ x :=
      (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have e1 : part 0 F1 x = (ψ x * part 0 (part 1 u) x + part 1 u x * part 0 ψ x) -
        ν * part 0 (part 0 u) x := by
      rw [part, hF1, fderiv_fun_sub (dψ.fun_mul (du 1)) ((du 0).const_mul ν),
        fderiv_const_mul (du 0), fderiv_fun_mul dψ (du 1)]
      rfl
    have e0 : part 1 F0 x = (ψ x * part 1 (part 0 u) x + part 0 u x * part 1 ψ x) +
        ν * part 1 (part 1 u) x := by
      rw [part, hF0, fderiv_fun_add (dψ.fun_mul (du 0)) ((du 1).const_mul ν),
        fderiv_const_mul (du 1), fderiv_fun_mul dψ (du 0)]
      rfl
    change part 0 F1 x = part 1 F0 x
    have sym := part_comm ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))
    rw [e0, e1, sym]
    linear_combination -(eq x hx)
  have grad : ∀ x ∈ U, ∇ v x = F x := fun x hx => (hv x hx).gradient
  refine ⟨v, ?_, grad⟩
  have dv : DifferentiableOn ℝ v U := fun x hx =>
    (hv x hx).hasFDerivAt.differentiableAt.differentiableWithinAt
  have e : ∀ x ∈ U, fderiv ℝ v x = InnerProductSpace.toDual ℝ Plane (F x) := fun x hx =>
    (hv x hx).hasFDerivAt.fderiv
  have c : ContDiffOn ℝ 1 (fderiv ℝ v) U :=
    ((InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      Fc).congr fun x hx => e x hx
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨dv, by simp, c⟩

end PlanarASD.CurveLines

end
