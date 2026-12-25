module

public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Proofs.PDE.Spaces.Product
public import PlanarASD.Proofs.Inverse.AssemblyFixed
public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Spaces.Skew
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The two tests of the equation in the proof of Lemma 13.4: with `g(V)² w`, `g(v) = e^{kv} - 1`,
and with `χ² w`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Rings

/-! ## The rotation -/

theorem inner_rot_self (v : Plane) : ⟪rot v, v⟫ = 0 := by
  simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem inner_rot_left (a b : Plane) : ⟪rot a, b⟫ = -⟪a, rot b⟫ := by
  simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem norm_rot (v : Plane) : ‖rot v‖ = ‖v‖ := InverseAsm.norm_rot v

theorem rot_smul (c : ℝ) (v : Plane) : rot (c • v) = c • rot v := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rot]

theorem continuous_rot : Continuous rot := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-! ## The divergence-free field against `w ∇w` -/

/-- `∫ h(V) w q·∇w = 0` for `w ∈ H¹₀(U)`: the identity `2 w ∇w = ∇(w²)` for test functions and a
limit, proof of Lemma 13.4. -/
theorem integral_flux_self {U : Set Plane} {w h : Plane → ℝ} {p q : Plane → Plane}
    (hw : IsH10 U w p) (hh : Continuous h) {M : ℝ} (hhM : ∀ x, |h x| ≤ M) (hq : Measurable q)
    {Cq : ℝ} (hqC : ∀ x, ‖q x‖ ≤ Cq)
    (hdiv : ∀ φ, IsTest univ φ → ∫ x, h x * ⟪q x, ∇ φ x⟫ = 0) :
    ∫ x in U, ⟪(h x * w x) • q x, p x⟫ = 0 := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  set μ := volume.restrict U with hμ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hhM 0)
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hqC 0)
  have hbound : ∀ x, ‖h x • q x‖ ≤ M * Cq := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hhM x) (hqC x) (norm_nonneg _) hM0
  have hmeas : AEStronglyMeasurable (fun x => h x • q x) μ :=
    hh.aestronglyMeasurable.smul hq.aestronglyMeasurable
  have hA : ∀ u : Plane → ℝ, MemLp u 2 μ → MemLp (fun x => (h x * u x) • q x) 2 μ := by
    intro u hu
    refine MemLp.of_le_mul (g := u) (c := M * Cq) hu ?_ (Eventually.of_forall fun x => ?_)
    · exact ((hh.aestronglyMeasurable.mul hu.aestronglyMeasurable).smul hq.aestronglyMeasurable)
    · rw [mul_comm (h x), mul_smul, norm_smul, mul_comm (M * Cq)]
      exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
  have hφm : ∀ n, MemLp (φ n) 2 μ := fun n => (hφ n).memLp 2 _
  have hφg : ∀ n, MemLp (∇ (φ n)) 2 μ := fun n => (hφ n).memLp_gradient 2 _
  have hzero : ∀ n, ∫ x in U, ⟪(h x * φ n x) • q x, ∇ (φ n) x⟫ = 0 := by
    intro n
    have hψ : IsTest univ fun x => 2⁻¹ * (φ n x * φ n x) :=
      ⟨contDiff_const.mul ((hφ n).contDiff.mul (hφ n).contDiff),
        ((hφ n).compact.mul_right).mul_left, subset_univ _⟩
    have hgrad : ∀ x, ∇ (fun x => 2⁻¹ * (φ n x * φ n x)) x = φ n x • ∇ (φ n) x := by
      intro x
      have hd : HasFDerivAt (φ n) (fderiv ℝ (φ n) x) x :=
        (((hφ n).contDiff.differentiable (by simp)) x).hasFDerivAt
      have h3 := (hd.mul hd).const_mul (2⁻¹ : ℝ)
      have h4 : fderiv ℝ (fun x => 2⁻¹ * (φ n x * φ n x)) x = φ n x • fderiv ℝ (φ n) x := by
        refine h3.fderiv.trans ?_
        module
      rw [gradient, gradient, h4, map_smul]
    have h5 := hdiv _ hψ
    simp only [hgrad] at h5
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← h5]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    · intro x hx
      have : φ n x = 0 := image_eq_zero_of_notMem_tsupport fun hc => hx ((hφ n).support hc)
      simp [this]
  -- the limit in `L²`
  have hlimB : Tendsto (fun n => (hφg n).toLp _) atTop (𝓝 (hw.gradMemLp.toLp p)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h2
  have hlimA : Tendsto (fun n => (hA _ (hφm n)).toLp _) atTop (𝓝 ((hA w hw.memLp).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hle : ∀ n, eLpNorm ((fun x => (h x * φ n x) • q x) - fun x => (h x * w x) • q x) 2 μ ≤
        ENNReal.ofReal (M * Cq) * eLpNorm (fun x => φ n x - w x) 2 μ := by
      intro n
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hA _ (hφm n)).aestronglyMeasurable.sub (hA w hw.memLp).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_) 2
      simp only [Pi.sub_apply]
      rw [← sub_smul, ← mul_sub, mul_comm (h x), mul_smul, norm_smul, mul_comm (M * Cq)]
      exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M * Cq)) h1
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have hlim := hlimA.inner (𝕜 := ℝ) hlimB
  have hinner : ∀ (a b : Plane → Plane) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      (inner ℝ (ha.toLp a) (hb.toLp b) : ℝ) = ∫ x in U, ⟪a x, b x⟫ := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h3 h4
    rw [h3, h4]
  simp only [hinner, hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ## Integrability in the square `Λ = (-2,2)²` -/

/-- A continuous function times an integrable function is integrable on a square. -/
theorem integrableOn_cont_mul {l : ℝ} {a g : Plane → ℝ} (ha : Continuous a)
    (hg : IntegrableOn g (openSquare 0 l)) :
    IntegrableOn (fun x => a x * g x) (openSquare 0 l) := by
  obtain ⟨C, hC⟩ := (InverseAsm.isCompact_closedSquare 0 l).exists_bound_of_continuousOn
    ha.continuousOn
  exact Integrable.bdd_mul (c := C) hg ha.aestronglyMeasurable
    ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx =>
      hC x (InverseAsm.openSquare_subset_closed _ _ hx))

private theorem isTest_of_support {U : Set Plane} {V χ : Plane → ℝ} (hV : HasCompactSupport V)
    (hVU : tsupport V ⊆ U) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (h0 : ∀ x, V x = 0 → χ x = 0) :
    IsTest U χ := by
  have hs : Function.support χ ⊆ Function.support V := fun x hx hv => hx (h0 x hv)
  have ht : tsupport χ ⊆ tsupport V := closure_mono hs
  exact ⟨hχ, HasCompactSupport.of_support_subset_isCompact hV
    (hs.trans (subset_tsupport V)), ht.trans hVU⟩

/-! ## The test with `g(V)² w` -/

/-- (13.17), proof of Lemma 13.4: the weighted energy of a solution. -/
theorem weighted_energy {ν lam k : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) (ψ : C(Plane, ℝ))
    {w V : Plane → ℝ} {p q : Plane → Plane} (hVq : IsBarrierPair V q)
    (hw : IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p) :
    ∫ x in openSquare 0 4, (Real.exp (k * V x) - 1) ^ 2 * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) ≤
      4 * ∫ x in openSquare 0 4,
        (k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2 := by
  set U := openSquare (0 : Plane) 4 with hU
  have hUo : IsOpen U := InverseAsm.isOpen_openSquare _ _
  have := InverseAsm.isFiniteMeasure_square (0 : Plane) (l := 4) (by norm_num)
  have hVc : Continuous V := hVq.contDiff.continuous
  have hVsupp : HasCompactSupport V :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport V)
      ((Spaces.isBounded_openSquare 0 3).subset hVq.support)
  have h3U : openSquare (0 : Plane) 3 ⊆ U := fun x hx i => (hx i).trans (by norm_num)
  have hgV : Continuous (∇ V) := by
    have h : ∇ V = fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ V x) := rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hVq.contDiff.continuous_fderiv (by simp))
  set χ1 : Plane → ℝ := fun x => (Real.exp (k * V x) - 1) ^ 2 with hχ1
  set χ2 : Plane → ℝ := fun x => (Real.exp (k * V x) - 1) * (k * Real.exp (k * V x)) with hχ2
  have hexp : ContDiff ℝ (⊤ : ℕ∞) fun x => Real.exp (k * V x) :=
    Real.contDiff_exp.comp (contDiff_const.mul hVq.contDiff)
  have ht1 : IsTest U χ1 := isTest_of_support hVsupp (hVq.support.trans h3U)
    ((hexp.sub contDiff_const).pow 2) fun x hx => by simp [hχ1, hx]
  have ht2 : IsTest U χ2 := isTest_of_support hVsupp (hVq.support.trans h3U)
    ((hexp.sub contDiff_const).mul (contDiff_const.mul hexp)) fun x hx => by simp [hχ2, hx]
  have hχ1c : Continuous χ1 := ht1.contDiff.continuous
  have hχ2c : Continuous χ2 := ht2.contDiff.continuous
  have hg1 : ∀ x, ∇ χ1 x = (2 * χ2 x) • ∇ V x := by
    intro x
    have hd : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hVq.contDiff.differentiable (by simp)) x).hasFDerivAt
    have h1 := (((hd.const_mul k).exp).sub_const 1).pow 2
    have h2 : fderiv ℝ χ1 x = (2 * χ2 x) • fderiv ℝ V x := by
      refine h1.fderiv.trans ?_
      simp only [hχ2]
      module
    rw [gradient, gradient, h2, map_smul]
  -- the field `F = ν∇V + q - ψ J∇V`
  set F : Plane → Plane := fun x => ν • ∇ V x + q x - ψ x • rot (∇ V x) with hF
  have hE : ∀ x, ‖F x‖ ^ 2 = ν * costDensity ν ψ (∇ V) q x := by
    intro x
    have h1 : ⟪∇ V x, q x - ψ x • rot (∇ V x)⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm (q x), hVq.orthogonal,
        real_inner_comm (rot _), inner_rot_self, mul_zero, sub_zero]
    have e : F x = ν • ∇ V x + (q x - ψ x • rot (∇ V x)) := by simp only [hF]; abel
    rw [e, norm_add_sq_real, real_inner_smul_left, h1, costDensity, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hFm : AEStronglyMeasurable F (volume.restrict U) :=
    (((hgV.const_smul ν).aestronglyMeasurable.add hVq.measurable_flux.aestronglyMeasurable).sub
      (ψ.continuous.smul (continuous_rot.comp hgV)).aestronglyMeasurable)
  obtain ⟨CF, hCF⟩ : ∃ C : ℝ, ∀ x ∈ U, ‖F x‖ ≤ C := by
    obtain ⟨Cq, hCq⟩ := hVq.bounded_flux
    have hK := InverseAsm.isCompact_closedSquare (0 : Plane) 4
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hgV.norm.const_smul ν).continuousOn
    obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn
      (ψ.continuous.smul (continuous_rot.comp hgV)).continuousOn
    refine ⟨C1 + Cq + C2, fun x hx => ?_⟩
    have hx' := InverseAsm.openSquare_subset_closed _ _ hx
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (hCq x)))
      (hC2 x hx'))
    refine le_trans (le_of_eq ?_) (hC1 x hx')
    rw [norm_smul, Pi.smul_apply, norm_smul, norm_norm]
  have hwm : MemLp w 2 (volume.restrict U) := hw.memLp
  have hpm : MemLp p 2 (volume.restrict U) := hw.gradMemLp
  have hG : MemLp (fun x => w x • F x) 2 (volume.restrict U) := by
    refine MemLp.of_le_mul (g := w) (c := CF) hwm (hwm.aestronglyMeasurable.smul hFm)
      ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx => ?_)
    rw [norm_smul, mul_comm CF]
    exact mul_le_mul_of_nonneg_left (hCF x hx) (norm_nonneg _)
  have iw : IntegrableOn (fun x => w x ^ 2) U := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) U :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have iG : IntegrableOn (fun x => ‖w x • F x‖ ^ 2) U :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  -- the test function
  have h10 := H1Cutoff.proof U hUo w p χ1 hw.toIsH1 ht1
  have heq := hw.eqn _ _ h10
  have hpt : ∀ x, ⟪flux ν ψ p x, χ1 x • p x + w x • ∇ χ1 x⟫ =
      χ1 x * (ν * ‖p x‖ ^ 2) + (2 * χ2 x) * ⟪p x, w x • F x⟫ -
        2 * ⟪(χ2 x * w x) • q x, p x⟫ := by
    intro x
    have h1 : ⟪rot (p x), ∇ V x⟫ = -⟪p x, rot (∇ V x)⟫ := inner_rot_left _ _
    simp only [hg1, flux, hF, inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_rot_self, real_inner_self_eq_norm_sq, h1,
      real_inner_comm (q x) (p x)]
    ring
  have i1 : IntegrableOn (fun x => χ1 x * (ν * ‖p x‖ ^ 2)) U :=
    integrableOn_cont_mul hχ1c (ip.const_mul ν)
  have i2 : IntegrableOn (fun x => (2 * χ2 x) * ⟪p x, w x • F x⟫) U :=
    integrableOn_cont_mul (continuous_const.mul hχ2c) (InverseAsm.integrable_inner hpm hG)
  have i3 : IntegrableOn (fun x => 2 * ⟪(χ2 x * w x) • q x, p x⟫) U := by
    have h : MemLp (fun x => (χ2 x * w x) • q x) 2 (volume.restrict U) := by
      obtain ⟨Cq, hCq⟩ := hVq.bounded_flux
      have hK := InverseAsm.isCompact_closedSquare (0 : Plane) 4
      obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hχ2c.continuousOn
      refine MemLp.of_le_mul (g := w) (c := C2 * Cq) hwm
        ((hχ2c.aestronglyMeasurable.mul hwm.aestronglyMeasurable).smul
          hVq.measurable_flux.aestronglyMeasurable)
        ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx => ?_)
      have h2 := hC2 x (InverseAsm.openSquare_subset_closed _ _ hx)
      rw [norm_smul, norm_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h2 (hCq x) (norm_nonneg _) ((norm_nonneg _).trans h2)) (norm_nonneg _)
    exact (InverseAsm.integrable_inner h hpm).const_mul 2
  -- the term with `q` vanishes
  have hq0 : ∫ x in U, ⟪(χ2 x * w x) • q x, p x⟫ = 0 := by
    obtain ⟨χ, hχ, hχ1'⟩ := Spaces.exists_isTest_one_nhds
      (InverseAsm.isCompact_closedSquare (0 : Plane) 3) hUo
      (show closedSquare (0 : Plane) 3 ⊆ U from fun x hx i => (hx i).trans_lt (by norm_num))
    have h10' := H1Cutoff.proof U hUo w p χ hw.toIsH1 hχ
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |χ2 x| ≤ M :=
      hχ2c.bounded_above_of_compact_support ht2.compact
    obtain ⟨Cq, hCq⟩ := hVq.bounded_flux
    have hdiv : ∀ φ, IsTest univ φ → ∫ x, χ2 x * ⟪q x, ∇ φ x⟫ = 0 := by
      intro φ hφ
      set c : ℝ → ℝ := fun v => max 0 (min v 1) with hc
      set g : ℝ → ℝ := fun v => (Real.exp (k * v) - 1) * (k * Real.exp (k * v)) with hg
      have hgC : ContDiff ℝ 1 g := by
        have he : ContDiff ℝ 1 fun v : ℝ => Real.exp (k * v) :=
          Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
        exact (he.sub contDiff_const).mul (contDiff_const.mul he)
      obtain ⟨L, hL⟩ := hgC.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0 : ℝ) 1)
        isCompact_Icc
      have hcL : LipschitzWith 1 c := (LipschitzWith.id.min_const 1).const_max 0
      have hcI : ∀ v, c v ∈ Icc (0 : ℝ) 1 := fun v =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      have hLip : LipschitzWith (L * 1) (g ∘ c) := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        refine (hL.dist_le_mul _ (hcI a) _ (hcI b)).trans ?_
        rw [NNReal.coe_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcL.dist_le_mul a b) L.coe_nonneg
      have h := hVq.divergence_free _ ⟨_, hLip⟩ φ hφ
      have e : ∀ x, (g ∘ c) (V x) = χ2 x := fun x => by
        have h01 := hVq.mem_Icc x
        have : c (V x) = V x := by
          simp only [hc, min_eq_left h01.2, max_eq_right h01.1]
        simp only [Function.comp, this, hg, hχ2]
      simpa only [e] using h
    have h := integral_flux_self h10' hχ2c hM hVq.measurable_flux hCq hdiv
    rw [← h]
    refine setIntegral_congr_fun (InverseAsm.measurableSet_openSquare _ _) fun x _ => ?_
    by_cases hx : x ∈ tsupport V
    · have hx3 : x ∈ closedSquare (0 : Plane) 3 :=
        InverseAsm.openSquare_subset_closed _ _ (hVq.support hx)
      have h1 := hχ1' x hx3
      have h2 : ∇ χ x = 0 := by
        rw [gradient, h1.fderiv_eq]
        simp
      simp only [h1.eq_of_nhds, h2, one_mul, one_smul, smul_zero, add_zero]
    · have : χ2 x = 0 := by
        simp only [hχ2, image_eq_zero_of_notMem_tsupport hx, mul_zero, Real.exp_zero, sub_self,
          zero_mul]
      simp [this]
  simp only [hpt] at heq
  have i12 : IntegrableOn (fun x => χ1 x * (ν * ‖p x‖ ^ 2) + (2 * χ2 x) * ⟪p x, w x • F x⟫) U :=
    i1.add i2
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, hq0, mul_zero, sub_zero]
    at heq
  -- the two sides
  have iw1 : IntegrableOn (fun x => χ1 x * (lam * w x ^ 2)) U :=
    integrableOn_cont_mul hχ1c (iw.const_mul lam)
  have hrhs : ∫ x in U, -(lam * w x) * (χ1 x * w x) = -∫ x in U, χ1 x * (lam * w x ^ 2) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hrhs] at heq
  have hbc : Continuous fun x => (k * Real.exp (k * V x)) ^ 2 :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hVc))).pow 2
  have hbE : ∀ x, (k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2 =
      (k * Real.exp (k * V x)) ^ 2 * (ν⁻¹ * ‖w x • F x‖ ^ 2) := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, mul_pow |w x|, sq_abs, hE]
    field_simp
  have iR : IntegrableOn
      (fun x => (k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2) U := by
    simp only [hbE]
    exact integrableOn_cont_mul hbc (iG.const_mul _)
  set R := ∫ x in U, (k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2 with hR
  have hcross : -∫ x in U, (2 * χ2 x) * ⟪p x, w x • F x⟫ ≤
      2⁻¹ * (∫ x in U, χ1 x * (ν * ‖p x‖ ^ 2)) + 2 * R := by
    have iA : IntegrableOn (fun x => 2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2))) U := i1.const_mul _
    have iB : IntegrableOn
        (fun x => 2 * ((k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2)) U :=
      iR.const_mul _
    rw [← integral_neg, hR, ← integral_const_mul, ← integral_const_mul, ← integral_add iA iB]
    have iAB : IntegrableOn (fun x => 2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2)) +
        2 * ((k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2)) U :=
      iA.add iB
    refine integral_mono i2.neg iAB fun x => ?_
    change -(2 * χ2 x * ⟪p x, w x • F x⟫) ≤ 2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2)) +
      2 * ((k * Real.exp (k * V x)) ^ 2 * costDensity ν ψ (∇ V) q x * w x ^ 2)
    rw [hbE]
    simp only [hχ1, hχ2]
    set a := Real.exp (k * V x) - 1
    set b := k * Real.exp (k * V x)
    set G := ‖w x • F x‖ with hGdef
    have h1 : |⟪p x, w x • F x⟫| ≤ ‖p x‖ * G := abs_real_inner_le_norm _ _
    have h2 : -(2 * (a * b) * ⟪p x, w x • F x⟫) ≤ 2 * (|a| * |b|) * (‖p x‖ * G) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    have h3 := sq_nonneg (|a| * ‖p x‖ * ν - 2 * (|b| * G))
    have h4 : 2 * (|a| * |b|) * (‖p x‖ * G) * (2 * ν) ≤
        (2⁻¹ * (a ^ 2 * (ν * ‖p x‖ ^ 2)) + 2 * (b ^ 2 * (ν⁻¹ * G ^ 2))) * (2 * ν) := by
      have e : (2⁻¹ * (a ^ 2 * (ν * ‖p x‖ ^ 2)) + 2 * (b ^ 2 * (ν⁻¹ * G ^ 2))) * (2 * ν) =
          (|a| * ‖p x‖ * ν) ^ 2 + (2 * (|b| * G)) ^ 2 := by
        rw [show (|a| * ‖p x‖ * ν) ^ 2 = |a| ^ 2 * (‖p x‖ ^ 2 * ν ^ 2) by ring,
          show (2 * (|b| * G)) ^ 2 = |b| ^ 2 * (4 * G ^ 2) by ring, sq_abs a, sq_abs b]
        field_simp
        ring
      rw [e]
      nlinarith [h3]
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hsum : ∫ x in U, χ1 x * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) =
      (∫ x in U, χ1 x * (lam * w x ^ 2)) + ∫ x in U, χ1 x * (ν * ‖p x‖ ^ 2) := by
    rw [← integral_add iw1 i1]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h0 : 0 ≤ ∫ x in U, χ1 x * (lam * w x ^ 2) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))
  change ∫ x in U, χ1 x * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) ≤ 4 * R
  rw [hsum]
  linarith

/-! ## The test with `χ² w` -/

/-- The energy with a fixed cut-off, proof of Lemma 13.4. -/
theorem cutoff_energy {ν lam D : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) (ψ : C(Plane, ℝ))
    {w χ : Plane → ℝ} {p : Plane → Plane} (hχ : IsTest (openSquare 0 4) χ)
    (hD : ∀ x ∈ openSquare (0 : Plane) 4, |ψ x - ψ 0| ≤ D)
    (hw : IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p) :
    ∫ x in openSquare 0 4, χ x ^ 2 * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) ≤
      4 * ((ν + D) ^ 2 / ν) * ∫ x in openSquare 0 4, ‖∇ χ x‖ ^ 2 * w x ^ 2 := by
  set U := openSquare (0 : Plane) 4 with hU
  have hUo : IsOpen U := InverseAsm.isOpen_openSquare _ _
  have := InverseAsm.isFiniteMeasure_square (0 : Plane) (l := 4) (by norm_num)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 fun i => by simp)
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hgχ : Continuous (∇ χ) := by
    have h : ∇ χ = fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ χ x) := rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hχ.contDiff.continuous_fderiv (by simp))
  set χ1 : Plane → ℝ := fun x => χ x ^ 2 with hχ1
  have ht1 : IsTest U χ1 := isTest_of_support hχ.compact hχ.support (hχ.contDiff.pow 2)
    fun x hx => by simp [hχ1, hx]
  have hg1 : ∀ x, ∇ χ1 x = (2 * χ x) • ∇ χ x := by
    intro x
    have hd : HasFDerivAt χ (fderiv ℝ χ x) x :=
      ((hχ.contDiff.differentiable (by simp)) x).hasFDerivAt
    have h2 : fderiv ℝ χ1 x = (2 * χ x) • fderiv ℝ χ x := by
      refine (hd.pow 2).fderiv.trans ?_
      module
    rw [gradient, gradient, h2, map_smul]
  have hwm : MemLp w 2 (volume.restrict U) := hw.memLp
  have hpm : MemLp p 2 (volume.restrict U) := hw.gradMemLp
  have iw : IntegrableOn (fun x => w x ^ 2) U := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) U :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have h10 := H1Cutoff.proof U hUo w p χ1 hw.toIsH1 ht1
  have heq := hw.eqn _ _ h10
  have hskew := ConstantSkew.proof U hUo _ _ _ _ hw.toIsH1 h10
  set r : Plane → Plane := fun x => χ1 x • p x + w x • ∇ χ1 x with hr
  set f : Plane → Plane := fun x => ν • p x + (ψ x - ψ 0) • rot (p x) with hf
  have hψ' : Continuous fun x => ψ x - ψ 0 := ψ.continuous.sub continuous_const
  have hrot : MemLp (fun x => rot (p x)) 2 (volume.restrict U) := by
    refine MemLp.of_le_mul (g := p) (c := 1) hpm
      (continuous_rot.comp_aestronglyMeasurable hpm.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_rot, one_mul]
  have hfm : MemLp f 2 (volume.restrict U) := by
    refine (hpm.const_smul ν).add (MemLp.of_le_mul (g := p) (c := D) hpm
      (hψ'.aestronglyMeasurable.smul hrot.aestronglyMeasurable)
      ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx => ?_))
    rw [norm_smul, norm_rot, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)
  have hrm : MemLp r 2 (volume.restrict U) := h10.gradMemLp
  have hsplit : ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, ⟪f x, r x⟫ := by
    have e : ∀ x, ⟪flux ν ψ p x, r x⟫ = ⟪f x, r x⟫ + ψ 0 * ⟪rot (p x), r x⟫ := by
      intro x
      simp only [flux, hf, inner_add_left, real_inner_smul_left]
      ring
    have i1 : IntegrableOn (fun x => ⟪f x, r x⟫) U := InverseAsm.integrable_inner hfm hrm
    have i2 : IntegrableOn (fun x => ψ 0 * ⟪rot (p x), r x⟫) U :=
      (InverseAsm.integrable_inner hrot hrm).const_mul _
    simp only [e]
    rw [integral_add i1 i2, integral_const_mul, hskew, mul_zero, add_zero]
  have hpt : ∀ x, ⟪f x, r x⟫ = χ1 x * (ν * ‖p x‖ ^ 2) + (2 * χ x) * ⟪f x, w x • ∇ χ x⟫ := by
    intro x
    have h1 : ⟪f x, p x⟫ = ν * ‖p x‖ ^ 2 := by
      simp only [hf, inner_add_left, real_inner_smul_left, inner_rot_self,
        real_inner_self_eq_norm_sq, mul_zero, add_zero]
    simp only [hr, hg1, inner_add_right, real_inner_smul_right, h1]
    ring
  have i1 : IntegrableOn (fun x => χ1 x * (ν * ‖p x‖ ^ 2)) U :=
    integrableOn_cont_mul (hχc.pow 2) (ip.const_mul ν)
  obtain ⟨Cg, hCg⟩ := (InverseAsm.isCompact_closedSquare (0 : Plane) 4).exists_bound_of_continuousOn
    hgχ.continuousOn
  have hwg : MemLp (fun x => w x • ∇ χ x) 2 (volume.restrict U) := by
    refine MemLp.of_le_mul (g := w) (c := Cg) hwm
      (hwm.aestronglyMeasurable.smul hgχ.aestronglyMeasurable)
      ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx => ?_)
    rw [norm_smul, mul_comm Cg]
    exact mul_le_mul_of_nonneg_left (hCg x (InverseAsm.openSquare_subset_closed _ _ hx))
      (norm_nonneg _)
  have i2 : IntegrableOn (fun x => (2 * χ x) * ⟪f x, w x • ∇ χ x⟫) U :=
    integrableOn_cont_mul (continuous_const.mul hχc) (InverseAsm.integrable_inner hfm hwg)
  have iw1 : IntegrableOn (fun x => χ1 x * (lam * w x ^ 2)) U :=
    integrableOn_cont_mul (hχc.pow 2) (iw.const_mul lam)
  have hrhs : ∫ x in U, -(lam * w x) * (χ1 x * w x) = -∫ x in U, χ1 x * (lam * w x ^ 2) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hsplit, hrhs] at heq
  simp only [hpt] at heq
  rw [integral_add i1 i2] at heq
  have iR : IntegrableOn (fun x => ‖∇ χ x‖ ^ 2 * w x ^ 2) U :=
    integrableOn_cont_mul (hgχ.norm.pow 2) iw
  set R := ∫ x in U, ‖∇ χ x‖ ^ 2 * w x ^ 2 with hR
  set c := (ν + D) ^ 2 / ν with hc
  have hcross : -∫ x in U, (2 * χ x) * ⟪f x, w x • ∇ χ x⟫ ≤
      2⁻¹ * (∫ x in U, χ1 x * (ν * ‖p x‖ ^ 2)) + 2 * c * R := by
    have iA : IntegrableOn (fun x => 2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2))) U := i1.const_mul _
    have iB : IntegrableOn (fun x => 2 * c * (‖∇ χ x‖ ^ 2 * w x ^ 2)) U := iR.const_mul _
    have iAB : IntegrableOn (fun x => 2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2)) +
        2 * c * (‖∇ χ x‖ ^ 2 * w x ^ 2)) U := iA.add iB
    rw [← integral_neg, hR, ← integral_const_mul, ← integral_const_mul, ← integral_add iA iB]
    refine integral_mono_ae i2.neg iAB
      ((ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)).mono fun x hx => ?_)
    change -(2 * χ x * ⟪f x, w x • ∇ χ x⟫) ≤
      2⁻¹ * (χ1 x * (ν * ‖p x‖ ^ 2)) + 2 * c * (‖∇ χ x‖ ^ 2 * w x ^ 2)
    have hfn : ‖f x‖ ≤ (ν + D) * ‖p x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_rot, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hν,
        add_mul]
      gcongr
      exact hD x hx
    have h1 : |⟪f x, w x • ∇ χ x⟫| ≤ (ν + D) * ‖p x‖ * (|w x| * ‖∇ χ x‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hfn (by positivity)
    have h2 : -(2 * χ x * ⟪f x, w x • ∇ χ x⟫) ≤
        2 * |χ x| * ((ν + D) * ‖p x‖ * (|w x| * ‖∇ χ x‖)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    set A := |χ x| * ‖p x‖ with hA
    set B := |w x| * ‖∇ χ x‖ with hB
    have eA : χ1 x * (ν * ‖p x‖ ^ 2) = ν * A ^ 2 := by
      simp only [hχ1, hA, mul_pow, sq_abs]; ring
    have eB : ‖∇ χ x‖ ^ 2 * w x ^ 2 = B ^ 2 := by
      simp only [hB, mul_pow, sq_abs]; ring
    rw [eA, eB, hc]
    have h3 := sq_nonneg (A * ν - 2 * ((ν + D) * B))
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * ν by positivity)
    have e : (2⁻¹ * (ν * A ^ 2) + 2 * ((ν + D) ^ 2 / ν) * B ^ 2) * (2 * ν) =
        (A * ν) ^ 2 + (2 * ((ν + D) * B)) ^ 2 := by
      field_simp
    rw [e]
    have e' : 2 * |χ x| * ((ν + D) * ‖p x‖ * B) * (2 * ν) =
        2 * (A * ν) * (2 * ((ν + D) * B)) := by
      rw [hA]; ring
    rw [e']
    nlinarith [h3]
  have hsum : ∫ x in U, χ x ^ 2 * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) =
      (∫ x in U, χ1 x * (lam * w x ^ 2)) + ∫ x in U, χ1 x * (ν * ‖p x‖ ^ 2) := by
    rw [← integral_add iw1 i1]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hχ1]; ring)
  have h0 : 0 ≤ ∫ x in U, χ1 x * (lam * w x ^ 2) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))
  rw [hsum]
  have e : 4 * c * R = 2 * (2 * c * R) := by ring
  rw [e]
  linarith

end PlanarASD.Rings
