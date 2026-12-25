module

public import PlanarASD.Proofs.Inverse.AssemblyScaling
public import PlanarASD.Statements.Background.Gauss.Field
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Assembly of Lemma 5.3 (continuity in the stream, the law and the mean) and of (5.4), §5.2, from
`CoarseInvForm`, `ResponseContinuous` and the invariance of the law of the stream. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace InverseAsm

theorem continuous_eval_entry (i j : Fin 2) :
    Continuous fun C : Matrix (Fin 2) (Fin 2) ℝ => C i j :=
  (continuous_apply j).comp (continuous_apply i)

theorem continuous_norm_matrix : Continuous fun C : Matrix (Fin 2) (Fin 2) ℝ =>
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C‖ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Plane →L[ℝ] Plane :=
    { toFun := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => map_smul _ c a }
  have h1 : Continuous L := L.continuous_of_finiteDimensional
  exact h1.norm

/-- The norm of `C_ν(S)` is a continuous function of the stream. -/
theorem continuous_coarseNorm (hC : InverseContinuous.Stmt) (z : Plane) {l ν : ℝ} (hl : 0 < l)
    (hν : 0 < ν) : Continuous fun f : C(Plane, ℝ) => coarseNorm (openSquare z l) ν f :=
  continuous_norm_matrix.comp (hC z l ν hl hν)

theorem continuous_rebase (γ : ℝ) (z : Plane) (r : ℝ) : Continuous (rebase γ z r) := by
  have h : rebase γ z r = fun f => (r ^ (-γ)) • (f.comp ⟨fun x => z + r • x, by fun_prop⟩ -
      ContinuousMap.const Plane (f z)) := by
    ext f x; simp [rebase]
  rw [h]
  fun_prop

/-- The matrix of a square of side `l` is the matrix of the unit square for the rescaled stream. -/
theorem coarseInv_rebase (hS : InverseScaling.Stmt) (γ : ℝ) (z : Plane) {l ν : ℝ} (hl : 0 < l)
    (hν : 0 < ν) (f : C(Plane, ℝ)) : coarseInv (openSquare z l) ν f =
      l ^ (-γ) • coarseInv (openSquare 0 1) (ν * l ^ (-γ)) (rebase γ z l f) := by
  have h0 : (l ^ γ)⁻¹ = l ^ (-γ) := (Real.rpow_neg hl.le γ).symm
  rw [hS z l ν (l ^ γ) hl hν (by positivity) f f.continuous.continuousOn, div_eq_mul_inv, h0]
  rfl

/-- Two functions of streams with the same law have the same integral. -/
theorem integral_eq_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {β : Type*} [MeasurableSpace β] {X : Ω → β} {Y : Ω' → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P') (h : P.map X = P'.map Y) {g : β → ℝ}
    (hg : Measurable g) : ∫ ω, g (X ω) ∂P = ∫ ω, g (Y ω) ∂P' := by
  rw [← integral_map hX hg.aestronglyMeasurable, h, integral_map hY hg.aestronglyMeasurable]

end InverseAsm

/-- §5.1, continuity in the stream. -/
theorem InverseContinuous.proof_of (hR : ResponseContinuous.Stmt) : InverseContinuous.Stmt := by
  intro z l ν hl hν
  have form : ∀ e, Continuous fun f : C(Plane, ℝ) => responseForm (openSquare z l) ν f e := by
    intro e
    refine Metric.continuous_iff'.2 fun f δ hδ => ?_
    have h1 : Tendsto (fun ε : ℝ => ((1 + ε / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ((1 + ε / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => ((1 + ε / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      h1.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h3, hε⟩ := ((h2.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    have h4 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 f))) _ (isCompact_closedSquare z l)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h4 ε hε] with g hg
    refine lt_of_le_of_lt ?_ h3
    refine hR z l hl ν ε hν f g (memLp_top_of_continuousOn f.continuous.continuousOn)
      (memLp_top_of_continuousOn g.continuous.continuousOn) ?_ e
    refine (ae_restrict_iff' (measurableSet_openSquare z l)).2 (Eventually.of_forall fun x hx => ?_)
    have := (hg x (openSquare_subset_closed z l hx)).le
    rwa [dist_comm, Real.dist_eq] at this
  refine continuous_matrix fun i j => ?_
  simp only [coarseInv]
  exact (((form _).sub (form _)).sub (form _)).div_const 2

/-- Lemma 5.3, the law. -/
theorem InverseLaw.proof_of (hI : StreamInvariance.Stmt) (hS : InverseScaling.Stmt)
    (hC : InverseContinuous.Stmt) : InverseLaw.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ z z' l ν hl hν
  obtain ⟨n, rfl⟩ := hl
  have hl : (0 : ℝ) < 3 ^ n := by positivity
  have hinv := (hI φ μ hφ hμ γ hγ Ω P ψ hψ).1
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set ν' := ν * ((3 : ℝ) ^ n) ^ (-γ) with hν'
  have ν0 : 0 < ν' := by positivity
  set G : C(Plane, ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun f =>
    ((3 : ℝ) ^ n) ^ (-γ) • coarseInv (openSquare 0 1) ν' f with hG
  have mG : Measurable G := 
    (show Continuous G from (hC 0 1 ν' one_pos ν0).const_smul (((3 : ℝ) ^ n) ^ (-γ))).measurable
  have key : ∀ (w : Plane) (k : ℤ), P.map (fun ω => G (rebase γ w ((3 : ℝ) ^ k) (ψ ω))) =
      (P.map ψ).map G := fun w k => by
    rw [← hinv w k]
    exact (Measure.map_map mG ((continuous_rebase γ w _).measurable.comp mψ)).symm
  have e1 : ∀ ω, coarseInv (openSquare z (3 ^ n)) ν (ψ ω) =
      G (rebase γ z ((3 : ℝ) ^ n) (ψ ω)) := fun ω => coarseInv_rebase hS γ z hl hν (ψ ω)
  have e2 : ∀ ω, ((3 : ℝ) ^ n) ^ (-γ) • coarseInv (openSquare z' 1) ν' (ψ ω) =
      G (rebase γ z' ((3 : ℝ) ^ (0 : ℤ)) (ψ ω)) := fun ω => by
    rw [coarseInv_rebase hS γ z' one_pos ν0 (ψ ω), Real.one_rpow, mul_one, one_smul, zpow_zero]
  simp only [e1, e2, key]

/-- Lemma 5.3, the mean. -/
theorem InverseMean.proof_of (hI : StreamInvariance.Stmt) (hL : InverseLaw.Stmt)
    (hR : InverseRotation.Stmt) (hC : InverseContinuous.Stmt) (hF : CoarseInvForm.Stmt) :
    InverseMean.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ z ν hν
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have mC : ∀ z, Measurable fun ω => coarseInv (openSquare z 1) ν (ψ ω) := fun z =>
    (hC z 1 ν one_pos hν).measurable.comp mψ
  have mE : ∀ i j, Measurable fun C : Matrix (Fin 2) (Fin 2) ℝ => C i j := fun i j =>
    (continuous_eval_entry i j).measurable
  have bd : ∀ z ω i j, |coarseInv (openSquare z 1) ν (ψ ω) i j| ≤ ν⁻¹ := by
    intro z ω i j
    have h1 := (CoarseNormBounds.proof_of hF z 1 ν one_pos hν (ψ ω)
      (ψ ω).continuous.continuousOn).2.1
    refine le_trans ?_ h1
    have h2 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (coarseInv (openSquare z 1) ν (ψ ω))) (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h2
    refine le_trans ?_ h2
    have h3 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (coarseInv (openSquare z 1) ν (ψ ω)) (EuclideanSpace.single j 1)) i
    refine le_trans (le_of_eq ?_) h3
    rw [Matrix.ofLp_toEuclideanCLM]
    simp
  have int : ∀ z i j, Integrable (fun ω => coarseInv (openSquare z 1) ν (ψ ω) i j) P :=
    fun z i j => Integrable.of_bound ((mE i j).comp (mC z)).aestronglyMeasurable ν⁻¹
      (Eventually.of_forall fun ω => bd z ω i j)
  have pos : ∀ i j, ∫ ω, coarseInv (openSquare z 1) ν (ψ ω) i j ∂P =
      ∫ ω, coarseInv (openSquare 0 1) ν (ψ ω) i j ∂P := by
    intro i j
    have h1 := hL φ μ hφ hμ γ hγ Ω P ψ hψ z 0 1 ν ⟨0, by simp⟩ hν
    simp only [Real.one_rpow, mul_one, one_smul] at h1
    exact integral_eq_of_map_eq (mC z).aemeasurable (mC 0).aemeasurable h1 (mE i j)
  -- the rotation
  have rotm : ∀ i j, ∫ ω, coarseInv (openSquare 0 1) ν (ψ ω) i j ∂P =
      ∫ ω, coarseInv (openSquare 0 1) ν (fun x => ψ ω (rot x)) i j ∂P := by
    intro i j
    have h1 := (hI φ μ hφ hμ γ hγ Ω P ψ hψ).2.2.1 rotIso
    have m1 : Measurable fun ω =>
        (ψ ω).comp (rotIso.toContinuousLinearEquiv : C(Plane, Plane)) :=
      (ContinuousMap.continuous_precomp _).measurable.comp mψ
    exact (integral_eq_of_map_eq m1.aemeasurable mψ.aemeasurable h1
      ((mE i j).comp (hC 0 1 ν one_pos hν).measurable)).symm
  have rotv : ∀ ω, coarseInv (openSquare 0 1) ν (fun x => ψ ω (rot x)) = _ := fun ω =>
    hR 1 ν one_pos hν (ψ ω) (ψ ω).continuous.continuousOn
  have sym : ∀ ω, coarseInv (openSquare 0 1) ν (ψ ω) 0 1 =
      coarseInv (openSquare 0 1) ν (ψ ω) 1 0 := fun ω => by
    simpa using (hF 0 1 one_pos ν hν (ψ ω) (memLp_top_of_continuousOn
      (ψ ω).continuous.continuousOn)).2.1.isHermitian.apply 1 0
  have r00 := rotm 0 0
  have r01 := rotm 0 1
  simp only [rotv] at r00 r01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at r00 r01
  rw [integral_neg] at r01
  have s01 := integral_congr_ae (Eventually.of_forall sym) (μ := P)
  have hm : meanInv P (fun ω => ψ ω) ν = 2⁻¹ *
      (∫ ω, coarseInv (openSquare 0 1) ν (ψ ω) 0 0 ∂P +
        ∫ ω, coarseInv (openSquare 0 1) ν (ψ ω) 1 1 ∂P) := by
    rw [meanInv, ← integral_add (int 0 0 0) (int 0 1 1)]
    simp only [Matrix.trace_fin_two]
  intro i j
  refine ⟨int z i j, ?_⟩
  rw [pos, hm]
  fin_cases i <;> fin_cases j <;> simp at r00 r01 s01 ⊢ <;> linarith

/-- (5.4) and the bounds of `c`. -/
theorem MeanInvMonotone.proof_of (hV : ViscosityMonotone.Stmt) (hF : CoarseInvForm.Stmt)
    (hC : InverseContinuous.Stmt) : MeanInvMonotone.Stmt := by
  intro Ω _ P _ ψ hψ y hy
  have hN := CoarseNormBounds.proof_of hF
  set T : ℝ → Ω → ℝ := fun y ω => (coarseInv (openSquare 0 1) y (ψ ω)).trace with hT
  have mT : ∀ y, 0 < y → Measurable (T y) := fun y hy =>
    ((hC 0 1 y one_pos hy).matrix_trace.measurable).comp hψ
  have bd : ∀ y, 0 < y → ∀ ω, 0 < T y ω ∧ T y ω ≤ 2 * y⁻¹ := by
    intro y hy ω
    obtain ⟨a, b, -, c, d⟩ := hN 0 1 y one_pos hy (ψ ω) (ψ ω).continuous.continuousOn
    exact ⟨a.trans_le c, d.trans (by linarith)⟩
  have int : ∀ y, 0 < y → Integrable (T y) P := fun y hy =>
    Integrable.of_bound (mT y hy).aestronglyMeasurable (2 * y⁻¹) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (bd y hy ω).1]; exact (bd y hy ω).2)
  have m : ∀ y, meanInv P (fun ω => ψ ω) y = 2⁻¹ * ∫ ω, T y ω ∂P := fun y => rfl
  have tr : ∀ y, 0 < y → ∀ ω, T y ω =
      responseForm (openSquare 0 1) y (ψ ω) (EuclideanSpace.single 0 1) +
        responseForm (openSquare 0 1) y (ψ ω) (EuclideanSpace.single 1 1) := by
    intro y hy ω
    have h1 := (hF 0 1 one_pos y hy (ψ ω)
      (memLp_top_of_continuousOn (ψ ω).continuous.continuousOn)).1
    rw [← h1, ← h1, hT]
    simp [Matrix.trace_fin_two, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [m]
    refine mul_pos (by norm_num) ((integral_pos_iff_support_of_nonneg (fun ω => (bd y hy ω).1.le)
      (int y hy)).2 ?_)
    have : Function.support (T y) = univ := by
      ext ω; simpa using (bd y hy ω).1.ne'
    rw [this]; simp
  · rw [m]
    have := integral_mono (int y hy) (integrable_const (2 * y⁻¹)) fun ω => (bd y hy ω).2
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  · have ty : 0 < t * y := by positivity
    have mono : ∀ ω, T (t * y) ω ≤ t * T y ω ∧ y * T y ω ≤ t * y * T (t * y) ω := by
      intro ω
      have h := hV 0 1 y (t * y) one_pos hy (le_mul_of_one_le_left hy.le ht) (ψ ω)
        (ψ ω).continuous.continuousOn
      have h0 := h (EuclideanSpace.single 0 1)
      have h1 := h (EuclideanSpace.single 1 1)
      rw [tr y hy, tr _ ty]
      constructor
      · have e : ∀ a b : ℝ, (t * y)⁻¹ * a ≤ y⁻¹ * b → a ≤ t * b := fun a b hab => by
          have := mul_le_mul_of_nonneg_left hab ty.le
          rw [mul_inv_cancel_left₀ ty.ne'] at this
          refine this.trans (le_of_eq (by field_simp))
        linarith [e _ _ h0.1, e _ _ h1.1]
      · linarith [h0.2, h1.2]
    rw [m, m]
    have i1 := integral_mono (int _ ty) ((int y hy).const_mul t) fun ω => (mono ω).1
    have i2 := integral_mono ((int y hy).const_mul y) ((int _ ty).const_mul (t * y))
      fun ω => (mono ω).2
    rw [integral_const_mul] at i1
    rw [integral_const_mul, integral_const_mul] at i2
    constructor <;> linarith

end PlanarASD
