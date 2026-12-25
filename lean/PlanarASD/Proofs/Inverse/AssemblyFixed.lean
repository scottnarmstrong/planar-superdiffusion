module

public import PlanarASD.Proofs.Inverse.AssemblyVariational
public import PlanarASD.Statements.Inverse.Elementary
public import PlanarASD.Statements.Inverse.Sources
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Assembly of the properties of `C_ν(S)` for one stream: Lemma 5.3, subadditivity
(Lemma 5.2), (5.6) and the bounds of `B_ν` and `K_ν` (§5.3). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace InverseAsm

/-! ## The operator norm of a positive matrix -/

theorem inner_toEuclideanCLM (C : Matrix (Fin 2) (Fin 2) ℝ) (x y : Plane) :
    ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C y⟫ = x.ofLp ⬝ᵥ C.mulVec y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  simp

theorem form_le_norm (C : Matrix (Fin 2) (Fin 2) ℝ) (e : Plane) :
    e.ofLp ⬝ᵥ C.mulVec e.ofLp ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C‖ * ‖e‖ ^ 2 := by
  rw [← inner_toEuclideanCLM]
  calc _ ≤ ‖e‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C e‖ := real_inner_le_norm _ _
    _ ≤ ‖e‖ * (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C‖ * ‖e‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

theorem coarseNorm_nonneg (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) : 0 ≤ coarseNorm U ν ψ :=
  norm_nonneg _

theorem norm_le_of_form {C : Matrix (Fin 2) (Fin 2) ℝ} (hs : C 0 1 = C 1 0) {t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ e : Plane, 0 ≤ e.ofLp ⬝ᵥ C.mulVec e.ofLp)
    (h : ∀ e : Plane, e.ofLp ⬝ᵥ C.mulVec e.ofLp ≤ t * ‖e‖ ^ 2) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C‖ ≤ t := by
  have polar : ∀ x y : Plane, 4 * (x.ofLp ⬝ᵥ C.mulVec y.ofLp) =
      (x + y).ofLp ⬝ᵥ C.mulVec (x + y).ofLp - (x - y).ofLp ⬝ᵥ C.mulVec (x - y).ofLp := by
    intro x y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply, hs]
    ring
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  set y := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C x with hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, norm_zero]; positivity
  rcases eq_or_ne x 0 with h2 | h2
  · rw [h2, map_zero] at hy; exact absurd hy h1
  have py : 0 < ‖y‖ := norm_pos_iff.2 h1
  have px : 0 < ‖x‖ := norm_pos_iff.2 h2
  set w : Plane := (‖x‖ / ‖y‖) • y with hw
  have nw : ‖w‖ = ‖x‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have e1 : w.ofLp ⬝ᵥ C.mulVec x.ofLp = ‖x‖ * ‖y‖ := by
    rw [← inner_toEuclideanCLM, ← hy, hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have e2 := polar w x
  have e3 : ‖w + x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by rw [nw]; linarith)) 2
  have e4 := (h (w + x)).trans (mul_le_mul_of_nonneg_left e3 ht)
  have e5 := h0 (w - x)
  rw [e1] at e2
  have e6 : ‖x‖ * ‖y‖ ≤ ‖x‖ * (t * ‖x‖) := by nlinarith
  exact le_of_mul_le_mul_left e6 px

/-! ## Sums with the weights -/

theorem hasSum_scaleWeight : HasSum scaleWeight (9 / 4) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
  have h2 := hasSum_geometric_of_norm_lt_one (ξ := (3 : ℝ)⁻¹) (by norm_num)
  have h3 := h1.add h2
  convert h3 using 1
  · ext j; simp only [scaleWeight]; ring
  · norm_num

theorem scaleWeight_pos (j : ℕ) : 0 < scaleWeight j := by unfold scaleWeight; positivity

theorem summable_weight {a : ℕ → ℝ} {M : ℝ} (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ M) :
    Summable (fun j => scaleWeight j * a j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (scaleWeight_pos j).le (h0 j))
    (fun j => mul_le_mul_of_nonneg_left (h1 j) (scaleWeight_pos j).le)
    (hasSum_scaleWeight.summable.mul_right M)

theorem tsum_weight_le {a : ℕ → ℝ} {M : ℝ} (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ M) :
    ∑' j, scaleWeight j * a j ≤ 9 / 4 * M := by
  rw [← (hasSum_scaleWeight.mul_right M).tsum_eq]
  exact (summable_weight h0 h1).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (h1 j) (scaleWeight_pos j).le)
    (hasSum_scaleWeight.summable.mul_right M)

theorem le_tsum_weight {a : ℕ → ℝ} {M : ℝ} (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ M) :
    a 0 ≤ ∑' j, scaleWeight j * a j := by
  have := (summable_weight h0 h1).le_tsum 0 fun j _ => mul_nonneg (scaleWeight_pos j).le (h0 j)
  simpa [scaleWeight] using this

/-! ## Solutions in smaller squares and multiples of solutions -/

theorem sol_restrict (hR : H1Restrict.Stmt) (hE : H10Extend.Stmt) {U V : Set Plane} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) {ν : ℝ} {ψ f u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakSolution U ν ψ f u p) : IsWeakSolution V ν ψ f u p where
  toIsH1 := hR U V hV hVU u p h.toIsH1
  eqn w r hw := by
    have h1 := h.eqn _ _ (hE V U hV hU hVU w r hw)
    have e1 : ∀ x, ⟪flux ν ψ p x, V.indicator r x⟫ =
        V.indicator (fun x => ⟪flux ν ψ p x, r x⟫) x := fun x => by
      by_cases hx : x ∈ V <;> simp [hx]
    have e2 : ∀ x, f x * V.indicator w x = V.indicator (fun x => f x * w x) x := fun x => by
      by_cases hx : x ∈ V <;> simp [hx]
    simp only [e1, e2] at h1
    rwa [setIntegral_indicator hV.measurableSet, setIntegral_indicator hV.measurableSet,
      inter_eq_self_of_subset_right hVU] at h1

theorem sol_smul {U : Set Plane} {ν : ℝ} {ψ u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakSolution U ν ψ 0 u p) (t : ℝ) : IsWeakSolution U ν ψ 0 (t • u) (t • p) where
  toIsH1 := by simpa using IsH1.lin h.toIsH1 h.toIsH1 t 0
  eqn w r hw := by
    have h1 := h.eqn w r hw
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h1 ⊢
    have : ∀ x, ⟪flux ν ψ (t • p) x, r x⟫ = t * ⟪flux ν ψ p x, r x⟫ := fun x => by
      simp only [flux, inner_eq, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rot_zero', rot_one']
      ring
    simp only [this]
    rw [integral_const_mul, h1, mul_zero]

/-- The matrix does not change if the stream changes by a constant in the square. -/
theorem coarseInv_congr (hC : ConstantSkew.Stmt) {z : Plane} {l ν : ℝ} {ψ ψ' : Plane → ℝ}
    (hψ : MemLp ψ ∞ (volume.restrict (openSquare z l))) {a : ℝ}
    (h : ∀ x ∈ openSquare z l, ψ' x = ψ x + a) :
    coarseInv (openSquare z l) ν ψ' = coarseInv (openSquare z l) ν ψ := by
  have key : ∀ u p, IsH1 (openSquare z l) u p → ∀ w r, IsH10 (openSquare z l) w r →
      ∫ x in openSquare z l, ⟪flux ν ψ' p x, r x⟫ =
        ∫ x in openSquare z l, ⟪flux ν ψ p x, r x⟫ := by
    intro u p hu w r hw
    have h1 := hC _ (isOpen_openSquare z l) u w p r hu hw
    have i1 := integrable_inner (memLp_flux (ν := ν) hψ hu.gradMemLp) hw.gradMemLp
    have i2 := integrable_inner (memLp_rot hu.gradMemLp) hw.gradMemLp
    have e : ∀ x ∈ openSquare z l, ⟪flux ν ψ' p x, r x⟫ =
        ⟪flux ν ψ p x, r x⟫ + a * ⟪rot (p x), r x⟫ := fun x hx => by
      simp only [flux, h x hx, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [setIntegral_congr_fun (measurableSet_openSquare z l) e, integral_add i1 (i2.const_mul a),
      integral_const_mul, h1, mul_zero, add_zero]
  have hv : ∀ e, responseValues (openSquare z l) ν ψ' e =
      responseValues (openSquare z l) ν ψ e := by
    intro e
    ext m
    constructor
    · rintro ⟨u, p, hu, rfl⟩
      exact ⟨u, p, ⟨hu.toIsH1, fun w r hw => by
        rw [← key u p hu.toIsH1 w r hw, hu.eqn w r hw]⟩, rfl⟩
    · rintro ⟨u, p, hu, rfl⟩
      exact ⟨u, p, ⟨hu.toIsH1, fun w r hw => by
        rw [key u p hu.toIsH1 w r hw, hu.eqn w r hw]⟩, rfl⟩
  ext i j
  simp only [coarseInv, responseForm, hv]

theorem continuousOn_cell {z : Plane} {l : ℝ} (hl : 0 < l) {ψ : Plane → ℝ}
    (hψ : ContinuousOn ψ (closedSquare z l)) {j : ℕ} (k : Fin 2 → Fin (3 ^ j)) :
    ContinuousOn ψ (closedSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j)) :=
  hψ.mono (closed_cell_subset hl k)

end InverseAsm

/-- Lemma 5.3, a constant in the stream. -/
theorem ConstantInvariance.proof_of (hC : ConstantSkew.Stmt) : ConstantInvariance.Stmt :=
  fun _ _ _ _ _ _ hψ _ => coarseInv_congr hC (memLp_top_of_continuousOn hψ) fun _ _ => rfl

/-- §5.1, only the increments in the closed square matter. -/
theorem InverseLocal.proof_of (hC : ConstantSkew.Stmt) : InverseLocal.Stmt := by
  intro z l ν hl hν f g h
  refine coarseInv_congr hC (a := f z - g z)
    (memLp_top_of_continuousOn g.continuous.continuousOn) fun x hx => ?_
  linarith [h x (openSquare_subset_closed z l hx)]

/-- Lemma 5.3, the bounds of the norm. -/
theorem CoarseNormBounds.proof_of (hF : CoarseInvForm.Stmt) : CoarseNormBounds.Stmt := by
  intro z l ν hl hν ψ hψ
  obtain ⟨h1, h2, h3⟩ := hF z l hl ν hν ψ (memLp_top_of_continuousOn hψ)
  set C := coarseInv (openSquare z l) ν ψ with hC
  have hs : C 0 1 = C 1 0 := by simpa using h2.isHermitian.apply 1 0
  have h0 : ∀ e : Plane, 0 ≤ e.ofLp ⬝ᵥ C.mulVec e.ofLp := fun e => by
    simpa using h2.posSemidef.dotProduct_mulVec_nonneg e.ofLp
  have hle : ∀ e : Plane, e.ofLp ⬝ᵥ C.mulVec e.ofLp ≤ ν⁻¹ * ‖e‖ ^ 2 := fun e => by
    have := h3.dotProduct_mulVec_nonneg e.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
    have e1 : e.ofLp ⬝ᵥ e.ofLp = ‖e‖ ^ 2 := by
      rw [norm_sq_eq]; simp [dotProduct, Fin.sum_univ_two]; ring
    rw [e1] at this; linarith
  have f0 : (EuclideanSpace.single 0 1 : Plane).ofLp ⬝ᵥ
      C.mulVec (EuclideanSpace.single 0 1 : Plane).ofLp = C 0 0 := by
    simp [Matrix.mulVec, dotProduct]
  have f1 : (EuclideanSpace.single 1 1 : Plane).ofLp ⬝ᵥ
      C.mulVec (EuclideanSpace.single 1 1 : Plane).ofLp = C 1 1 := by
    simp [Matrix.mulVec, dotProduct]
  have g0 := form_le_norm C (EuclideanSpace.single 0 1)
  have g1 := form_le_norm C (EuclideanSpace.single 1 1)
  rw [f0] at g0
  rw [f1] at g1
  simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at g0 g1
  have ht : C.trace = C 0 0 + C 1 1 := by rw [Matrix.trace_fin_two]
  refine ⟨h2.diag_pos.trans_le g0, norm_le_of_form hs (by positivity) h0 hle,
    fun e => ?_, ?_, ?_⟩
  · rw [← h1 e]; exact form_le_norm C e
  · refine norm_le_of_form hs h2.posSemidef.trace_nonneg h0 fun e => ?_
    have h4 := h0 (rot e)
    rw [ht, norm_sq_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot_zero', rot_one', hs] at h4 ⊢
    nlinarith
  · rw [ht]; change _ ≤ 2 * ‖_‖; linarith

/-- Lemma 5.3, (5.3): the mean of the gradient of a solution. -/
theorem MeanResponse.proof_of (hA : ResponseAttained.Stmt) (hN : CoarseNormBounds.Stmt) :
    MeanResponse.Stmt := by
  intro z l ν hl hν ψ hψ u p hu
  set b := ⨍ x in openSquare z l, p x with hb
  set E := ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 with hE
  set N := coarseNorm (openSquare z l) ν ψ with hN'
  obtain ⟨n0, -, n1, -, -⟩ := hN z l ν hl hν ψ hψ
  have key : ∀ t : ℝ, 0 ≤ E * (t * t) + (-2 * ‖b‖ ^ 2) * t + N * ‖b‖ ^ 2 := by
    intro t
    have h1 := (hA z l hl ν hν ψ (memLp_top_of_continuousOn hψ) b).1.2
      ⟨_, _, sol_smul hu t, rfl⟩
    have h2 := h1.trans (n1 b)
    have e1 : ⨍ x in openSquare z l, (t • p) x = t • b := by
      simp only [Pi.smul_apply]
      rw [setAverage_eq, integral_smul, smul_comm, ← setAverage_eq]
    have e2 : ⨍ x in openSquare z l, ‖(t • p) x‖ ^ 2 =
        t ^ 2 * ⨍ x in openSquare z l, ‖p x‖ ^ 2 := by
      rw [← average_const_mul]
      congr 1; ext x
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e1, e2, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    rw [hE]; linarith
  have h3 := discrim_le_zero key
  rw [discrim] at h3
  rcases eq_or_ne b 0 with h0 | h0
  · rw [h0, norm_zero]
    have : 0 ≤ E := by
      rw [hE, setAverage_square z hl]
      exact mul_nonneg hν.le (smul_nonneg (by positivity)
        (integral_nonneg fun x => by positivity))
    simpa using mul_nonneg n0.le this
  · have : 0 < ‖b‖ ^ 2 := by positivity
    nlinarith

/-- Lemma 5.2, subadditivity. -/
theorem Subadditive.proof_of (hR : H1Restrict.Stmt) (hE : H10Extend.Stmt)
    (hA : ResponseAttained.Stmt) (hF : CoarseInvForm.Stmt) : Subadditive.Stmt := by
  intro z l ν hl hν ψ hψ j
  have hψ' := memLp_top_of_continuousOn hψ
  have hN := CoarseNormBounds.proof_of hF
  have form : ∀ e : Plane, responseForm (openSquare z l) ν ψ e ≤
      ((9 : ℝ) ^ j)⁻¹ * ∑ k, responseForm (cell z l j k) ν ψ e := by
    intro e
    have : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_square z hl
    obtain ⟨-, u, p, hu, a1, a2⟩ := hA z l hl ν hν ψ hψ' e
    have e1 : responseForm (openSquare z l) ν ψ e = 2 * ⟪e, ⨍ x in openSquare z l, p x⟫ -
        ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 := by rw [a1, a2]; ring
    rw [e1, average_cells hl j (hu.gradMemLp.integrable one_le_two),
      average_cells hl j (integrable_sq hu.gradMemLp), inner_smul_right, inner_sum, smul_eq_mul]
    have e2 : ∀ k, 2 * ⟪e, ⨍ x in cell z l j k, p x⟫ - ν * ⨍ x in cell z l j k, ‖p x‖ ^ 2 ≤
        responseForm (cell z l j k) ν ψ e := fun k =>
      (hA _ _ (side_pos hl j) ν hν ψ (memLp_top_of_continuousOn (continuousOn_cell hl hψ k))
        e).1.2 ⟨u, p, sol_restrict hR hE (isOpen_openSquare z l) (isOpen_openSquare _ _)
          (cell_subset hl k) hu, rfl⟩
    have e3 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k)
      (by positivity : 0 ≤ ((9 : ℝ) ^ j)⁻¹)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e3
    linarith
  refine ⟨form, ?_⟩
  obtain ⟨h1, h2, -⟩ := hF z l hl ν hν ψ hψ'
  refine norm_le_of_form (by simpa using h2.isHermitian.apply 1 0) ?_
    (fun e => by simpa using h2.posSemidef.dotProduct_mulVec_nonneg e.ofLp) fun e => ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  · rw [h1 e, mul_assoc, Finset.sum_mul]
    refine (form e).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
      (by positivity))
    exact (hN _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)).2.2.1 e

/-- (5.6): the means of the gradient of a solution on the squares of `𝒟_j(S)`. -/
theorem CellMeans.proof_of (hR : H1Restrict.Stmt) (hE : H10Extend.Stmt) (hM : MeanResponse.Stmt) :
    CellMeans.Stmt := by
  intro z l ν hl hν ψ hψ u p hu j
  rw [average_comp_cellMean hl j p fun y => ‖y‖ ^ 2,
    average_cells hl j (integrable_sq hu.gradMemLp), smul_eq_mul, smul_eq_mul]
  have h1 : ∀ k, ‖⨍ y in cell z l j k, p y‖ ^ 2 ≤
      (⨆ k, coarseNorm (cell z l j k) ν ψ) * (ν * ⨍ x in cell z l j k, ‖p x‖ ^ 2) := by
    intro k
    refine (hM _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k) u p
      (sol_restrict hR hE (isOpen_openSquare z l) (isOpen_openSquare _ _)
        (cell_subset hl k) hu)).trans ?_
    refine mul_le_mul_of_nonneg_right (le_ciSup (f := fun k => coarseNorm (cell z l j k) ν ψ)
      (Set.finite_range _).bddAbove k) (mul_nonneg hν.le ?_)
    rw [setAverage_square _ (side_pos hl j)]
    exact smul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k)
    (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The series `B_ν(S)` and `K_ν(S)` converge, with bounds, and are the same for `-ψ`, §5.3. -/
theorem BKBounds.proof_of (hN : CoarseNormBounds.Stmt) (hS : SignSymmetry.Stmt) :
    BKBounds.Stmt := by
  have b0 : ∀ (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ) (j : ℕ),
      0 ≤ ⨆ k, √(coarseNorm (cell z l j k) ν ψ) := fun z l ν ψ j =>
    Real.iSup_nonneg fun k => Real.sqrt_nonneg _
  have b1 : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → ∀ j : ℕ,
      ⨆ k, √(coarseNorm (cell z l j k) ν ψ) ≤ √ν⁻¹ := fun z l ν hl hν ψ hψ j =>
    ciSup_le fun k => Real.sqrt_le_sqrt
      (hN _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)).2.1
  have B0 : ∀ (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ), 0 ≤ cellSumB z l ν ψ := fun z l ν ψ =>
    tsum_nonneg fun j => mul_nonneg (scaleWeight_pos j).le (b0 z l ν ψ j)
  have B1 : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → cellSumB z l ν ψ ≤ 9 / 4 * √ν⁻¹ :=
    fun z l ν hl hν ψ hψ => tsum_weight_le (b0 z l ν ψ) (b1 z l ν hl hν ψ hψ)
  have Bs : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) →
      cellSumB z l ν (fun x => -ψ x) = cellSumB z l ν ψ := fun z l ν hl hν ψ hψ => by
    refine tsum_congr fun j => congrArg (scaleWeight j * ·) (iSup_congr fun k => ?_)
    have h1 := hS _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)
    rw [coarseNorm, coarseNorm, cell, h1]
  intro z l ν hl hν ψ hψ
  have c0 : ∀ j : ℕ, 0 ≤ ⨆ k, cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ := fun j =>
    Real.iSup_nonneg fun k => B0 _ _ _ _
  have c1 : ∀ j : ℕ, ⨆ k, cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ ≤ 9 / 4 * √ν⁻¹ :=
    fun j => ciSup_le fun k => B1 _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)
  refine ⟨summable_weight (b0 z l ν ψ) (b1 z l ν hl hν ψ hψ), summable_weight c0 c1, ?_, ?_,
    B1 z l ν hl hν ψ hψ, ?_, Bs z l ν hl hν ψ hψ, ?_⟩
  · refine le_trans (le_of_eq ?_) (le_tsum_weight (b0 z l ν ψ) (b1 z l ν hl hν ψ hψ))
    simp only [cell_zero, ciSup_const]
  · refine le_trans (le_of_eq ?_) (le_tsum_weight c0 c1)
    have h1 : ∀ k : Fin 2 → Fin (3 ^ 0),
        cellSumB (subCentre z l (3 ^ 0) k) (l / 3 ^ 0) ν ψ = cellSumB z l ν ψ := fun k => by
      rw [subCentre_zero, pow_zero, div_one]
    rw [iSup_congr h1, ciSup_const]
  · refine (tsum_weight_le c0 c1).trans (le_of_eq (by ring))
  · exact tsum_congr fun j => congrArg (scaleWeight j * ·) <| iSup_congr fun k =>
      Bs _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)

end PlanarASD
