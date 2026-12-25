module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space

/-! Tools for the assembly of Section 5: open squares, their partitions `𝒟_j(S)`, the algebra of
`J`, integrability, and linear combinations in `H¹` and `H¹₀`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.InverseAsm

/-! ## Squares -/

theorem openSquare_eq (z : Plane) (l : ℝ) :
    openSquare z l = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (univ.pi fun i => Ioo (z i - l / 2) (z i + l / 2)) := by
  ext x
  simp only [openSquare, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, abs_lt]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  rw [openSquare_eq]
  exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

theorem measurableSet_openSquare (z : Plane) (l : ℝ) : MeasurableSet (openSquare z l) :=
  (isOpen_openSquare z l).measurableSet

theorem volume_openSquare (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume (openSquare z l) = ENNReal.ofReal (l ^ 2) := by
  rw [openSquare_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp only [Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

theorem volume_openSquare_ne_zero (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume (openSquare z l) ≠ 0 := by
  rw [volume_openSquare z hl]; simpa using hl.ne'

theorem volume_openSquare_ne_top (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume (openSquare z l) ≠ ∞ := by
  rw [volume_openSquare z hl]; exact ENNReal.ofReal_ne_top

theorem volume_real_openSquare (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume.real (openSquare z l) = l ^ 2 := by
  rw [measureReal_def, volume_openSquare z hl, ENNReal.toReal_ofReal (by positivity)]

theorem isFiniteMeasure_square (z : Plane) {l : ℝ} (hl : 0 < l) :
    IsFiniteMeasure (volume.restrict (openSquare z l)) :=
  ⟨by simpa [lt_top_iff_ne_top] using volume_openSquare_ne_top z hl⟩

theorem openSquare_subset_closed (z : Plane) (l : ℝ) : openSquare z l ⊆ closedSquare z l :=
  fun _ h i => (h i).le

theorem closedSquare_eq (z : Plane) (l : ℝ) :
    closedSquare z l = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (univ.pi fun i => Icc (z i - l / 2) (z i + l / 2)) := by
  ext x
  simp only [closedSquare, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem isCompact_closedSquare (z : Plane) (l : ℝ) : IsCompact (closedSquare z l) := by
  rw [closedSquare_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

theorem isBounded_openSquare (z : Plane) (l : ℝ) : Bornology.IsBounded (openSquare z l) :=
  (isCompact_closedSquare z l).isBounded.subset (openSquare_subset_closed z l)

/-- A stream which is continuous on the closed square is bounded on the open one. -/
theorem memLp_top_of_continuousOn {z : Plane} {l : ℝ} {ψ : Plane → ℝ}
    (h : ContinuousOn ψ (closedSquare z l)) : MemLp ψ ∞ (volume.restrict (openSquare z l)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedSquare z l).exists_bound_of_continuousOn h
  refine memLp_top_of_bound ((h.mono (openSquare_subset_closed z l)).aestronglyMeasurable
    (measurableSet_openSquare z l)) C ?_
  filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
  exact hC x (openSquare_subset_closed z l hx)

theorem setAverage_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Plane) {l : ℝ}
    (hl : 0 < l) (f : Plane → E) :
    ⨍ x in openSquare z l, f x = (l ^ 2)⁻¹ • ∫ x in openSquare z l, f x := by
  rw [setAverage_eq, volume_real_openSquare z hl]

/-! ## The partitions -/

section Cells
variable {z : Plane} {l : ℝ} {j : ℕ}

theorem side_pos (hl : 0 < l) (j : ℕ) : 0 < l / 3 ^ j := by positivity

theorem subCentre_apply (z : Plane) (l : ℝ) (j : ℕ) (k : Fin 2 → Fin (3 ^ j)) (i : Fin 2) :
    subCentre z l (3 ^ j) k i = z i - l / 2 + l / 3 ^ j * ((k i : ℝ) + 1 / 2) := by
  simp [subCentre]

theorem mem_cell {k : Fin 2 → Fin (3 ^ j)} {x : Plane} :
    x ∈ cell z l j k ↔ ∀ i, z i - l / 2 + l / 3 ^ j * (k i : ℝ) < x i ∧
      x i < z i - l / 2 + l / 3 ^ j * ((k i : ℝ) + 1) := by
  simp only [cell, openSquare, mem_ofPred_eq, subCentre_apply, abs_lt]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem index_bounds (hl : 0 < l) (k : Fin (3 ^ j)) :
    0 ≤ l / 3 ^ j * (k : ℝ) ∧ l / 3 ^ j * ((k : ℝ) + 1) ≤ l := by
  have h1 : ((k : ℕ) : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast k.2
  refine ⟨by positivity, ?_⟩
  calc l / 3 ^ j * ((k : ℝ) + 1) ≤ l / 3 ^ j * 3 ^ j := by gcongr
    _ = l := by field_simp

theorem closed_cell_subset (hl : 0 < l) (k : Fin 2 → Fin (3 ^ j)) :
    closedSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j) ⊆ closedSquare z l := by
  intro x hx i
  have h := abs_le.1 (hx i)
  rw [subCentre_apply] at h
  obtain ⟨h1, h2⟩ := index_bounds hl (k i)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem cell_subset (hl : 0 < l) (k : Fin 2 → Fin (3 ^ j)) : cell z l j k ⊆ openSquare z l := by
  intro x hx i
  have h := mem_cell.1 hx i
  obtain ⟨h1, h2⟩ := index_bounds hl (k i)
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

theorem cell_disjoint (hl : 0 < l) {k k' : Fin 2 → Fin (3 ^ j)} (h : k ≠ k') :
    Disjoint (cell z l j k) (cell z l j k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  ext i
  have h1 := mem_cell.1 hx i
  have h2 := mem_cell.1 hx' i
  have hp := side_pos hl j
  have a : (k i : ℝ) < (k' i : ℝ) + 1 := by
    have := h1.1.trans h2.2
    exact lt_of_mul_lt_mul_left (by linarith) hp.le
  have b : (k' i : ℝ) < (k i : ℝ) + 1 := by
    have := h2.1.trans h1.2
    exact lt_of_mul_lt_mul_left (by linarith) hp.le
  have a' : (k i : ℕ) < (k' i : ℕ) + 1 := by exact_mod_cast a
  have b' : (k' i : ℕ) < (k i : ℕ) + 1 := by exact_mod_cast b
  omega

theorem measurableSet_cell (k : Fin 2 → Fin (3 ^ j)) : MeasurableSet (cell z l j k) :=
  measurableSet_openSquare _ _

theorem card_index (j : ℕ) : Fintype.card (Fin 2 → Fin (3 ^ j)) = 9 ^ j := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The squares of `𝒟_j(S)` cover `S` up to a null set. -/
theorem iUnion_cell_ae (hl : 0 < l) (j : ℕ) :
    (⋃ k, cell z l j k) =ᵐ[volume] openSquare z l := by
  have hm : MeasurableSet (⋃ k, cell z l j k) := MeasurableSet.iUnion fun _ => measurableSet_cell _
  refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun k => cell_subset hl k) ?_
    hm.nullMeasurableSet (volume_openSquare_ne_top z hl)
  rw [measure_iUnion (fun k k' h => cell_disjoint hl h) fun k => measurableSet_cell k]
  simp only [cell, volume_openSquare _ (side_pos hl j), tsum_fintype, Finset.sum_const,
    Finset.card_univ, card_index, volume_openSquare z hl]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : (9 : ℝ) ^ j = (3 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  rw [this]; field_simp

theorem restrict_square_eq (hl : 0 < l) (j : ℕ) :
    volume.restrict (openSquare z l) = volume.restrict (⋃ k, cell z l j k) :=
  (Measure.restrict_congr_set (iUnion_cell_ae hl j)).symm

theorem integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hl : 0 < l) (j : ℕ)
    {f : Plane → E} (hf : IntegrableOn f (openSquare z l)) :
    ∫ x in openSquare z l, f x = ∑ k, ∫ x in cell z l j k, f x := by
  rw [restrict_square_eq hl j, integral_iUnion_fintype (fun k => measurableSet_cell k)
    (fun k k' h => cell_disjoint hl h) fun k => hf.mono_set (cell_subset hl k)]

theorem average_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hl : 0 < l) (j : ℕ)
    {f : Plane → E} (hf : IntegrableOn f (openSquare z l)) :
    ⨍ x in openSquare z l, f x = ((9 : ℝ) ^ j)⁻¹ • ∑ k, ⨍ x in cell z l j k, f x := by
  simp only [cell]
  simp_rw [setAverage_square _ (side_pos hl j)]
  rw [setAverage_square z hl, integral_cells hl j hf, ← Finset.smul_sum, smul_smul]
  congr 1
  have : (9 : ℝ) ^ j = (3 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]; field_simp

theorem cellMean_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hl : 0 < l)
    (g : Plane → E) {k : Fin 2 → Fin (3 ^ j)} {x : Plane} (hx : x ∈ cell z l j k) :
    cellMean z l j g x = ⨍ y in cell z l j k, g y := by
  rw [cellMean, Finset.sum_eq_single k]
  · rw [indicator_of_mem hx]
  · intro k' _ hk
    exact indicator_of_notMem (fun h => Set.disjoint_left.1 (cell_disjoint hl hk) h hx) _
  · simp

/-- A function of `Π_j g` on `S` is integrated as a finite sum. -/
theorem integrableOn_comp_cellMean {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (hl : 0 < l) (j : ℕ) (g : Plane → E)
    (G : E → F) : IntegrableOn (fun x => G (cellMean z l j g x)) (openSquare z l) := by
  rw [IntegrableOn, restrict_square_eq hl j, ← IntegrableOn, integrableOn_finite_iUnion]
  intro k
  refine IntegrableOn.congr_fun (f := fun _ => G (⨍ y in cell z l j k, g y))
    (integrableOn_const (volume_openSquare_ne_top _ (side_pos hl j)))
    (fun x hx => ?_) (measurableSet_cell k)
  simp only [cellMean_of_mem hl g hx]

theorem average_comp_cellMean {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hl : 0 < l) (j : ℕ)
    (g : Plane → E) (G : E → F) :
    ⨍ x in openSquare z l, G (cellMean z l j g x) =
      ((9 : ℝ) ^ j)⁻¹ • ∑ k, G (⨍ y in cell z l j k, g y) := by
  rw [average_cells hl j (integrableOn_comp_cellMean hl j g G)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setAverage_congr_fun (measurableSet_cell k)
    (g := fun _ => G (⨍ y in cell z l j k, g y))
    (Eventually.of_forall fun x hx => by simp only [cellMean_of_mem hl g hx])]
  exact setAverage_const (volume_openSquare_ne_zero _ (side_pos hl j))
    (volume_openSquare_ne_top _ (side_pos hl j)) _

theorem subCentre_zero (z : Plane) (l : ℝ) (k : Fin 2 → Fin (3 ^ 0)) :
    subCentre z l (3 ^ 0) k = z := by
  ext i
  have h : (k i : ℕ) = 0 := by have := (k i).2; omega
  rw [subCentre_apply, h]; simp; ring

theorem cell_zero (z : Plane) (l : ℝ) (k : Fin 2 → Fin (3 ^ 0)) :
    cell z l 0 k = openSquare z l := by
  rw [cell, subCentre_zero]; simp

end Cells

/-! ## The rotation and the flux -/

theorem norm_rot (x : Plane) : ‖rot x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, rot, Fin.sum_univ_two, add_comm]

theorem rot_add (x y : Plane) : rot (x + y) = rot x + rot y := by
  ext i; fin_cases i
  · simp [rot]; ring
  · simp [rot]

theorem rot_smul (c : ℝ) (x : Plane) : rot (c • x) = c • rot x := by
  ext i; fin_cases i <;> simp [rot]

theorem rot_neg (x : Plane) : rot (-x) = -rot x := by
  ext i; fin_cases i <;> simp [rot]

theorem rot_sub (x y : Plane) : rot (x - y) = rot x - rot y := by
  rw [sub_eq_add_neg, rot_add, rot_neg, sub_eq_add_neg]

theorem continuous_rot : Continuous rot := by
  unfold rot
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]; fun_prop

theorem inner_rot_left (x y : Plane) : ⟪rot x, y⟫ = -⟪rot y, x⟫ := by
  simp [PiLp.inner_apply, rot, Fin.sum_univ_two]; ring

theorem norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem inner_eq (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

@[simp] theorem rot_zero' (x : Plane) : rot x 0 = -x 1 := by simp [rot]

@[simp] theorem rot_one' (x : Plane) : rot x 1 = x 0 := by simp [rot]

section L2
variable {κ : Measure Plane} {p q : Plane → Plane} {ψ : Plane → ℝ}

theorem memLp_rot (hp : MemLp p 2 κ) : MemLp (fun x => rot (p x)) 2 κ :=
  hp.of_le (continuous_rot.comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (Eventually.of_forall fun x => (norm_rot (p x)).le)

theorem memLp_stream (hψ : MemLp ψ ∞ κ) (hp : MemLp p 2 κ) :
    MemLp (fun x => ψ x • rot (p x)) 2 κ := hψ.smul (r := 2) (memLp_rot hp)

theorem memLp_flux {ν : ℝ} (hψ : MemLp ψ ∞ κ) (hp : MemLp p 2 κ) : MemLp (flux ν ψ p) 2 κ :=
  (hp.const_smul ν).add (memLp_stream hψ hp)

theorem integrable_inner (hp : MemLp p 2 κ) (hq : MemLp q 2 κ) :
    Integrable (fun x => ⟪p x, q x⟫) κ := by
  refine (MemLp.integrable_mul (p := 2) (q := 2) hp.norm hq.norm).mono'
    (hp.aestronglyMeasurable.inner hq.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  exact norm_inner_le_norm (𝕜 := ℝ) (p x) (q x)

theorem integrable_sq (hp : MemLp p 2 κ) : Integrable (fun x => ‖p x‖ ^ 2) κ :=
  hp.integrable_norm_pow (by norm_num)

theorem memLp_coord (hp : MemLp p 2 κ) (i : Fin 2) : MemLp (fun x => p x i) 2 κ :=
  hp.of_le ((by fun_prop : Continuous fun y : Plane => y i).comp_aestronglyMeasurable
    hp.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (p x) i)

end L2

/-! ## Test functions and linear combinations -/

section Linear
variable {U : Set Plane} {u v : Plane → ℝ} {p q : Plane → Plane}

theorem test_memLp {φ : Plane → ℝ} (hφ : IsTest U φ) : MemLp φ 2 (volume.restrict U) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact).restrict U

theorem test_memLp_fderiv {φ : Plane → ℝ} (hφ : IsTest U φ) (e : Plane) :
    MemLp (fun x => fderiv ℝ φ x e) 2 (volume.restrict U) :=
  (Continuous.memLp_of_hasCompactSupport
    ((hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφ.compact.fderiv_apply (𝕜 := ℝ) e)).restrict U

theorem test_memLp_grad {φ : Plane → ℝ} (hφ : IsTest U φ) :
    MemLp (∇ φ) 2 (volume.restrict U) := by
  refine MemLp.restrict U (Continuous.memLp_of_hasCompactSupport
    ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hφ.contDiff.continuous_fderiv (by simp))) ?_)
  exact (hφ.compact.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm)
    (map_zero _)

theorem IsH1.lin (h : IsH1 U u p) (h' : IsH1 U v q) (a b : ℝ) :
    IsH1 U (a • u + b • v) (a • p + b • q) where
  memLp := (h.memLp.const_smul a).add (h'.memLp.const_smul b)
  gradMemLp := (h.gradMemLp.const_smul a).add (h'.gradMemLp.const_smul b)
  weakGrad φ hφ i := by
    set e : Plane := EuclideanSpace.single i 1
    have e1 : ∀ x, (a • u + b • v) x * fderiv ℝ φ x e =
        a * (u x * fderiv ℝ φ x e) +
          b * (v x * fderiv ℝ φ x e) := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : ∀ x, (a • p + b • q) x i * φ x = a * (p x i * φ x) + b * (q x i * φ x) := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have i1 : Integrable (fun x => u x * fderiv ℝ φ x e) (volume.restrict U) :=
      h.memLp.integrable_mul (test_memLp_fderiv hφ e)
    have i2 : Integrable (fun x => v x * fderiv ℝ φ x e) (volume.restrict U) :=
      h'.memLp.integrable_mul (test_memLp_fderiv hφ e)
    have i3 : Integrable (fun x => p x i * φ x) (volume.restrict U) :=
      (memLp_coord h.gradMemLp i).integrable_mul (test_memLp hφ)
    have i4 : Integrable (fun x => q x i * φ x) (volume.restrict U) :=
      (memLp_coord h'.gradMemLp i).integrable_mul (test_memLp hφ)
    simp only [e1, e2]
    rw [integral_add (i1.const_mul a) (i2.const_mul b),
      integral_add (i3.const_mul a) (i4.const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, h.weakGrad φ hφ i, h'.weakGrad φ hφ i]
    ring

theorem IsTest.lin {φ χ : Plane → ℝ} (h : IsTest U φ) (h' : IsTest U χ) (a b : ℝ) :
    IsTest U (a • φ + b • χ) where
  contDiff := (h.contDiff.const_smul a).add (h'.contDiff.const_smul b)
  compact := (h.compact.smul_left (f := fun _ => a)).add (h'.compact.smul_left (f := fun _ => b))
  support := (tsupport_add _ _).trans (union_subset
    ((tsupport_smul_subset_right (fun _ => a) φ).trans h.support)
    ((tsupport_smul_subset_right (fun _ => b) χ).trans h'.support))

theorem grad_lin {φ χ : Plane → ℝ} (h : IsTest U φ) (h' : IsTest U χ) (a b : ℝ) (x : Plane) :
    ∇ (a • φ + b • χ) x = a • ∇ φ x + b • ∇ χ x := by
  have d := (h.contDiff.differentiable (by simp)) x
  have d' := (h'.contDiff.differentiable (by simp)) x
  simp only [gradient]
  rw [fderiv_add (d.const_smul a) (d'.const_smul b), fderiv_const_smul d, fderiv_const_smul d']
  simp

theorem tendsto_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Measure Plane}
    {f g : ℕ → Plane → E} {f₀ g₀ : Plane → E} 
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 κ) atTop (𝓝 0))
    (h' : Tendsto (fun n => eLpNorm (fun x => g n x - g₀ x) 2 κ) atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun n => eLpNorm (fun x => (a • f n x + b • g n x) - (a • f₀ x + b • g₀ x)) 2 κ)
      atTop (𝓝 0) := by
  have key : ∀ n, eLpNorm (fun x => (a • f n x + b • g n x) - (a • f₀ x + b • g₀ x)) 2 κ ≤
      ‖a‖ₑ * eLpNorm (fun x => f n x - f₀ x) 2 κ + ‖b‖ₑ * eLpNorm (fun x => g n x - g₀ x) 2 κ := by
    intro n
    have e : (fun x => (a • f n x + b • g n x) - (a • f₀ x + b • g₀ x)) =
        a • (fun x => f n x - f₀ x) + b • fun x => g n x - g₀ x := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
    rw [e, ← eLpNorm_const_smul, ← eLpNorm_const_smul]
    exact eLpNorm_add_le one_le_two
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) key
  simpa using (ENNReal.Tendsto.const_mul h (Or.inr enorm_ne_top)).add
    (ENNReal.Tendsto.const_mul h' (Or.inr enorm_ne_top))

theorem IsH10.lin (h : IsH10 U u p) (h' : IsH10 U v q) (a b : ℝ) :
    IsH10 U (a • u + b • v) (a • p + b • q) where
  toIsH1 := IsH1.lin h.toIsH1 h'.toIsH1 a b
  approx := by
    obtain ⟨φ, h1, h2, h3⟩ := h.approx
    obtain ⟨χ, h1', h2', h3'⟩ := h'.approx
    refine ⟨fun n => a • φ n + b • χ n, fun n => IsTest.lin (h1 n) (h1' n) a b, ?_, ?_⟩
    · exact tendsto_lin h2 h2' a b
    · simp only [fun n x => grad_lin (h1 n) (h1' n) a b x]
      exact tendsto_lin h3 h3' a b

/-- A test function belongs to `H¹₀`. -/
theorem IsTest.isH10 {φ : Plane → ℝ} (hφ : IsTest U φ) : IsH10 U φ (∇ φ) where
  memLp := test_memLp hφ
  gradMemLp := test_memLp_grad hφ
  weakGrad χ hχ i := by
    set e : Plane := EuclideanSpace.single i 1
    have hd := hφ.contDiff.differentiable (by simp)
    have hd' := hχ.contDiff.differentiable (by simp)
    have off : ∀ x ∉ U, χ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hχ.support h)
    have off' : ∀ x ∉ U, fderiv ℝ χ x e = 0 := fun x hx => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hχ.support h)]; rfl
    have hg : ∀ x, ∇ φ x i = fderiv ℝ φ x e := fun x => by
      have h1 : ⟪∇ φ x, e⟫ = fderiv ℝ φ x e := by
        simp [gradient]
      rw [← h1, EuclideanSpace.inner_single_right]; simp
    simp only [hg]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [off' x hx, mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [off x hx, mul_zero]]
    have m1 : MemLp φ 2 volume :=
      hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact
    have m2 : MemLp χ 2 volume :=
      hχ.contDiff.continuous.memLp_of_hasCompactSupport hχ.compact
    have m3 : MemLp (fun x => fderiv ℝ φ x e) 2 volume := Continuous.memLp_of_hasCompactSupport
      ((hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφ.compact.fderiv_apply (𝕜 := ℝ) e)
    have m4 : MemLp (fun x => fderiv ℝ χ x e) 2 volume := Continuous.memLp_of_hasCompactSupport
      ((hχ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hχ.compact.fderiv_apply (𝕜 := ℝ) e)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (m3.integrable_mul m2)
      (m1.integrable_mul m4) (m1.integrable_mul m2) (fun x _ => hd x) fun x _ => hd' x
  approx := ⟨fun _ => φ, fun _ => hφ, by simp, by simp⟩

/-- A field in `L²` that is orthogonal to the gradients of test functions is orthogonal to the
gradients of all functions in `H¹₀`. -/
theorem inner_H10_eq_zero {g : Plane → Plane} (hg : MemLp g 2 (volume.restrict U))
    (h0 : ∀ φ, IsTest U φ → ∫ x in U, ⟪g x, ∇ φ x⟫ = 0) (h : IsH10 U u p) :
    ∫ x in U, ⟪g x, p x⟫ = 0 := by
  obtain ⟨φ, h1, -, h3⟩ := h.approx
  have hp := h.gradMemLp
  have key : ∀ {r : Plane → Plane} (hr : MemLp r 2 (volume.restrict U)),
      ∫ x in U, ⟪g x, r x⟫ = ⟪hg.toLp g, hr.toLp r⟫ := by
    intro r hr
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hr.coeFn_toLp] with x a b
    rw [a, b]
  have ht : Tendsto (fun n => (test_memLp_grad (h1 n)).toLp (∇ (φ n))) atTop
      (𝓝 (hp.toLp p)) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 h3
  have hl : Tendsto (fun n => ⟪hg.toLp g, (test_memLp_grad (h1 n)).toLp (∇ (φ n))⟫) atTop
      (𝓝 ⟪hg.toLp g, hp.toLp p⟫) := tendsto_const_nhds.inner ht
  rw [key hp]
  refine tendsto_nhds_unique hl ?_
  simp only [← key, h0 _ (h1 _)]
  exact tendsto_const_nhds

end Linear

end PlanarASD.InverseAsm
