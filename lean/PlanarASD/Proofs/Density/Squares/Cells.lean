module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost
public import Mathlib.MeasureTheory.Function.L2Space
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Tools for `ExitAbsorb.Stmt`, proof of Lemma 12.7: a square divided into
`N²` mesh squares, each of which is divided again and again into nine, and the splitting of
`∫ G · p` into the scales by the means on these squares. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Squares

/-! ## The squares -/

/-- The index of a square of level `i`: one of `N²` squares, then `i` times one of nine. -/
abbrev SubIndex (N i : ℕ) : Type := (Fin 2 → Fin N) × (Fin i → Fin 2 → Fin (3 ^ 1))

/-- A square of level `i` and one of its nine parts. -/
def childEquiv (N i : ℕ) : SubIndex N i × (Fin 2 → Fin (3 ^ 1)) ≃ SubIndex N (i + 1) where
  toFun q := (q.1.1, Fin.snoc (α := fun _ => Fin 2 → Fin (3 ^ 1)) q.1.2 q.2)
  invFun a := ((a.1, Fin.init a.2), a.2 (Fin.last i))
  left_inv q := by
    rcases q with ⟨⟨k, m⟩, b⟩
    simp
  right_inv a := by
    rcases a with ⟨k, m⟩
    simp

/-- The side of the squares of level `i` of the square of side `l`. -/
@[expose] noncomputable def subSide (l : ℝ) (N i : ℕ) : ℝ := l / N / 3 ^ i

/-- The centres. -/
noncomputable def subPoint (z : Plane) (l : ℝ) (N : ℕ) : (i : ℕ) → SubIndex N i → Plane
  | 0, a => subCentre z l N a.1
  | i + 1, a => subCentre (subPoint z l N i (a.1, Fin.init a.2)) (subSide l N i) (3 ^ 1)
      (a.2 (Fin.last i))

theorem subPoint_child (z : Plane) (l : ℝ) (N i : ℕ) (a : SubIndex N i)
    (b : Fin 2 → Fin (3 ^ 1)) :
    subPoint z l N (i + 1) (childEquiv N i (a, b)) =
      subCentre (subPoint z l N i a) (subSide l N i) (3 ^ 1) b := by
  rcases a with ⟨k, m⟩
  change subCentre (subPoint z l N i (k, Fin.init (α := fun _ => Fin 2 → Fin (3 ^ 1))
      (Fin.snoc m b))) (subSide l N i) (3 ^ 1) (Fin.snoc (α := fun _ => Fin 2 → Fin (3 ^ 1)) m b
      (Fin.last i)) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem subSide_pos {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) (i : ℕ) : 0 < subSide l N i := by
  unfold subSide; positivity

theorem subSide_succ (l : ℝ) (N i : ℕ) : subSide l N (i + 1) = subSide l N i / 3 ^ 1 := by
  unfold subSide; rw [pow_succ, pow_one, div_mul_eq_div_div]

theorem subCentre_apply' (z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) (i : Fin 2) :
    subCentre z l N k i = z i - l / 2 + l / N * ((k i : ℝ) + 1 / 2) := by
  simp [subCentre]

theorem mem_openSquare_sub {z x : Plane} {l : ℝ} {N : ℕ} {k : Fin 2 → Fin N} :
    x ∈ openSquare (subCentre z l N k) (l / N) ↔
      ∀ i, z i - l / 2 + l / N * (k i : ℝ) < x i ∧
        x i < z i - l / 2 + l / N * ((k i : ℝ) + 1) := by
  simp only [openSquare, mem_ofPred_eq, subCentre_apply', abs_lt]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem index_bounds_sub {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin N) :
    0 ≤ l / N * (k : ℝ) ∧ l / N * ((k : ℝ) + 1) ≤ l := by
  have h1 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h1
  refine ⟨by positivity, ?_⟩
  calc l / N * ((k : ℝ) + 1) ≤ l / N * N := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = l := div_mul_cancel₀ l hN.ne'

theorem closed_sub_subset {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin 2 → Fin N) :
    closedSquare (subCentre z l N k) (l / N) ⊆ closedSquare z l := by
  intro x hx i
  have h := abs_le.1 (hx i)
  rw [subCentre_apply'] at h
  obtain ⟨h1, h2⟩ := index_bounds_sub hl (k i)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem open_sub_subset {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin 2 → Fin N) :
    openSquare (subCentre z l N k) (l / N) ⊆ openSquare z l := by
  intro x hx i
  have h := mem_openSquare_sub.1 hx i
  obtain ⟨h1, h2⟩ := index_bounds_sub hl (k i)
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

theorem open_sub_disjoint {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    {k k' : Fin 2 → Fin N} (h : k ≠ k') :
    Disjoint (openSquare (subCentre z l N k) (l / N))
      (openSquare (subCentre z l N k') (l / N)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  ext i
  have h1 := mem_openSquare_sub.1 hx i
  have h2 := mem_openSquare_sub.1 hx' i
  have hp : (0 : ℝ) < l / N := by positivity
  have a : (k i : ℝ) < (k' i : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (by linarith [h1.1.trans h2.2]) hp.le
  have b : (k' i : ℝ) < (k i : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (by linarith [h2.1.trans h1.2]) hp.le
  have a' : (k i : ℕ) < (k' i : ℕ) + 1 := by exact_mod_cast a
  have b' : (k' i : ℕ) < (k i : ℕ) + 1 := by exact_mod_cast b
  omega

theorem volume_square (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume (openSquare z l) = ENNReal.ofReal (l ^ 2) :=
  InverseAsm.volume_openSquare z hl

/-- The integral over a square is the sum over the `N²` squares. -/
theorem integral_sub_squares {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    {f : Plane → ℝ} (hf : IntegrableOn f (openSquare z l)) :
    ∫ x in openSquare z l, f x =
      ∑ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z l N k) (l / N), f x := by
  have hs : (0 : ℝ) < l / N := by positivity
  have hm : MeasurableSet (⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N)) :=
    MeasurableSet.iUnion fun _ => InverseAsm.measurableSet_openSquare _ _
  have hae : (⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N)) =ᵐ[volume]
      openSquare z l := by
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun k => open_sub_subset hl k) ?_
      hm.nullMeasurableSet (InverseAsm.volume_openSquare_ne_top z hl)
    rw [measure_iUnion (fun k k' h => open_sub_disjoint hl hN h)
      fun k => InverseAsm.measurableSet_openSquare _ _]
    simp only [volume_square _ hs, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, volume_square z hl]
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [← Measure.restrict_congr_set hae,
    integral_iUnion_fintype (fun k => InverseAsm.measurableSet_openSquare _ _)
      (fun k k' h => open_sub_disjoint hl hN h) fun k => hf.mono_set (open_sub_subset hl k)]

theorem closed_subPoint_subset {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) :
    ∀ (i : ℕ) (a : SubIndex N i),
      closedSquare (subPoint z l N i a) (subSide l N i) ⊆ closedSquare z l := by
  intro i
  induction i with
  | zero =>
    intro a
    simpa only [subPoint, subSide, pow_zero, div_one] using closed_sub_subset hl a.1
  | succ i ih =>
    intro a
    rw [subSide_succ]
    exact (InverseAsm.closed_cell_subset (subSide_pos hl hN i) _).trans (ih _)

theorem open_subPoint_subset {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) :
    ∀ (i : ℕ) (a : SubIndex N i),
      openSquare (subPoint z l N i a) (subSide l N i) ⊆ openSquare z l := by
  intro i
  induction i with
  | zero =>
    intro a
    simpa only [subPoint, subSide, pow_zero, div_one] using open_sub_subset hl a.1
  | succ i ih =>
    intro a
    rw [subSide_succ]
    exact (InverseAsm.cell_subset (subSide_pos hl hN i) _).trans (ih _)

theorem integral_children {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) (i : ℕ)
    (a : SubIndex N i) {f : Plane → ℝ}
    (hf : IntegrableOn f (openSquare (subPoint z l N i a) (subSide l N i))) :
    ∫ x in openSquare (subPoint z l N i a) (subSide l N i), f x =
      ∑ b : Fin 2 → Fin (3 ^ 1), ∫ x in openSquare
        (subPoint z l N (i + 1) (childEquiv N i (a, b))) (subSide l N (i + 1)), f x := by
  simp only [subPoint_child, subSide_succ]
  exact InverseAsm.integral_cells (subSide_pos hl hN i) 1 hf

theorem integral_level {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N) {f : Plane → ℝ}
    (hf : IntegrableOn f (openSquare z l)) :
    ∀ i : ℕ, ∫ x in openSquare z l, f x =
      ∑ a : SubIndex N i, ∫ x in openSquare (subPoint z l N i a) (subSide l N i), f x := by
  intro i
  induction i with
  | zero =>
    have h0 : subSide l N 0 = l / N := by rw [subSide, pow_zero, div_one]
    have e : (Fin 2 → Fin N) ≃ SubIndex N 0 := (Equiv.prodUnique _ _).symm
    rw [h0, integral_sub_squares hl hN hf, ← Equiv.sum_comp (Equiv.prodUnique (Fin 2 → Fin N)
      (Fin 0 → Fin 2 → Fin (3 ^ 1)))]
    rfl
  | succ i ih =>
    have h : ∀ a : SubIndex N i, ∫ x in openSquare (subPoint z l N i a) (subSide l N i), f x =
        ∑ b : Fin 2 → Fin (3 ^ 1), ∫ x in openSquare
          (subPoint z l N (i + 1) (childEquiv N i (a, b))) (subSide l N (i + 1)), f x := fun a =>
      integral_children hl hN i a (hf.mono_set (open_subPoint_subset hl hN i a))
    rw [ih, ← Equiv.sum_comp (childEquiv N i), Finset.sum_congr rfl fun a _ => h a]
    exact (Fintype.sum_prod_type (f := fun q => ∫ x in openSquare
      (subPoint z l N (i + 1) (childEquiv N i q)) (subSide l N (i + 1)), f x)).symm

/-- The squares of all levels are squares of the mesh, if those of level zero are. -/
theorem exists_mesh_index {z : Plane} {l : ℝ} {N : ℕ}
    (h0 : ∀ k : Fin 2 → Fin N, ∃ n, subCentre z l N k = meshCentre (l / N) n) :
    ∀ (i : ℕ) (a : SubIndex N i), ∃ n, subPoint z l N i a = meshCentre (subSide l N i) n := by
  intro i
  induction i with
  | zero =>
    intro a
    obtain ⟨n, hn⟩ := h0 a.1
    refine ⟨n, ?_⟩
    rw [subSide, pow_zero, div_one]
    exact hn
  | succ i ih =>
    intro a
    obtain ⟨n, hn⟩ := ih (a.1, Fin.init a.2)
    refine ⟨fun c => 3 * n c + (a.2 (Fin.last i) c : ℤ), ?_⟩
    change subCentre (subPoint z l N i (a.1, Fin.init a.2)) (subSide l N i) (3 ^ 1)
      (a.2 (Fin.last i)) = _
    rw [subSide_succ, hn]
    ext c
    rw [subCentre_apply']
    simp only [meshCentre, pow_one]
    push_cast
    ring

/-! ## The means -/

section Means
variable {S : Set Plane} {g : Plane → Plane}

theorem setIntegral_sub_average (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞)
    (hg : IntegrableOn g S) : ∫ x in S, (g x - ⨍ y in S, g y) = 0 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hS⟩
  rw [integral_sub hg (integrable_const _), setIntegral_const, setAverage_eq, smul_smul,
    mul_inv_cancel₀ (measureReal_ne_zero_iff hS |>.2 hS0), one_smul, sub_self]

/-- The mean square distance from a constant is the variance plus the distance from the mean. -/
theorem integral_norm_sub_sq (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞)
    (hg : MemLp g 2 (volume.restrict S)) (c : Plane) :
    ∫ x in S, ‖g x - c‖ ^ 2 = (∫ x in S, ‖g x - ⨍ y in S, g y‖ ^ 2) +
      volume.real S * ‖(⨍ y in S, g y) - c‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hS⟩
  set m := ⨍ y in S, g y with hm
  have hgi : IntegrableOn g S := hg.integrable one_le_two
  have h1 : Integrable (fun x => ‖g x - m‖ ^ 2) (volume.restrict S) :=
    (hg.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun x => 2 * ⟪m - c, g x - m⟫) (volume.restrict S) :=
    ((hgi.sub (integrable_const m)).const_inner (m - c)).const_mul 2
  have e : ∀ x, ‖g x - c‖ ^ 2 = ‖g x - m‖ ^ 2 + 2 * ⟪m - c, g x - m⟫ + ‖m - c‖ ^ 2 := by
    intro x
    rw [show g x - c = (g x - m) + (m - c) by abel, norm_add_sq_real, real_inner_comm]
  have h4 : Integrable (fun x => g x - m) (volume.restrict S) := hgi.sub (integrable_const m)
  have h3 : ∫ x in S, ⟪m - c, g x - m⟫ = 0 := by
    rw [integral_inner (𝕜 := ℝ) h4 (m - c), setIntegral_sub_average hS0 hS hgi, inner_zero_right]
  have h5 : Integrable (fun x => ‖g x - m‖ ^ 2 + 2 * ⟪m - c, g x - m⟫) (volume.restrict S) :=
    h1.add h2
  simp only [e]
  rw [integral_add h5 (integrable_const _), integral_add h1 h2, integral_const_mul,
    h3, mul_zero, add_zero, setIntegral_const, smul_eq_mul]

theorem average_le_const (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞)
    (hg : MemLp g 2 (volume.restrict S)) (c : Plane) :
    ∫ x in S, ‖g x - ⨍ y in S, g y‖ ^ 2 ≤ ∫ x in S, ‖g x - c‖ ^ 2 := by
  rw [integral_norm_sub_sq hS0 hS hg c]
  exact le_add_of_nonneg_right (by positivity)

theorem jensen_square (hS0 : volume S ≠ 0) (hS : volume S ≠ ∞)
    (hg : MemLp g 2 (volume.restrict S)) :
    volume.real S * ‖⨍ y in S, g y‖ ^ 2 ≤ ∫ x in S, ‖g x‖ ^ 2 := by
  have h := integral_norm_sub_sq hS0 hS hg 0
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

end Means

theorem abs_sum_weight_inner_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x y : ι → Plane)
    (hw : ∀ i, 0 ≤ w i) :
    |∑ i ∈ s, w i * ⟪x i, y i⟫| ≤
      √(∑ i ∈ s, w i * ‖x i‖ ^ 2) * √(∑ i ∈ s, w i * ‖y i‖ ^ 2) := by
  have h : ∀ (z : ι → Plane) (i : ι), (√(w i) * ‖z i‖) ^ 2 = w i * ‖z i‖ ^ 2 := fun z i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(w i) * ‖x i‖) fun i => √(w i) * ‖y i‖
  simp only [h] at h1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans h1)
  rw [abs_mul, abs_of_nonneg (hw i)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hw i)).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]

/-! ## The scales -/

/-- The splitting of `∫ G · p` into the scales, proof of Lemma 12.7: `D i` bounds the oscillation of
`G` on the squares of level `i`, and `P i` the means of `p` on these squares. -/
theorem abs_integral_le_scales {U : Set Plane} {I : ℕ → Type*} [∀ i, Fintype (I i)]
    {κ : Type*} [Fintype κ] (e : ∀ i, I i × κ ≃ I (i + 1)) (S : (i : ℕ) → I i → Set Plane)
    (hS0 : ∀ i a, volume (S i a) ≠ 0) (hS : ∀ i a, volume (S i a) ≠ ∞)
    (hsub : ∀ i a, S i a ⊆ U)
    (hsum : ∀ (i : ℕ) (f : Plane → ℝ), IntegrableOn f U →
      ∫ x in U, f x = ∑ a, ∫ x in S i a, f x)
    (href : ∀ (i : ℕ) (a : I i) (f : Plane → ℝ), IntegrableOn f (S i a) →
      ∫ x in S i a, f x = ∑ b, ∫ x in S (i + 1) (e i (a, b)), f x)
    {G p : Plane → Plane} (hG : MemLp G 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U)) (c : (i : ℕ) → I i → Plane) {D P : ℕ → ℝ}
    (hD : ∀ i, ∑ a, ∫ x in S i a, ‖G x - c i a‖ ^ 2 ≤ D i)
    (hP : ∀ i, ∑ a, volume.real (S i a) * ‖⨍ x in S i a, p x‖ ^ 2 ≤ P i)
    (hD0 : Tendsto D atTop (𝓝 0)) (hs : Summable fun i => √(D i) * √(P (i + 1))) :
    |∫ x in U, ⟪G x, p x⟫| ≤
      √(∫ x in U, ‖G x‖ ^ 2) * √(P 0) + ∑' i, √(D i) * √(P (i + 1)) := by
  have hGS : ∀ i a, MemLp G 2 (volume.restrict (S i a)) := fun i a =>
    hG.mono_measure (Measure.restrict_mono (hsub i a) le_rfl)
  have hpS : ∀ i a, MemLp p 2 (volume.restrict (S i a)) := fun i a =>
    hp.mono_measure (Measure.restrict_mono (hsub i a) le_rfl)
  have hfin : ∀ i a, IsFiniteMeasure (volume.restrict (S i a)) := fun i a =>
    ⟨by simpa [lt_top_iff_ne_top] using hS i a⟩
  have hvol : ∀ i a, volume.real (S i a) ≠ 0 := fun i a =>
    (measureReal_ne_zero_iff (hS i a)).2 (hS0 i a)
  set mG : (i : ℕ) → I i → Plane := fun i a => ⨍ x in S i a, G x with hmG
  set mp : (i : ℕ) → I i → Plane := fun i a => ⨍ x in S i a, p x with hmp
  set A : ℕ → ℝ := fun i => ∑ a, volume.real (S i a) * ⟪mG i a, mp i a⟫ with hA
  have hint : ∀ i a (v : Plane), volume.real (S i a) * ⟪v, mp i a⟫ = ∫ x in S i a, ⟪v, p x⟫ := by
    intro i a v
    have := hfin i a
    rw [integral_inner (𝕜 := ℝ) ((hpS i a).integrable one_le_two) v,
      show mp i a = (volume.real (S i a))⁻¹ • ∫ x in S i a, p x from setAverage_eq _ _ _,
      real_inner_smul_right, mul_inv_cancel_left₀ (hvol i a)]
  have hvar : ∀ i, ∑ a, ∫ x in S i a, ‖G x - mG i a‖ ^ 2 ≤ D i := fun i =>
    (Finset.sum_le_sum fun a _ => average_le_const (hS0 i a) (hS i a) (hGS i a) (c i a)).trans
      (hD i)
  have hD_nonneg : ∀ i, 0 ≤ D i := fun i =>
    (Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _).trans (hD i)
  -- the first scale
  have h0 : |A 0| ≤ √(∫ x in U, ‖G x‖ ^ 2) * √(P 0) := by
    refine (abs_sum_weight_inner_le _ (fun a => volume.real (S 0 a)) (mG 0) (mp 0)
      fun a => measureReal_nonneg).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (hP 0)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [hsum 0 _ (hG.integrable_norm_pow two_ne_zero)]
    exact Finset.sum_le_sum fun a _ => jensen_square (hS0 0 a) (hS 0 a) (hGS 0 a)
  -- one scale
  have hstep : ∀ i, |A (i + 1) - A i| ≤ √(D i) * √(P (i + 1)) := by
    intro i
    have e1 : A (i + 1) = ∑ q : I i × κ, volume.real (S (i + 1) (e i q)) *
        ⟪mG (i + 1) (e i q), mp (i + 1) (e i q)⟫ :=
      (Equiv.sum_comp (e i) fun a => volume.real (S (i + 1) a) * ⟪mG (i + 1) a, mp (i + 1) a⟫).symm
    have e2 : A i = ∑ q : I i × κ, volume.real (S (i + 1) (e i q)) *
        ⟪mG i q.1, mp (i + 1) (e i q)⟫ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := hfin i a
      have h1 : IntegrableOn (fun x => ⟪mG i a, p x⟫) (S i a) :=
        ((hpS i a).integrable one_le_two).const_inner _
      rw [hint i a, href i a _ h1]
      exact Finset.sum_congr rfl fun b _ => (hint _ _ _).symm
    have e3 : A (i + 1) - A i = ∑ q : I i × κ, volume.real (S (i + 1) (e i q)) *
        ⟪mG (i + 1) (e i q) - mG i q.1, mp (i + 1) (e i q)⟫ := by
      rw [e1, e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [inner_sub_left, mul_sub]
    rw [e3]
    refine (abs_sum_weight_inner_le _ (fun q => volume.real (S (i + 1) (e i q)))
      (fun q => mG (i + 1) (e i q) - mG i q.1) (fun q => mp (i + 1) (e i q))
      fun q => measureReal_nonneg).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · refine le_trans ?_ (hvar i)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => ?_
      have := hfin i a
      have h1 : IntegrableOn (fun x => ‖G x - mG i a‖ ^ 2) (S i a) :=
        ((hGS i a).sub (memLp_const _)).integrable_norm_pow two_ne_zero
      rw [href i a _ h1]
      refine Finset.sum_le_sum fun b _ => ?_
      set T := S (i + 1) (e i (a, b)) with hT
      have := hfin (i + 1) (e i (a, b))
      have hGT : MemLp (fun x => G x - mG i a) 2 (volume.restrict T) :=
        (hGS _ _).sub (memLp_const _)
      have h2 : ⨍ x in T, (G x - mG i a) = mG (i + 1) (e i (a, b)) - mG i a := by
        have h3 : IntegrableOn G T := (hGS _ _).integrable one_le_two
        have h4 : mG (i + 1) (e i (a, b)) = (volume.real T)⁻¹ • ∫ x in T, G x :=
          setAverage_eq _ _ _
        rw [h4, setAverage_eq, integral_sub h3 (integrable_const _), setIntegral_const, smul_sub,
          smul_smul, inv_mul_cancel₀ (hvol _ _), one_smul]
      have h4 := jensen_square (hS0 _ _) (hS _ _) hGT
      rwa [h2] at h4
    · refine le_trans ?_ (hP (i + 1))
      exact (Equiv.sum_comp (e i) fun a => volume.real (S (i + 1) a) * ‖mp (i + 1) a‖ ^ 2).le
  -- the limit
  have hlim : ∀ i, |(∫ x in U, ⟪G x, p x⟫) - A i| ≤ √(D i) * √(∫ x in U, ‖p x‖ ^ 2) := by
    intro i
    have h1 : IntegrableOn (fun x => ⟪G x, p x⟫) U := InverseAsm.integrable_inner hG hp
    have e1 : (∫ x in U, ⟪G x, p x⟫) - A i =
        ∑ a, ∫ x in S i a, ⟪G x - mG i a, p x⟫ := by
      rw [hsum i _ h1, hA]
      simp only
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := hfin i a
      rw [hint i a, ← integral_sub (h1.mono_set (hsub i a))
        (((hpS i a).integrable one_le_two).const_inner (mG i a))]
      exact integral_congr_ae (.of_forall fun x => by simp only [inner_sub_left])
    have h2 : ∀ a, |∫ x in S i a, ⟪G x - mG i a, p x⟫| ≤
        √(∫ x in S i a, ‖G x - mG i a‖ ^ 2) * √(∫ x in S i a, ‖p x‖ ^ 2) := fun a => by
      have := hfin i a
      exact InverseAsm.abs_integral_inner_le ((hGS i a).sub (memLp_const _)) (hpS i a)
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h2 a).trans ?_)
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun a => integral_nonneg fun x => sq_nonneg _)
      fun a => integral_nonneg fun x => sq_nonneg _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hvar i)) (Real.sqrt_nonneg _) |>.trans
      (le_of_eq ?_)
    rw [← hsum i _ (hp.integrable_norm_pow two_ne_zero)]
  have htend : Tendsto A atTop (𝓝 (∫ x in U, ⟪G x, p x⟫)) := by
    have h1 : Tendsto (fun i => √(D i) * √(∫ x in U, ‖p x‖ ^ 2)) atTop (𝓝 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hD0
      rw [Real.sqrt_zero] at h2
      have h3 := h2.mul_const (√(∫ x in U, ‖p x‖ ^ 2))
      rwa [zero_mul] at h3
    have h4 : Tendsto (fun i => A i - ∫ x in U, ⟪G x, p x⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) h1
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hlim i
    have h5 := h4.add_const (∫ x in U, ⟪G x, p x⟫)
    simpa only [sub_add_cancel, zero_add] using h5
  refine le_of_tendsto htend.abs (.of_forall fun n => ?_)
  have h1 : A n = A 0 + ∑ i ∈ Finset.range n, (A (i + 1) - A i) := by
    rw [Finset.sum_range_sub]; ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add h0 ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hstep i).trans ?_)
  exact hs.sum_le_tsum _ fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end PlanarASD.Squares
