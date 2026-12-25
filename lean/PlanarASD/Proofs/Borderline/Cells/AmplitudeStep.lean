module

public import PlanarASD.Defs.CellsRing
import PlanarASD.Proofs.Borderline.Cells.Norm
import PlanarASD.Proofs.Borderline.Cells.RoughSource
import PlanarASD.Proofs.Borderline.Cells.Skew
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Spaces.Basic
import PlanarASD.Proofs.PDE.Spaces.Equations
import PlanarASD.Proofs.PDE.Spaces.Facts

/-! # One step of the expansion in the amplitude

For `AmplitudeExpansion`, (11.13), proof of Lemma 11.4: a domain `U`, finitely many squares
`B_i ⊆ U` and a function `h = ∑ h_i`, where `h_i` is supported in `B_i`. If `w'` solves the equation
with the source `h J∇w`, then its norm and its seminorms on the squares are bounded by those of `w`.
The seminorm `[w]_*` is here the sum of the `[w]_{B_i}`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.BCells

open InverseAsm

section Algebra

variable {z : Plane} {s σ : ℝ} {p q : Plane → Plane}

theorem cellNorm_add_le (hσ : 0 ≤ σ) (hs : 0 < s)
    (hp : MemLp p 2 (volume.restrict (openSquare z s)))
    (hq : MemLp q 2 (volume.restrict (openSquare z s))) :
    cellNorm σ z s (fun x => p x + q x) ≤ cellNorm σ z s p + cellNorm σ z s q := by
  refine cellNorm_le fun i => ?_
  have h : sqN z s (cellMean z s i fun x => p x + q x) =
      sqN z s (fun x => cellMean z s i p x + cellMean z s i q x) := by
    refine sqN_congr ?_
    filter_upwards [ae_mem_cell hs i] with x hx
    obtain ⟨m, hm⟩ := hx
    have : IsFiniteMeasure (volume.restrict (cell z s i m)) :=
      isFiniteMeasure_square (subCentre z s (3 ^ i) m) (side_pos hs i)
    rw [cellMean_of_mem hs _ hm, cellMean_of_mem hs _ hm, cellMean_of_mem hs _ hm, cell,
      setAverage_square _ (side_pos hs i), setAverage_square _ (side_pos hs i),
      setAverage_square _ (side_pos hs i), ← smul_add]
    congr 2
    exact integral_add ((memLp_cell hs hp m).integrable one_le_two)
      ((memLp_cell hs hq m).integrable one_le_two)
  rw [h, mul_add]
  exact (sqN_add_le (memLp_cellMean hs i p) (memLp_cellMean hs i q)).trans
    (add_le_add (sqN_cellMean_le_cellNorm hσ hs hp i) (sqN_cellMean_le_cellNorm hσ hs hq i))

theorem cellNorm_smul_le (hσ : 0 ≤ σ) (hs : 0 < s)
    (hp : MemLp p 2 (volume.restrict (openSquare z s))) (c : ℝ) :
    cellNorm σ z s (fun x => c • p x) ≤ |c| * cellNorm σ z s p := by
  refine cellNorm_le fun i => ?_
  have h : sqN z s (cellMean z s i fun x => c • p x) ≤ |c| * sqN z s (cellMean z s i p) := by
    refine sqN_le_mul (abs_nonneg c) (memLp_cellMean hs i p) ?_
    filter_upwards [ae_mem_cell hs i] with x hx
    obtain ⟨m, hm⟩ := hx
    rw [cellMean_of_mem hs _ hm, cellMean_of_mem hs _ hm, average, integral_smul, ← average,
      norm_smul, Real.norm_eq_abs]
  calc _ ≤ |c| * ((3 : ℝ) ^ (σ * i) * cellNorm σ z s p) :=
        h.trans (mul_le_mul_of_nonneg_left (sqN_cellMean_le_cellNorm hσ hs hp i) (abs_nonneg c))
    _ = _ := by ring

end Algebra

theorem setIntegral_indicator_arg {U : Set Plane} {z : Plane} {s : ℝ} (hU : MeasurableSet U)
    (hsub : openSquare z s ⊆ U) (φ : Plane → Plane) (F : Plane → Plane → ℝ)
    (hF : ∀ x, F x 0 = 0) : ∫ x in U, F x ((openSquare z s).indicator φ x) =
      ∫ x in openSquare z s, F x (φ x) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub fun x hx => by
    rw [indicator_of_notMem hx.2, hF]]
  exact setIntegral_congr_fun (measurableSet_openSquare _ _) fun x hx => by
    simp only [indicator_of_mem hx]

/-- The squares `B_i` and the decomposition of the added function, with the bounds of the weights
and of the coarse-grained inverses. -/
structure IsCover {N : ℕ} (U : Set Plane) (ν : ℝ) (f : Plane → ℝ) (σ : ℝ) (c : Fin N → Plane)
    (s : ℝ) (h : Plane → ℝ) (hi : Fin N → Plane → ℝ) (A a : ℝ) : Prop where
  isOpen : IsOpen U
  subset : ∀ i, closedSquare (c i) s ⊆ U
  side : 0 < s
  sum : ∀ x, h x = ∑ i, hi i x
  smooth : ContDiff ℝ 2 h
  smooth_i : ∀ i, ContDiff ℝ 2 (hi i)
  zero : ∀ i x, x ∉ openSquare (c i) s → hi i x = 0
  bound : ∀ i, ∀ x ∈ closedSquare (c i) s,
    s * ‖iteratedFDerivWithin ℝ 1 h (closedSquare (c i) s) x‖ ≤ A ∧
      s ^ 2 * ‖iteratedFDerivWithin ℝ 2 h (closedSquare (c i) s) x‖ ≤ A
  bound_i : ∀ i, ∀ x ∈ closedSquare (c i) s,
    s * ‖iteratedFDerivWithin ℝ 1 (hi i) (closedSquare (c i) s) x‖ ≤ A ∧
      s ^ 2 * ‖iteratedFDerivWithin ℝ 2 (hi i) (closedSquare (c i) s) x‖ ≤ A
  bdd : ∃ B : ℝ, ∀ i x, |hi i x| ≤ B
  A_nonneg : 0 ≤ A
  a_pos : 0 < a
  cont : Continuous f
  coarse : ∀ i (m : ℕ) (k : Fin 2 → Fin (3 ^ m)),
    coarseNorm (cell (c i) s m k) ν f ≤ a ^ 2 * (3 : ℝ) ^ (2 * σ * m)

/-- `[w]_*`, proof of Lemma 11.4, as a sum over the squares. -/
@[expose] noncomputable def starNorm {N : ℕ} (σ : ℝ) (c : Fin N → Plane) (s : ℝ)
    (r : Plane → Plane) : ℝ := ∑ i, cellNorm σ (c i) s r

/-- The equation (11.12) between the gradients `r'` of `w_m` and `r` of `w_{m-1}`. -/
@[expose] def IsNext (U : Set Plane) (ν : ℝ) (f h : Plane → ℝ) (r' r : Plane → Plane) : Prop :=
  ∀ w φ, IsH10 U w φ →
    ∫ x in U, ⟪flux ν (fun y => -f y) r' x, φ x⟫ = ∫ x in U, h x * ⟪rot (r x), φ x⟫

variable {N : ℕ} {U : Set Plane} {ν : ℝ} {f : Plane → ℝ} {σ : ℝ} {c : Fin N → Plane} {s : ℝ}
  {h : Plane → ℝ} {hi : Fin N → Plane → ℝ} {A a : ℝ}

theorem starNorm_nonneg (r : Plane → Plane) : 0 ≤ starNorm σ c s r :=
  Finset.sum_nonneg fun _ _ => cellNorm_nonneg _ _ _ _

namespace IsCover

theorem memLp (H : IsCover U ν f σ c s h hi A a) {r : Plane → Plane}
    (hr : MemLp r 2 (volume.restrict U)) (i : Fin N) :
    MemLp r 2 (volume.restrict (openSquare (c i) s)) :=
  hr.mono_measure (Measure.restrict_mono ((openSquare_subset_closed _ _).trans (H.subset i)) le_rfl)

theorem starNorm_add_le (H : IsCover U ν f σ c s h hi A a) (hσ : 0 ≤ σ) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U)) :
    starNorm σ c s (fun x => p x + q x) ≤ starNorm σ c s p + starNorm σ c s q := by
  rw [starNorm, starNorm, starNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => cellNorm_add_le hσ H.side (H.memLp hp i) (H.memLp hq i)

theorem starNorm_smul_le (H : IsCover U ν f σ c s h hi A a) (hσ : 0 ≤ σ) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (t : ℝ) :
    starNorm σ c s (fun x => t • p x) ≤ |t| * starNorm σ c s p := by
  rw [starNorm, starNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => cellNorm_smul_le hσ H.side (H.memLp hp i) t

theorem h_bdd (H : IsCover U ν f σ c s h hi A a) : ∃ B : ℝ, ∀ x, |h x| ≤ B := by
  obtain ⟨B, hB⟩ := H.bdd
  refine ⟨∑ _i : Fin N, B, fun x => ?_⟩
  rw [H.sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB i x)

theorem integrable_mul (H : IsCover U ν f σ c s h hi A a) {r φ : Plane → Plane}
    (hr : MemLp r 2 (volume.restrict U)) (hφ : MemLp φ 2 (volume.restrict U)) :
    Integrable (fun x => h x * ⟪rot (r x), φ x⟫) (volume.restrict U) := by
  obtain ⟨B, hB⟩ := H.h_bdd
  exact (integrable_inner (memLp_rot hr) hφ).bdd_mul (c := B)
    H.smooth.continuous.aestronglyMeasurable (.of_forall hB)

theorem isNext_sub_smul (H : IsCover U ν f σ c s h hi A a) (hb : Bornology.IsBounded U)
    {r r' q q' : Plane → Plane} (hr : MemLp r 2 (volume.restrict U))
    (hr' : MemLp r' 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (hq' : MemLp q' 2 (volume.restrict U)) (h1 : IsNext U ν f h r' r) (h2 : IsNext U ν f h q' q)
    (t : ℝ) : IsNext U ν f h (fun x => r' x - t • q' x) (fun x => r x - t • q x) := by
  intro w φ hφ
  have hf : MemLp (fun y => -f y) ∞ (volume.restrict U) := by
    obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn H.cont.continuousOn
    refine memLp_top_of_bound H.cont.neg.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
    rw [norm_neg]; exact hB x (subset_closure hx)
  have hφm := hφ.gradMemLp
  have i1 := integrable_inner (memLp_flux (ν := ν) hf hr') hφm
  have i2 := integrable_inner (memLp_flux (ν := ν) hf hq') hφm
  have i3 := H.integrable_mul hr hφm
  have i4 := H.integrable_mul hq hφm
  have e1 : ∫ x in U, ⟪flux ν (fun y => -f y) (fun x => r' x - t • q' x) x, φ x⟫ =
      (∫ x in U, ⟪flux ν (fun y => -f y) r' x, φ x⟫) -
        t * ∫ x in U, ⟪flux ν (fun y => -f y) q' x, φ x⟫ := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul t)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [flux, rot_sub, rot_smul, inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have e2 : ∫ x in U, h x * ⟪rot (r x - t • q x), φ x⟫ =
      (∫ x in U, h x * ⟪rot (r x), φ x⟫) - t * ∫ x in U, h x * ⟪rot (q x), φ x⟫ := by
    rw [← integral_const_mul, ← integral_sub i3 (i4.const_mul t)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [rot_sub, rot_smul, inner_sub_left, real_inner_smul_left]
    ring
  rw [e1, e2, h1 w φ hφ, h2 w φ hφ]

/-- The right side of (11.12), proof of Lemma 11.4: `|∫ h J∇w·∇φ| ≤ C A [w]_* [φ]_*`. -/
theorem abs_source_le (H : IsCover U ν f σ c s h hi A a) {C : ℝ} (hC : 0 < C)
    (hS : ∀ (z : Plane) (s : ℝ), 0 < s →
      ∀ (w v : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare z s) w p →
      IsH1 (openSquare z s) v q → ∀ (H : Plane → ℝ) (A : ℝ),
      ContDiffOn ℝ 2 H (closedSquare z s) →
      (∀ x ∈ closedSquare z s,
        s * ‖iteratedFDerivWithin ℝ 1 H (closedSquare z s) x‖ ≤ A ∧
          s ^ 2 * ‖iteratedFDerivWithin ℝ 2 H (closedSquare z s) x‖ ≤ A) →
      ((∀ x ∈ closedSquare z s, x ∉ openSquare z s → H x = 0) ∨ IsH10 (openSquare z s) v q) →
      |∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫| ≤
        C * A * cellNorm σ z s p * cellNorm σ z s q)
    {w v : Plane → ℝ} {r φ : Plane → Plane} (hw : IsH1 U w r) (hv : IsH1 U v φ) :
    |∫ x in U, h x * ⟪rot (r x), φ x⟫| ≤ C * A * starNorm σ c s r * starNorm σ c s φ := by
  obtain ⟨B, hB⟩ := H.bdd
  have hint := integrable_inner (memLp_rot hw.gradMemLp) hv.gradMemLp
  have i1 : ∀ i, Integrable (fun x => hi i x * ⟪rot (r x), φ x⟫) (volume.restrict U) := fun i =>
    hint.bdd_mul (c := B) (H.smooth_i i).continuous.aestronglyMeasurable (.of_forall (hB i))
  have e1 : ∫ x in U, h x * ⟪rot (r x), φ x⟫ =
      ∑ i, ∫ x in openSquare (c i) s, hi i x * ⟪rot (r x), φ x⟫ := by
    simp only [H.sum, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => i1 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero H.isOpen.measurableSet
      ((openSquare_subset_closed _ _).trans (H.subset i)) fun x hx => by
        rw [H.zero i x hx.2, zero_mul]
  have hsub := fun i => (openSquare_subset_closed (c i) s).trans (H.subset i)
  have h2 : ∀ i, |∫ x in openSquare (c i) s, hi i x * ⟪rot (r x), φ x⟫| ≤
      C * A * cellNorm σ (c i) s r * cellNorm σ (c i) s φ := fun i =>
    hS _ s H.side w v r φ (H1Restrict.proof _ _ (isOpen_openSquare _ _) (hsub i) _ _ hw)
      (H1Restrict.proof _ _ (isOpen_openSquare _ _) (hsub i) _ _ hv) (hi i) A
      (H.smooth_i i).contDiffOn (H.bound_i i) (.inl fun x _ hx => H.zero i x hx)
  rw [e1]
  have A0 := H.A_nonneg
  calc _ ≤ ∑ i, C * A * cellNorm σ (c i) s r * cellNorm σ (c i) s φ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h2 i)
    _ ≤ ∑ i, C * A * starNorm σ c s r * cellNorm σ (c i) s φ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h3 : cellNorm σ (c i) s r ≤ starNorm σ c s r :=
          Finset.single_le_sum (f := fun i => cellNorm σ (c i) s r)
            (fun i _ => cellNorm_nonneg _ _ _ _) (Finset.mem_univ i)
        have := cellNorm_nonneg σ (c i) s φ
        gcongr
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- The norm on a square is at most the norm on a larger set. -/
theorem _root_.PlanarASD.BCells.sqrt_le (hν : 0 < ν) {V : Set Plane}
    (hVU : V ⊆ U) (hV : ∀ i, openSquare (c i) s ⊆ V) {r : Plane → Plane}
    (hr : MemLp r 2 (volume.restrict U)) (i : Fin N) :
    √(ν * ∫ x in openSquare (c i) s, ‖r x‖ ^ 2) ≤ √(ν * ∫ x in V, ‖r x‖ ^ 2) := by
  have hi : IntegrableOn (fun x => ‖r x‖ ^ 2) U := hr.integrable_norm_pow (by norm_num)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi.mono_set hVU)
    (.of_forall fun x => by positivity) (hV i).eventuallyLE) hν.le)

/-- The seminorms of a solution without source, proof of Lemma 11.4. -/
theorem starNorm_zero_le (H : IsCover U ν f σ c s h hi A a) (hσ : 0 ≤ σ) (hν : 0 < ν)
    {V : Set Plane} (hVU : V ⊆ U) (hV : ∀ i, openSquare (c i) s ⊆ V)
    {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH1 U w r)
    (heq : ∀ v φ, IsH10 U v φ → ∫ x in U, ⟪flux ν (fun y => -f y) r x, φ x⟫ = 0) :
    starNorm σ c s r ≤ N * (a * √(ν * ∫ x in V, ‖r x‖ ^ 2)) := by
  have h1 : ∀ i, cellNorm σ (c i) s r ≤ a * √(ν * ∫ x in V, ‖r x‖ ^ 2) := fun i => by
    have hsub := (openSquare_subset_closed (c i) s).trans (H.subset i)
    have h2 := RoughSource.proof σ hσ (c i) s ν a 0 H.side hν H.a_pos.le le_rfl f
      H.cont.continuousOn (H.coarse i) w r
      (H1Restrict.proof _ _ (isOpen_openSquare _ _) hsub _ _ hw) fun v φ hφ => by
        have h3 := heq _ _ (H10Extend.proof _ _ (isOpen_openSquare _ _) H.isOpen hsub v φ hφ)
        rw [setIntegral_indicator_arg H.isOpen.measurableSet hsub φ
          (fun x y => ⟪flux ν (fun y => -f y) r x, y⟫) fun x => inner_zero_right _] at h3
        rw [h3]; simp
    rw [mul_zero, add_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (sqrt_le hν hVU hV hw.gradMemLp i) H.a_pos.le)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  simp

/-- **(11.13)**, proof of Lemma 11.4: one step of the expansion. The number `C A a²` is `C K M²`. -/
theorem step (H : IsCover U ν f σ c s h hi A a) (hσ : 0 ≤ σ) (hν : 0 < ν)
    {C : ℝ} (hC : 0 < C)
    (hS : ∀ (z : Plane) (s : ℝ), 0 < s →
      ∀ (w v : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare z s) w p →
      IsH1 (openSquare z s) v q → ∀ (H : Plane → ℝ) (A : ℝ),
      ContDiffOn ℝ 2 H (closedSquare z s) →
      (∀ x ∈ closedSquare z s,
        s * ‖iteratedFDerivWithin ℝ 1 H (closedSquare z s) x‖ ≤ A ∧
          s ^ 2 * ‖iteratedFDerivWithin ℝ 2 H (closedSquare z s) x‖ ≤ A) →
      ((∀ x ∈ closedSquare z s, x ∉ openSquare z s → H x = 0) ∨ IsH10 (openSquare z s) v q) →
      |∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫| ≤
        C * A * cellNorm σ z s p * cellNorm σ z s q)
    {w w' : Plane → ℝ} {r r' : Plane → Plane} (hw : IsH1 U w r) (hw' : IsH10 U w' r')
    (heq : IsNext U ν f h r' r) :
    a * √(ν * ∫ x in U, ‖r' x‖ ^ 2) ≤ (N + 2) * (C * A * a ^ 2) * starNorm σ c s r ∧
      starNorm σ c s r' ≤ (N * (N + 2) + 2) * (C * A * a ^ 2) * starNorm σ c s r := by
  have A0 := H.A_nonneg
  have a0 := H.a_pos
  set X := √(ν * ∫ x in U, ‖r' x‖ ^ 2) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have S0 : 0 ≤ starNorm σ c s r := starNorm_nonneg r
  have hr' := hw'.gradMemLp
  -- the seminorms, by Lemma 11.3
  have h1 : ∀ i, cellNorm σ (c i) s r' ≤ a * X + 2 * a ^ 2 * (C * A * cellNorm σ (c i) s r) := by
    intro i
    have hsub := (openSquare_subset_closed (c i) s).trans (H.subset i)
    have hri := cellNorm_nonneg σ (c i) s r
    have h2 := RoughSource.proof σ hσ (c i) s ν a (C * A * cellNorm σ (c i) s r) H.side hν a0.le
      (by positivity) f H.cont.continuousOn (H.coarse i) w' r'
      (H1Restrict.proof _ _ (isOpen_openSquare _ _) hsub _ _ hw'.toIsH1) fun v φ hφ => by
        have h3 := heq _ _ (H10Extend.proof _ _ (isOpen_openSquare _ _) H.isOpen hsub v φ hφ)
        rw [setIntegral_indicator_arg H.isOpen.measurableSet hsub φ
          (fun x y => ⟪flux ν (fun y => -f y) r' x, y⟫) fun x => inner_zero_right _,
          setIntegral_indicator_arg H.isOpen.measurableSet hsub φ
          (fun x y => h x * ⟪rot (r x), y⟫) fun x => by rw [inner_zero_right, mul_zero]] at h3
        rw [h3]
        exact hS _ s H.side w v r φ (H1Restrict.proof _ _ (isOpen_openSquare _ _) hsub _ _ hw)
          hφ.toIsH1 h A H.smooth.contDiffOn (H.bound i) (.inr hφ)
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sqrt_le hν subset_rfl (fun i => (openSquare_subset_closed (c i) s).trans (H.subset i))
        hr' i) a0.le) le_rfl)
  have h4 : starNorm σ c s r' ≤ N * (a * X) + 2 * (C * A * a ^ 2) * starNorm σ c s r := by
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, starNorm, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ => by ring
  -- the energy, by the equation with `φ = w'`
  have h5 : X ^ 2 ≤ C * A * starNorm σ c s r * starNorm σ c s r' := by
    have h6 := heq w' r' hw'
    simp only [Spaces.inner_flux_self] at h6
    rw [integral_const_mul] at h6
    rw [hX, Real.sq_sqrt (mul_nonneg hν.le (integral_nonneg fun x => by positivity)), h6]
    exact (le_abs_self _).trans (H.abs_source_le hC hS hw hw'.toIsH1)
  set S := starNorm σ c s r with hSdef
  set T := C * A * a ^ 2 * S with hT
  have T0 : 0 ≤ T := by positivity
  have h7 : (a * X) ^ 2 ≤ T * (N * (a * X) + 2 * T) := by
    calc (a * X) ^ 2 = a ^ 2 * X ^ 2 := by ring
      _ ≤ a ^ 2 * (C * A * S * (N * (a * X) + 2 * (C * A * a ^ 2) * S)) := by
          gcongr; exact h5.trans (by gcongr)
      _ = _ := by rw [hT]; ring
  have h8 : a * X ≤ (N + 2) * T := by
    by_contra h9
    push Not at h9
    have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have h10 : T ≤ a * X := by nlinarith
    have h11 : 0 < a * X := lt_of_le_of_lt (by positivity) h9
    nlinarith [mul_lt_mul_of_pos_right h9 h11, mul_le_mul_of_nonneg_left h10 T0]
  refine ⟨h8.trans (le_of_eq (by rw [hT]; ring)), h4.trans ?_⟩
  calc _ ≤ N * ((N + 2) * T) + 2 * (C * A * a ^ 2) * S := by gcongr
    _ = _ := by rw [hT]; ring

end IsCover

end PlanarASD.BCells
