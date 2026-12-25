module

public import PlanarASD.Proofs.Barrier.Trial.Energy
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Inverse.AssemblyFixed
public import PlanarASD.Proofs.Inverse.AssemblySobolev
import Mathlib.Analysis.Convex.Integral

/-! `AffineResponse.Stmt`, proof of Lemma 8.2: the solution with the boundary values `x₁` has the
energy `Σ ≤ 2ν + Z²`, by summing over the scales, and hence `e₁·C_ν(Q)e₁ ≥ Σ⁻¹`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Trial

open InverseAsm

/-- The boundary values `x₁`, as an element of `H¹` of the square. -/
private theorem isH1_coordinate (z : Plane) :
    IsH1 (openSquare z 1) (fun x => x 0) (fun _ => e₁) := by
  have hK : IsCompact (closedSquare z 1) := InverseAsm.isCompact_closedSquare z 1
  obtain ⟨θ, hθ, hθ1⟩ := Spaces.exists_isTest_one_nhds hK isOpen_univ (subset_univ _)
  set W : Plane → ℝ := fun x => θ x * x 0 with hW
  have hWt : IsTest univ W := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    exact ⟨hθ.contDiff.mul hc, hθ.compact.mul_right, subset_univ _⟩
  have hev : ∀ x ∈ openSquare z 1, W =ᶠ[𝓝 x] fun y => y 0 := fun x hx =>
    (hθ1 x (InverseAsm.openSquare_subset_closed z 1 hx)).mono fun y hy => by
      simp only [hW, hy, one_mul]
  have hae := ae_restrict_mem (μ := volume) (InverseAsm.measurableSet_openSquare z 1)
  have hWH : IsH1 (openSquare z 1) W (∇ W) :=
    H1Restrict.proof univ _ (InverseAsm.isOpen_openSquare _ _) (subset_univ _) W _
      (IsTest.isH1 hWt univ Subset.rfl)
  refine hWH.congr_ae
    (hae.mono fun x hx => (hev x hx).eq_of_nhds) (hae.mono fun x hx => ?_)
  have h : HasFDerivAt (fun y : Plane => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [gradient, (hev x hx).fderiv_eq, h.fderiv]
  refine (InnerProductSpace.toDual ℝ Plane).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  rw [InnerProductSpace.toDual_apply_apply, inner_e₁]
  rfl

/-- The cells of the generation `J + 1` are the nine children of the cells of the generation
`J`. -/
private theorem exists_children (z : Plane) (J : ℕ) :
    ∃ m : (Fin 2 → Fin (3 ^ J)) × (Fin 2 → Fin (3 ^ 1)) → (Fin 2 → Fin (3 ^ (J + 1))),
      Function.Bijective m ∧ ∀ q, cell (subCentre z 1 (3 ^ J) q.1) (1 / 3 ^ J) 1 q.2 =
        cell z 1 (J + 1) (m q) := by
  choose m hm using fun q : (Fin 2 → Fin (3 ^ J)) × (Fin 2 → Fin (3 ^ 1)) =>
    cell_cell z 1 J 1 q.1 q.2
  refine ⟨m, ?_, hm⟩
  have hinj : Function.Injective m := by
    intro q q' h
    have hs : (0 : ℝ) < 1 / 3 ^ J := by positivity
    have hcell : cell (subCentre z 1 (3 ^ J) q.1) (1 / 3 ^ J) 1 q.2 =
        cell (subCentre z 1 (3 ^ J) q'.1) (1 / 3 ^ J) 1 q'.2 := by
      rw [hm q, hm q', h]
    have hne : (cell (subCentre z 1 (3 ^ J) q.1) (1 / 3 ^ J) 1 q.2).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := volume) ?_
      exact volume_openSquare_ne_zero _ (side_pos hs 1)
    obtain ⟨x, hx⟩ := hne
    have hx' := hcell ▸ hx
    have h1 : q.1 = q'.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (cell_disjoint one_pos hne)
        (show x ∈ cell z 1 J q.1 from cell_subset hs q.2 hx)
        (show x ∈ cell z 1 J q'.1 from cell_subset hs q'.2 hx')
    refine Prod.ext h1 (by_contra fun h2 => ?_)
    rw [← h1] at hx'
    exact Set.disjoint_left.mp (cell_disjoint hs h2) hx hx'
  refine (Fintype.bijective_iff_injective_and_card m).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_prod, card_index, card_index, card_index]
  ring

/-- The mean of `f` on a cell. -/
private noncomputable def meanOn (z : Plane) (f : Plane → ℝ) (J : ℕ)
    (k : Fin 2 → Fin (3 ^ J)) : ℝ := ⨍ x in cell z 1 J k, f x

/-- `∫ (Π_J f) g`. -/
private noncomputable def approx (z : Plane) (f g : Plane → ℝ) (J : ℕ) : ℝ :=
  ∑ k, meanOn z f J k * ∫ x in cell z 1 J k, g x

private theorem approx_succ_sub (z : Plane) (f : Plane → ℝ) {g : Plane → ℝ}
    (hg : IntegrableOn g (openSquare z 1)) (J : ℕ)
    {m : (Fin 2 → Fin (3 ^ J)) × (Fin 2 → Fin (3 ^ 1)) → (Fin 2 → Fin (3 ^ (J + 1)))}
    (hm : Function.Bijective m)
    (hc : ∀ q, cell (subCentre z 1 (3 ^ J) q.1) (1 / 3 ^ J) 1 q.2 = cell z 1 (J + 1) (m q)) :
    approx z f g (J + 1) - approx z f g J =
      ∑ q, (meanOn z f (J + 1) (m q) - meanOn z f J q.1) * ∫ x in cell z 1 (J + 1) (m q), g x := by
  have hs : (0 : ℝ) < 1 / 3 ^ J := by positivity
  have h1 : approx z f g (J + 1) =
      ∑ q, meanOn z f (J + 1) (m q) * ∫ x in cell z 1 (J + 1) (m q), g x :=
    (Fintype.sum_bijective m hm _ _ fun _ => rfl).symm
  have h2 : approx z f g J =
      ∑ q, meanOn z f J q.1 * ∫ x in cell z 1 (J + 1) (m q), g x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgk : IntegrableOn g (openSquare (subCentre z 1 (3 ^ J) k) (1 / 3 ^ J)) :=
      hg.mono_set (cell_subset one_pos k)
    have h := integral_cells hs 1 hgk
    change ∫ x in cell z 1 J k, g x = _ at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by rw [← hc (k, k')]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

/-- The mean of a continuous function on a cell differs from a value of the function in a set by
at most the oscillation on the set. -/
private theorem dist_meanOn_le {z : Plane} {J : ℕ} {k : Fin 2 → Fin (3 ^ J)} {f : Plane → ℝ}
    (hf : Continuous f) {c x : ℝ} (h : ∀ y ∈ cell z 1 J k, dist (f y) x ≤ c) :
    dist (meanOn z f J k) x ≤ c := by
  have hs : (0 : ℝ) < 1 / 3 ^ J := by positivity
  have hi : IntegrableOn f (cell z 1 J k) :=
    (hf.continuousOn.integrableOn_compact (InverseAsm.isCompact_closedSquare _ _)).mono_set
      (openSquare_subset_closed _ _)
  exact Convex.set_average_mem (convex_closedBall x c) Metric.isClosed_closedBall
    (volume_openSquare_ne_zero _ hs) (volume_openSquare_ne_top _ hs)
    ((ae_restrict_mem (measurableSet_cell k)).mono fun y hy => h y hy) hi

/-- A cell of side `s` and its parent lie in the square of side `5 s` with the centre of the
cell. -/
private theorem parent_subset {z : Plane} {J : ℕ} {k : Fin 2 → Fin (3 ^ J)}
    {n : Fin 2 → Fin (3 ^ (J + 1))} (h : cell z 1 (J + 1) n ⊆ cell z 1 J k) :
    cell z 1 J k ⊆ closedSquare (subCentre z 1 (3 ^ (J + 1)) n) (5 / 3 ^ (J + 1)) := by
  intro x hx i
  have hs : (0 : ℝ) < 1 / 3 ^ (J + 1) := by positivity
  have hcn : subCentre z 1 (3 ^ (J + 1)) n ∈ cell z 1 (J + 1) n := by
    intro j
    rw [sub_self, abs_zero]
    positivity
  have h1 := hx i
  have h2 := h hcn i
  have e : (1 : ℝ) / 3 ^ J = 3 * (1 / 3 ^ (J + 1)) := by
    rw [pow_succ]; field_simp
  have e' : (5 : ℝ) / 3 ^ (J + 1) = 5 * (1 / 3 ^ (J + 1)) := by ring
  rw [e] at h1 h2
  rw [e']
  set t : ℝ := 1 / 3 ^ (J + 1) with ht
  -- the centres differ by an integer multiple of the side of the child
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      subCentre z 1 (3 ^ (J + 1)) n i - subCentre z 1 (3 ^ J) k i = t * m := by
    refine ⟨((n i : ℕ) : ℤ) - 3 * ((k i : ℕ) : ℤ) - 1, ?_⟩
    rw [subCentre_apply, subCentre_apply, e, ← ht]
    push_cast
    ring
  have h6 : |subCentre z 1 (3 ^ (J + 1)) n i - subCentre z 1 (3 ^ J) k i| ≤ t := by
    rw [hm, abs_mul, abs_of_pos hs] at h2 ⊢
    have h4 : |(m : ℝ)| < 2 :=
      lt_of_mul_lt_mul_left (show t * |(m : ℝ)| < t * 2 by linarith) hs.le
    have h5 : |m| < 2 := by exact_mod_cast h4
    have h7 : |(m : ℝ)| ≤ 1 := by exact_mod_cast (show |m| ≤ 1 by omega)
    exact mul_le_of_le_one_right hs.le h7
  have h3 := abs_sub_le (x i) (subCentre z 1 (3 ^ J) k i) (subCentre z 1 (3 ^ (J + 1)) n i)
  rw [abs_sub_comm (subCentre z 1 (3 ^ J) k i)] at h3
  linarith

private theorem norm_sub_centre_le {c x : Plane} {s : ℝ} (hs : 0 < s) (hx : x ∈ openSquare c s) :
    ‖x - c‖ ≤ s := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  have h : ∀ i, ‖(x - c) i‖ ^ 2 ≤ (s / 2) ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs, PiLp.sub_apply]; exact (hx i).le) 2
  refine (add_le_add (h 0) (h 1)).trans ?_
  nlinarith [mul_pos hs hs]

/-- `Π_J f → f` uniformly, so `∫ (Π_J f) g → ∫ f g`. -/
private theorem tendsto_approx (z : Plane) {f : Plane → ℝ} (hf : Continuous f) {g : Plane → ℝ}
    (hg : IntegrableOn g (openSquare z 1)) :
    Tendsto (approx z f g) atTop (𝓝 (∫ x in openSquare z 1, f x * g x)) := by
  have hfg : IntegrableOn (fun x => f x * g x) (openSquare z 1) := by
    obtain ⟨C, hC⟩ := (InverseAsm.isCompact_closedSquare z 1).exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.bdd_mul (c := C) hg hf.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_openSquare z 1)).mono fun x hx =>
        hC x (openSquare_subset_closed z 1 hx))
  set I := ∫ x in openSquare z 1, |g x| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  set η := ε / (I + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((InverseAsm.isCompact_closedSquare z 1).uniformContinuousOn_of_continuous hf.continuousOn)
    η hη0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (show (1 / 3 : ℝ) < 1 by norm_num)
  refine ⟨N, fun J hJ => ?_⟩
  have hs : (1 : ℝ) / 3 ^ J < δ / 2 := by
    rw [← one_div_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ) hN
  have hs0 : (0 : ℝ) < 1 / 3 ^ J := by positivity
  -- on each cell the mean of `f` is close to `f`
  have hcell : ∀ k : Fin 2 → Fin (3 ^ J), ∀ x ∈ cell z 1 J k, |meanOn z f J k - f x| ≤ η := by
    intro k x hx
    rw [← Real.dist_eq]
    refine dist_meanOn_le hf fun y hy => (huc y ?_ x ?_ ?_).le
    · exact openSquare_subset_closed z 1 (cell_subset one_pos k hy)
    · exact openSquare_subset_closed z 1 (cell_subset one_pos k hx)
    · have hxy : ‖y - x‖ ≤ 2 * (1 / 3 ^ J) := by
        have h1 := norm_sub_centre_le hs0 hx
        have h2 := norm_sub_centre_le hs0 hy
        have := norm_sub_le_norm_sub_add_norm_sub y (subCentre z 1 (3 ^ J) k) x
        rw [norm_sub_rev (subCentre z 1 (3 ^ J) k)] at this
        linarith
      rw [dist_eq_norm]
      linarith
  rw [Real.dist_eq]
  have e : approx z f g J - ∫ x in openSquare z 1, f x * g x =
      ∑ k, ∫ x in cell z 1 J k, (meanOn z f J k - f x) * g x := by
    rw [integral_cells one_pos J hfg, approx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_mul]
    rw [integral_sub ((hg.mono_set (cell_subset one_pos k)).const_mul _)
      (hfg.mono_set (cell_subset one_pos k)), integral_const_mul]
  rw [e]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hk : ∀ k : Fin 2 → Fin (3 ^ J),
      |∫ x in cell z 1 J k, (meanOn z f J k - f x) * g x| ≤
        η * ∫ x in cell z 1 J k, |g x| := by
    intro k
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hg.mono_set (cell_subset one_pos k)).abs.const_mul η)
      ((ae_restrict_mem (measurableSet_cell k)).mono fun x hx => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcell k x hx) (abs_nonneg _)
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => hk k) ?_
  rw [← Finset.mul_sum, ← integral_cells one_pos J hg.abs, ← hI, hη, div_mul_eq_mul_div,
    div_lt_iff₀ (by linarith)]
  nlinarith

/-- The integral of a component of `∇u` over a cell, by (1.9), proof of Lemma 8.2. -/
private theorem abs_integral_cell_le (z : Plane) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsWeakSolution (openSquare z 1) ν f 0 u p) (J : ℕ)
    (n : Fin 2 → Fin (3 ^ J)) :
    |∫ x in cell z 1 J n, -(p x 1)| ≤ √(((9 : ℝ) ^ J)⁻¹ * coarseNorm (cell z 1 J n) ν f) *
      √(ν * ∫ x in cell z 1 J n, ‖p x‖ ^ 2) := by
  have hs : (0 : ℝ) < 1 / 3 ^ J := by positivity
  have hs2 : (1 / 3 ^ J : ℝ) ^ 2 = ((9 : ℝ) ^ J)⁻¹ := by
    rw [div_pow, one_pow, one_div, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsol : IsWeakSolution (cell z 1 J n) ν f 0 u p :=
    sol_restrict H1Restrict.proof H10Extend.proof (isOpen_openSquare _ _) (isOpen_openSquare _ _)
      (cell_subset one_pos n) hu
  have hM := MeanResponse.proof (subCentre z 1 (3 ^ J) n) (1 / 3 ^ J) ν hs hν f
    f.continuous.continuousOn u p hsol
  change ‖⨍ x in cell z 1 J n, p x‖ ^ 2 ≤
    coarseNorm (cell z 1 J n) ν f * (ν * ⨍ x in cell z 1 J n, ‖p x‖ ^ 2) at hM
  have havg : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Plane → F),
      ⨍ x in cell z 1 J n, g x = ((9 : ℝ) ^ J)⁻¹⁻¹ • ∫ x in cell z 1 J n, g x := by
    intro F _ _ g
    rw [← hs2]
    exact setAverage_square _ hs g
  rw [havg, havg, inv_inv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul] at hM
  have hi : Integrable p (volume.restrict (cell z 1 J n)) := by
    have : IsFiniteMeasure (volume.restrict (cell z 1 J n)) :=
      isFiniteMeasure_square (subCentre z 1 (3 ^ J) n) hs
    exact hsol.gradMemLp.integrable one_le_two
  have hcomp : |∫ x in cell z 1 J n, -(p x 1)| ≤ ‖∫ x in cell z 1 J n, p x‖ := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hi
    change ∫ x in cell z 1 J n, p x 1 = (∫ x in cell z 1 J n, p x) 1 at h
    rw [integral_neg, abs_neg, h, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  set c := coarseNorm (cell z 1 J n) ν f with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set w : ℝ := ((9 : ℝ) ^ J)⁻¹ with hw
  have hw0 : 0 < w := by positivity
  set E := ν * ∫ x in cell z 1 J n, ‖p x‖ ^ 2 with hE
  set I := ‖∫ x in cell z 1 J n, p x‖ with hI
  have hmain : I ^ 2 ≤ w * c * E := by
    have h := mul_le_mul_of_nonneg_left hM (sq_nonneg w)
    have e1 : w ^ 2 * (((9 : ℝ) ^ J) ^ 2 * I ^ 2) = I ^ 2 := by rw [hw]; field_simp
    have e2 : w ^ 2 * (c * (ν * ((9 : ℝ) ^ J * ∫ x in cell z 1 J n, ‖p x‖ ^ 2))) = w * c * E := by
      rw [hE, hw]; field_simp
    rwa [e1, e2] at h
  refine hcomp.trans ?_
  rw [← Real.sqrt_mul (mul_nonneg hw0.le hc0)]
  exact Real.le_sqrt_of_sq_le hmain

/-- One scale of the telescoping sum, proof of Lemma 8.2. -/
private theorem abs_approx_succ_sub_le (z : Plane) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsWeakSolution (openSquare z 1) ν f 0 u p)
    (J : ℕ) :
    |approx z f (fun x => -(p x 1)) (J + 1) - approx z f (fun x => -(p x 1)) J| ≤
      √(∑ n : Fin 2 → Fin (3 ^ (J + 1)), ((9 : ℝ) ^ (J + 1))⁻¹ *
        osc f (closedSquare (subCentre z 1 (3 ^ (J + 1)) n) (5 / 3 ^ (J + 1))) ^ 2 *
        coarseNorm (cell z 1 (J + 1) n) ν f) *
      √(ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2) := by
  have := isFiniteMeasure_square z one_pos
  have hp : Integrable p (volume.restrict (openSquare z 1)) :=
    hu.gradMemLp.integrable one_le_two
  have hg : IntegrableOn (fun x => -(p x 1)) (openSquare z 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp hp).neg
  obtain ⟨m, hm, hc⟩ := exists_children z J
  rw [approx_succ_sub z f hg J hm hc]
  set e := Equiv.ofBijective m hm with he
  have hre : (∑ q, (meanOn z f (J + 1) (m q) - meanOn z f J q.1) *
      ∫ x in cell z 1 (J + 1) (m q), -(p x 1)) =
      ∑ n, (meanOn z f (J + 1) n - meanOn z f J (e.symm n).1) *
        ∫ x in cell z 1 (J + 1) n, -(p x 1) := by
    refine Fintype.sum_equiv e _ _ fun q => ?_
    rw [e.symm_apply_apply]
    rfl
  rw [hre]
  set o : (Fin 2 → Fin (3 ^ (J + 1))) → ℝ := fun n =>
    osc f (closedSquare (subCentre z 1 (3 ^ (J + 1)) n) (5 / 3 ^ (J + 1))) with ho
  -- the two means differ by at most the oscillation
  have hmean : ∀ n, |meanOn z f (J + 1) n - meanOn z f J (e.symm n).1| ≤ o n := by
    intro n
    set k := (e.symm n).1 with hk
    have hsub : cell z 1 (J + 1) n ⊆ cell z 1 J k := by
      have h1 : m (e.symm n) = n := e.apply_symm_apply n
      have h2 := cell_subset (z := subCentre z 1 (3 ^ J) (e.symm n).1) (l := 1 / 3 ^ J)
        (show (0 : ℝ) < 1 / 3 ^ J by positivity) (e.symm n).2
      rwa [hc, h1] at h2
    have hP := parent_subset hsub
    have hosc : ∀ a ∈ cell z 1 J k, ∀ b ∈ cell z 1 J k, dist (f a) (f b) ≤ o n :=
      fun a ha b hb => Metric.dist_le_diam_of_mem
        ((InverseAsm.isCompact_closedSquare _ _).image f.continuous).isBounded
        (mem_image_of_mem f (hP ha)) (mem_image_of_mem f (hP hb))
    rw [← Real.dist_eq, dist_comm]
    refine dist_meanOn_le f.continuous fun a ha => ?_
    rw [dist_comm]
    exact dist_meanOn_le f.continuous fun b hb => hosc b (hsub hb) a ha
  set a : (Fin 2 → Fin (3 ^ (J + 1))) → ℝ := fun n =>
    ((9 : ℝ) ^ (J + 1))⁻¹ * o n ^ 2 * coarseNorm (cell z 1 (J + 1) n) ν f with ha
  set E : (Fin 2 → Fin (3 ^ (J + 1))) → ℝ := fun n =>
    ν * ∫ x in cell z 1 (J + 1) n, ‖p x‖ ^ 2 with hE
  have hc0 : ∀ n : Fin 2 → Fin (3 ^ (J + 1)), 0 ≤ coarseNorm (cell z 1 (J + 1) n) ν f :=
    fun n => norm_nonneg _
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hc0 n)
  have hE0 : ∀ n, 0 ≤ E n := fun n => mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)
  have hterm : ∀ n, |(meanOn z f (J + 1) n - meanOn z f J (e.symm n).1) *
      ∫ x in cell z 1 (J + 1) n, -(p x 1)| ≤ √(a n) * √(E n) := by
    intro n
    have ho0 : 0 ≤ o n := Metric.diam_nonneg
    have h1 := abs_integral_cell_le z hν f hu (J + 1) n
    have e1 : √(a n) =
        o n * √(((9 : ℝ) ^ (J + 1))⁻¹ * coarseNorm (cell z 1 (J + 1) n) ν f) := by
      simp only [ha]
      rw [mul_right_comm, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ho0]
    rw [abs_mul, e1, mul_assoc]
    exact mul_le_mul (hmean n) h1 (abs_nonneg _) ho0
  have hsum : ∑ n, E n = ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2 := by
    have hi : IntegrableOn (fun x => ‖p x‖ ^ 2) (openSquare z 1) :=
      (memLp_two_iff_integrable_sq_norm hu.gradMemLp.aestronglyMeasurable).1 hu.gradMemLp
    rw [integral_cells one_pos (J + 1) hi, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => hterm n).trans ?_)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  simp only [Real.sq_sqrt (ha0 _), Real.sq_sqrt (hE0 _), hsum]

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial InverseAsm

/-- The bound `e₁·C_ν(Q)e₁ ≥ (2ν + Z²)⁻¹`, proof of Lemma 8.2. -/
theorem AffineResponse.proof : AffineResponse.Stmt := by
  intro z f ν hν
  change 1 ≤ ENNReal.ofReal (responseForm (openSquare z 1) ν f e₁) *
    (ENNReal.ofReal (2 * ν) + scaleSum z ν f ^ 2)
  have := isFiniteMeasure_square z one_pos
  obtain ⟨u, p, hu, h10, hmean⟩ := exists_solution z hν f (isH1_coordinate z)
  have hQ : volume.real (openSquare z 1) = 1 := by
    rw [volume_real_openSquare z one_pos, one_pow]
  have hmean' : ∫ x in openSquare z 1, p x = e₁ := by
    rw [hmean, setIntegral_const, hQ, one_smul]
  have hp0 : (∫ x in openSquare z 1, p x) 0 = 1 := by
    rw [hmean']; simp [e₁]
  obtain ⟨hpos, hEpos, hone⟩ := one_le_responseForm_mul z hν f hu (σ := 1) (one_pow 2) hp0
  set R := responseForm (openSquare z 1) ν f e₁ with hR
  set E := ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2 with hE
  by_cases htop : scaleSum z ν f = ⊤
  · rw [htop, ENNReal.top_pow two_ne_zero, add_top, ENNReal.mul_top]
    · exact le_top
    · simpa using hpos
  set Z := (scaleSum z ν f).toReal with hZ
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hp : Integrable p (volume.restrict (openSquare z 1)) :=
    hu.gradMemLp.integrable one_le_two
  have hcoord : ∀ i : Fin 2, Integrable (fun x => p x i) (volume.restrict (openSquare z 1)) ∧
      ∫ x in openSquare z 1, p x i = e₁ i := by
    intro i
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hp, ?_⟩
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hp
    change ∫ x in openSquare z 1, p x i = (∫ x in openSquare z 1, p x) i at h
    rw [h, hmean']
  set g : Plane → ℝ := fun x => -(p x 1) with hg
  have hgi : IntegrableOn g (openSquare z 1) := (hcoord 1).1.neg
  have hg0 : ∫ x in openSquare z 1, g x = 0 := by
    rw [integral_neg, (hcoord 1).2]
    simp [e₁]
  -- the energy identity
  have hfg : IntegrableOn (fun x => f x * g x) (openSquare z 1) := by
    obtain ⟨C, hC⟩ := (InverseAsm.isCompact_closedSquare z 1).exists_bound_of_continuousOn
      f.continuous.continuousOn
    exact Integrable.bdd_mul (c := C) hgi f.continuous.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_openSquare z 1)).mono fun x hx =>
        hC x (openSquare_subset_closed z 1 hx))
  have hen : E = ν + ∫ x in openSquare z 1, f x * g x := by
    have hsq : IntegrableOn (fun x => ‖p x‖ ^ 2) (openSquare z 1) :=
      (memLp_two_iff_integrable_sq_norm hu.gradMemLp.aestronglyMeasurable).1 hu.gradMemLp
    have h0 := hu.eqn _ _ h10
    simp only [Pi.zero_apply, zero_mul, integral_zero, Pi.sub_apply] at h0
    have e : ∀ x, ⟪flux ν f p x, p x - e₁⟫ =
        ν * ‖p x‖ ^ 2 - ν * p x 0 - f x * g x := by
      intro x
      simp only [hg, flux, e₁, rot, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
        Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true,
        one_ne_zero, ite_false]
      ring
    simp only [e] at h0
    have i1 : Integrable (fun x => ν * ‖p x‖ ^ 2) (volume.restrict (openSquare z 1)) :=
      hsq.const_mul ν
    have i2 : Integrable (fun x => ν * p x 0) (volume.restrict (openSquare z 1)) :=
      (hcoord 0).1.const_mul ν
    have i3 : Integrable (fun x => ν * ‖p x‖ ^ 2 - ν * p x 0)
        (volume.restrict (openSquare z 1)) := i1.sub i2
    rw [integral_sub i3 hfg, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      (hcoord 0).2] at h0
    have e0 : e₁ 0 = 1 := by simp [e₁]
    rw [e0, mul_one] at h0
    rw [hE]
    linarith
  -- the sum over the scales
  set A : ℕ → ℝ := fun j => ∑ n : Fin 2 → Fin (3 ^ (j + 1)), ((9 : ℝ) ^ (j + 1))⁻¹ *
    osc f (closedSquare (subCentre z 1 (3 ^ (j + 1)) n) (5 / 3 ^ (j + 1))) ^ 2 *
    coarseNorm (cell z 1 (j + 1) n) ν f with hA
  have hscale : scaleSum z ν f = ∑' j, ENNReal.ofReal (√(A j)) := by
    refine tsum_congr fun j => ?_
    have h0 : ∀ n : Fin 2 → Fin (3 ^ (j + 1)), 0 ≤ ((9 : ℝ) ^ (j + 1))⁻¹ *
        osc f (closedSquare (subCentre z 1 (3 ^ (j + 1)) n) (5 / 3 ^ (j + 1))) ^ 2 *
        coarseNorm (cell z 1 (j + 1) n) ν f := fun n =>
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (norm_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => h0 n,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun n _ => h0 n) (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hpart : ∀ J, ∑ j ∈ Finset.range J, √(A j) ≤ Z := by
    intro J
    refine (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _, hscale]
    exact ENNReal.sum_le_tsum _
  have hzero : approx z f g 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [cell_zero, hg0, mul_zero]
  have hbound : ∀ J, |approx z f g J| ≤ Z * √E := by
    intro J
    have h1 : approx z f g J = ∑ j ∈ Finset.range J, (approx z f g (j + 1) - approx z f g j) := by
      rw [Finset.sum_range_sub (approx z f g), hzero, sub_zero]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_approx_succ_sub_le z hν f hu j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpart J) (Real.sqrt_nonneg _)
  have hlim : |∫ x in openSquare z 1, f x * g x| ≤ Z * √E :=
    le_of_tendsto' (tendsto_approx z f.continuous hgi).abs hbound
  have hE2 : E ≤ 2 * ν + Z ^ 2 := by
    have h1 := (le_abs_self _).trans hlim
    have h2 := Real.sq_sqrt hEpos.le
    nlinarith [sq_nonneg (Z - √E)]
  have hZe : scaleSum z ν f = ENNReal.ofReal Z := (ENNReal.ofReal_toReal htop).symm
  rw [hZe, ← ENNReal.ofReal_pow hZ0, ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (hone.trans (mul_le_mul_of_nonneg_left hE2 hpos.le))

end PlanarASD
