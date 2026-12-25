module

public import PlanarASD.Statements.Background.Gauss.Noise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import PlanarASD.Proofs.Gauss.Product.Approx
import PlanarASD.Proofs.Gauss.Product.Core
import PlanarASD.Proofs.Gauss.Product.Law

/-! # The product inequality

Proof of `ProductInequality.Stmt`, the inequality of Lemma 4.7. The smooth case is `prod_core`; here
are the bound of the covariances (4.13), the limit of the proof of Lemma 4.7 and the monotone limit
for unbounded functions. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace PlanarASD

namespace GaussProduct

/-- (4.13) in the form that is used. -/
theorem norm_sum_sq_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {ρ : ι → ι → ℝ} {q : ℝ} (hρ : ∀ i j, ρ i j = ρ j i) (hρ₀ : ∀ i j, 0 ≤ ρ i j)
    (hsum : ∀ i, ∑ j, ρ i j ≤ q) (h : ι → H)
    (hh : ∀ i j, |⟪h i, h j⟫_ℝ| ≤ ρ i j * (‖h i‖ * ‖h j‖)) :
    ‖∑ i, h i‖ ^ 2 ≤ q * ∑ i, ‖h i‖ ^ 2 := by
  have h1 : ∀ i j, ⟪h i, h j⟫_ℝ ≤ ρ i j * ‖h i‖ ^ 2 / 2 + ρ j i * ‖h j‖ ^ 2 / 2 := fun i j => by
    have := (le_abs_self _).trans (hh i j)
    rw [hρ j i]
    nlinarith [mul_nonneg (hρ₀ i j) (sq_nonneg (‖h i‖ - ‖h j‖))]
  have h2 : ∑ i, ∑ j, ρ i j * ‖h i‖ ^ 2 / 2 ≤ q * (∑ i, ‖h i‖ ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (hsum i) (sq_nonneg ‖h i‖)
    linarith
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ρ j i * ‖h j‖ ^ 2 / 2)]
  linarith

/-- Convergence almost everywhere from summable errors in `L¹`. -/
theorem ae_tendsto_of_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → ℝ}
    {f : ℕ → α → ℝ} (hi : ∀ m, Integrable (fun x => |u x - f m x|) ν)
    (h : ∀ m, ∫ x, |u x - f m x| ∂ν ≤ (1 / 2) ^ m) :
    ∀ᵐ x ∂ν, Tendsto (fun m => f m x) atTop (𝓝 (u x)) := by
  have h1 : ∫⁻ x, ∑' m, ENNReal.ofReal |u x - f m x| ∂ν ≠ ∞ := by
    rw [lintegral_tsum fun m => (hi m).1.aemeasurable.ennreal_ofReal]
    refine ne_top_of_le_ne_top (b := ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m)) ?_
      (ENNReal.tsum_le_tsum fun m => ?_)
    · exact summable_geometric_two.tsum_ofReal_ne_top
    · rw [← ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h m)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    fun m => (hi m).1.aemeasurable.ennreal_ofReal) h1] with x hx
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h3
  have h4 := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
  simpa using (tendsto_const_nhds (x := u x)).sub h4

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ} {ι : Type*} [Fintype ι]

/-- Lemma 4.7 for smooth functions with values in `[0, 1]`. -/
private theorem smooth_case (hW : IsIsonormal W P) {G : ι → Submodule ℝ H} {q : ℝ} (hq : 1 ≤ q)
    (hG : ∀ h : ι → H, (∀ i, h i ∈ G i) → ‖∑ i, h i‖ ^ 2 ≤ q * ∑ i, ‖h i‖ ^ 2)
    {f : ι → (H → ℝ) → ℝ} (hf : ∀ i, SmoothOn (G i : Set H) (f i))
    (hf1 : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∫ v, ∏ i, (f i v + c) ^ q⁻¹ ∂(pathLaw W P) ≤
      ∏ i, (∫ v, (f i v + c) ∂(pathLaw W P)) ^ q⁻¹ := by
  classical
  have hq0 : 0 < q := one_pos.trans_le hq
  have hf' : ∀ i, SmoothOn (G i : Set H) fun x => f i x + c :=
      fun i => (hf i).add (smoothOn_const c)
  choose S K a h1 h2 using hf'
  have hS : ∀ i, S i ⊆ Finset.univ.biUnion S := fun i =>
    Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  have hK : ∀ i, K i ≤ c + ∑ i, K i := fun i => by
    have := Finset.single_le_sum (f := K) (fun j _ => (h1 j).nonneg) (Finset.mem_univ i)
    linarith
  choose a' h3 h4 using fun i => (h1 i).enlarge (hS i) (hK i)
  refine prod_core (stepLaw hW) h3 hc
    (by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (h1 j).nonneg; linarith)
    (fun i x => by linarith [(hf1 i x).1]) (by positivity) (inv_le_one_of_one_le₀ hq)
    (𝒢 := fun i => (G i : Set H)) (fun i k hk => h4 i k (h2 i k hk)) fun α hα => ?_
  have e : ∀ v : H → ℝ, ∑ i, ∑ k ∈ Finset.univ.biUnion S, α i k * v k =
      ∑ k ∈ Finset.univ.biUnion S, (∑ i, α i k) * v k := fun v => by
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  simp only [e, integral_pathLaw_sum_sq hW]
  have := hG (fun i => ∑ k ∈ Finset.univ.biUnion S, α i k • k) fun i =>
    Submodule.sum_mem _ fun k _ => by
      by_cases hk : k ∈ G i
      · exact (G i).smul_mem _ hk
      · rw [hα i k hk, zero_smul]; exact (G i).zero_mem
  rw [Finset.sum_comm] at this
  simp only [← Finset.sum_smul] at this
  rwa [inv_mul_le_iff₀ hq0]

/-- Lemma 4.7 for functions with values in `[0, 1]`. -/
private theorem unit_case (hW : IsIsonormal W P) {G : ι → Submodule ℝ H} {q : ℝ} (hq : 1 ≤ q)
    (hG : ∀ h : ι → H, (∀ i, h i ∈ G i) → ‖∑ i, h i‖ ^ 2 ≤ q * ∑ i, ‖h i‖ ^ 2)
    {u : ι → (H → ℝ) → ℝ} (hu : ∀ i, Measurable[coordSigma (G i : Set H)] (u i))
    (hu1 : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) :
    ∫ v, ∏ i, u i v ^ q⁻¹ ∂(pathLaw W P) ≤ ∏ i, (∫ v, u i v ∂(pathLaw W P)) ^ q⁻¹ := by
  have := isProbabilityMeasure_pathLaw hW
  have hq0 : 0 < q := one_pos.trans_le hq
  have hp : 0 ≤ q⁻¹ := by positivity
  set ν := pathLaw W P
  have mu : ∀ i, Measurable (u i) := fun i => (hu i).mono (coordSigma_le _) le_rfl
  choose f h1 h2 h3 using fun (m : ℕ) (i : ι) =>
    approx_of_measurable (ν := ν) (hu i) (hu1 i) ((1 / 2) ^ m) (by positivity)
  have ii : ∀ m i, Integrable (fun x => |u i x - f m i x|) ν := fun m i =>
    ((integrable_unit (mu i) (hu1 i)).sub (integrable_unit (h1 m i).measurable (h2 m i))).abs
  let c : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have c0 : ∀ m, 0 < c m := fun m => by positivity
  have c1 : ∀ m, c m ≤ 1 := fun m => by
    simp only [c]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have key := fun m => smooth_case hW hq hG (h1 m) (h2 m) (c0 m)
  have cr : Continuous fun x : ℝ => x ^ q⁻¹ := Real.continuous_rpow_const hp
  refine le_of_tendsto_of_tendsto' (b := atTop) ?_ ?_ key
  · refine tendsto_integral_of_dominated_convergence (fun _ => ∏ _i : ι, (2 : ℝ) ^ q⁻¹)
      (fun m => (Finset.measurable_fun_prod _ fun i _ =>
        ((h1 m i).measurable.add_const _).pow_const _).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      have h0 : 0 ≤ f m i x + c m := by linarith [(h2 m i x).1, c0 m]
      rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact Real.rpow_le_rpow h0 (by linarith [(h2 m i x).2, c1 m]) hp
    · have : ∀ᵐ x ∂ν, ∀ i, Tendsto (fun m => f m i x) atTop (𝓝 (u i x)) :=
        ae_all_iff.2 fun i => ae_tendsto_of_integral_le (fun m => ii m i) fun m => h3 m i
      filter_upwards [this] with x hx
      refine tendsto_finsetProd _ fun i _ => (cr.tendsto _).comp ?_
      simpa using (hx i).add hc
  · refine tendsto_finsetProd _ fun i _ => ?_
    have h4 : Tendsto (fun m => ∫ x, f m i x ∂ν) atTop (𝓝 (∫ x, u i x ∂ν)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [dist_comm, Real.dist_eq, ← integral_sub (integrable_unit (mu i) (hu1 i))
        (integrable_unit (h1 m i).measurable (h2 m i))]
      exact abs_integral_le_integral_abs.trans (h3 m i)
    have h5 : ∀ m, ∫ x, (f m i x + c m) ∂ν = ∫ x, f m i x ∂ν + c m := fun m => by
      rw [integral_add (integrable_unit (h1 m i).measurable (h2 m i)) (integrable_const _)]
      simp
    have h6 : Tendsto (fun m => ∫ x, (f m i x + c m) ∂ν) atTop (𝓝 (∫ x, u i x ∂ν)) := by
      simp only [h5]
      simpa using h4.add hc
    exact (cr.tendsto _).comp h6

/-- Lemma 4.7 for functions with values in `[0, N]`. -/
private theorem bounded_case (hW : IsIsonormal W P) {G : ι → Submodule ℝ H} {q : ℝ} (hq : 1 ≤ q)
    (hG : ∀ h : ι → H, (∀ i, h i ∈ G i) → ‖∑ i, h i‖ ^ 2 ≤ q * ∑ i, ‖h i‖ ^ 2)
    {F : ι → (H → ℝ) → ℝ≥0∞} (hF : ∀ i, Measurable[coordSigma (G i : Set H)] (F i))
    {N : ℕ} (hN : 0 < N) (hFN : ∀ i x, F i x ≤ N) :
    ∫⁻ v, ∏ i, F i v ∂(pathLaw W P) ≤ ∏ i, (∫⁻ v, F i v ^ q ∂(pathLaw W P)) ^ (1 / q) := by
  have := isProbabilityMeasure_pathLaw hW
  have hq0 : 0 < q := one_pos.trans_le hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set ν := pathLaw W P
  let v : ι → (H → ℝ) → ℝ := fun i x => (F i x).toReal / N
  have v1 : ∀ i x, 0 ≤ v i x ∧ v i x ≤ 1 := fun i x => by
    refine ⟨by positivity, (div_le_one hN0).2 ?_⟩
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (hFN i x)
  have mv : ∀ i, Measurable[coordSigma (G i : Set H)] (v i) := fun i =>
    (measurable_id.div_const (N : ℝ)).comp (ENNReal.measurable_toReal.comp (hF i))
  have mv' : ∀ i, Measurable (v i) := fun i => (mv i).mono (coordSigma_le _) le_rfl
  have eF : ∀ i x, F i x = ENNReal.ofReal (N * v i x) := fun i x => by
    simp only [v]
    rw [mul_div_cancel₀ _ hN0.ne', ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (hFN i x))]
  have w1 : ∀ i x, 0 ≤ v i x ^ q ∧ v i x ^ q ≤ 1 := fun i x =>
    ⟨Real.rpow_nonneg (v1 i x).1 _, Real.rpow_le_one (v1 i x).1 (v1 i x).2 hq0.le⟩
  have key := unit_case hW hq hG (u := fun i x => v i x ^ q)
    (fun i => (measurable_id.pow_const q).comp (mv i)) w1
  have e1 : ∀ i x, (v i x ^ q) ^ q⁻¹ = v i x := fun i x => Real.rpow_rpow_inv (v1 i x).1 hq0.ne'
  simp only [e1] at key
  have pr : ∀ x, 0 ≤ ∏ i, v i x ∧ ∏ i, v i x ≤ 1 := fun x =>
    ⟨Finset.prod_nonneg fun i _ => (v1 i x).1,
      Finset.prod_le_one₀ (fun i _ => (v1 i x).1) fun i _ => (v1 i x).2⟩
  have L : ∫⁻ x, ∏ i, F i x ∂ν = (∏ _i : ι, ENNReal.ofReal N) * ENNReal.ofReal
      (∫ x, ∏ i, v i x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_unit (Finset.measurable_fun_prod _ fun i _ => mv' i) pr)
      (ae_of_all _ fun x => (pr x).1), ← lintegral_const_mul' _ _
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (v1 i x).1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [eF, ENNReal.ofReal_mul hN0.le]
  have R : ∀ i, (∫⁻ x, F i x ^ q ∂ν) ^ (1 / q) =
      ENNReal.ofReal N * ENNReal.ofReal ((∫ x, v i x ^ q ∂ν) ^ q⁻¹) := fun i => by
    have h0 : 0 ≤ ∫ x, v i x ^ q ∂ν := integral_nonneg fun x => (w1 i x).1
    have : ∫⁻ x, F i x ^ q ∂ν = ENNReal.ofReal N ^ q * ENNReal.ofReal (∫ x, v i x ^ q ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_unit ((mv' i).pow_const q) (w1 i))
        (ae_of_all _ fun x => (w1 i x).1), ← lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun x => ?_
      rw [eF, ENNReal.ofReal_mul hN0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (v1 i x).1 hq0.le]
    rw [this, one_div, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.rpow_rpow_inv hq0.ne', ENNReal.ofReal_rpow_of_nonneg h0 (by positivity)]
  rw [L]
  simp only [R]
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ =>
    Real.rpow_nonneg (integral_nonneg fun x => (w1 i x).1) _]
  gcongr

/-- Products commute with increasing truncation. -/
private theorem prod_min_iSup {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) :
    ∏ i, a i = ⨆ N : ℕ, ∏ i, min (a i) N := by
  classical
  have mono : ∀ s : Finset ι, Monotone fun N : ℕ => ∏ i ∈ s, min (a i) (N : ℝ≥0∞) :=
    fun s m n h => Finset.prod_le_prod fun i _ => min_le_min le_rfl (by exact_mod_cast h)
  have one : ∀ x : ℝ≥0∞, x = ⨆ N : ℕ, min x (N : ℝ≥0∞) := fun x => by
    refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  suffices ∀ s : Finset ι, ∏ i ∈ s, a i = ⨆ N : ℕ, ∏ i ∈ s, min (a i) (N : ℝ≥0∞) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    conv_lhs => rw [ih, one (a i)]
    have m1 : Monotone fun N : ℕ => min (a i) (N : ℝ≥0∞) :=
      fun m n h => min_le_min le_rfl (by exact_mod_cast h)
    refine le_antisymm ?_ (iSup_le fun n => mul_le_mul'
      (le_iSup (fun N : ℕ => min (a i) (N : ℝ≥0∞)) n)
      (le_iSup (fun N : ℕ => ∏ i ∈ s, min (a i) (N : ℝ≥0∞)) n))
    rw [ENNReal.iSup_mul]
    refine iSup_le fun m => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    exact (mul_le_mul' (m1 (le_max_left m n)) (mono s (le_max_right m n))).trans
      (le_iSup (fun N : ℕ => min (a i) (N : ℝ≥0∞) * ∏ i ∈ s, min (a i) (N : ℝ≥0∞)) (max m n))

/-- Lemma 4.7 for any finite index set. -/
theorem lintegral_prod_le (hW : IsIsonormal W P) {G : ι → Submodule ℝ H} {q : ℝ} (hq : 1 ≤ q)
    (hG : ∀ h : ι → H, (∀ i, h i ∈ G i) → ‖∑ i, h i‖ ^ 2 ≤ q * ∑ i, ‖h i‖ ^ 2)
    {F : ι → (H → ℝ) → ℝ≥0∞} (hF : ∀ i, Measurable[pathSigma (G i)] (F i)) :
    ∫⁻ ω, ∏ i, F i (fun g => W g ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (fun g => W g ω) ^ q ∂P) ^ (1 / q) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hF' : ∀ i, Measurable[coordSigma (G i : Set H)] (F i) := hF
  have mF : ∀ i, Measurable (F i) := fun i => (hF' i).mono (coordSigma_le _) le_rfl
  have t : ∀ f : (H → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (fun g => W g ω) ∂P = ∫⁻ v, f v ∂(pathLaw W P) := fun f hf =>
    (lintegral_map hf hW.path_measurable).symm
  rw [t (fun v => ∏ i, F i v) (Finset.measurable_fun_prod _ fun i _ => mF i)]
  simp only [fun i => t (fun v => F i v ^ q) ((mF i).pow_const q)]
  have mm : ∀ N : ℕ, Measurable fun v => ∏ i, min (F i v) (N : ℝ≥0∞) := fun N =>
    Finset.measurable_fun_prod _ fun i _ => (mF i).min measurable_const
  have mono : Monotone fun (N : ℕ) v => ∏ i, min (F i v) (N : ℝ≥0∞) := fun m n h v =>
    Finset.prod_le_prod fun i _ => min_le_min le_rfl (by exact_mod_cast h)
  simp only [fun v => prod_min_iSup fun i => F i v]
  rw [lintegral_iSup mm mono]
  refine iSup_le fun N => ?_
  refine (lintegral_mono (mono N.le_succ)).trans ?_
  refine (bounded_case hW hq hG (F := fun i v => min (F i v) (N.succ : ℝ≥0∞))
    (fun i => (measurable_id.min measurable_const).comp (hF' i)) N.succ_pos
    fun i x => min_le_right _ _).trans ?_
  refine Finset.prod_le_prod fun i _ => ?_
  gcongr
  exact min_le_left _ _

end GaussProduct

/-- The inequality of Lemma 4.7. -/
theorem ProductInequality.proof : ProductInequality.Stmt := by
  intro H Ω _ _ _ _ _ P W hW n G ρ q hq hρ hρ₀ hG hsum F hF
  exact GaussProduct.lintegral_prod_le hW hq (fun h hh =>
    GaussProduct.norm_sum_sq_le hρ hρ₀ hsum h fun i j => hG i j _ (hh i) _ (hh j)) hF

end PlanarASD
