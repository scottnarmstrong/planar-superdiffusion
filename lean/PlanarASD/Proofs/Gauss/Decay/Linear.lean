module

public import PlanarASD.Defs.Noise
public import PlanarASD.Proofs.Gauss.Isonormal.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Linear facts on isonormal families and on the Hilbert–Schmidt bound

For `DecayOfCorrelations.Stmt` and `IndependentCoordinates.Stmt` (proof of Lemma 4.4,
Lemma 4.6 and its proof): an isonormal family is almost surely linear, and
a bound `HSLe` for two subspaces holds also for their closures (proof of Lemma 4.6, finite
combinations). -/

public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace PlanarASD.Decay

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H → Ω → ℝ} {P : Measure Ω}

/-- The second moment of `W h`. -/
theorem integral_sq_eq (hW : IsIsonormal W P) (h : H) : ∫ ω, W h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← hW.integral_mul h h]
  exact integral_congr_ae (Eventually.of_forall fun ω => pow_two _)

/-- An isonormal family is almost surely linear in finite sums. -/
theorem sum_ae [IsProbabilityMeasure P] (hW : IsIsonormal W P) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (g : ι → H) :
    W (∑ i ∈ s, c i • g i) =ᵐ[P] fun ω => ∑ i ∈ s, c i * W (g i) ω := by
  set h : H := ∑ i ∈ s, c i • g i with hh
  set Y : Ω → ℝ := fun ω => ∑ i ∈ s, c i * W (g i) ω with hY
  have hmem : ∀ f : H, MemLp (W f) 2 P := fun f => hW.memLp f
  have hYm : MemLp Y 2 P := by
    simpa only [hY] using memLp_finsetSum s fun i _ => (hmem (g i)).const_mul (c i)
  have hint : ∀ {U V : Ω → ℝ}, MemLp U 2 P → MemLp V 2 P → Integrable (fun ω => U ω * V ω) P :=
    fun hU hV => hU.integrable_mul hV
  have hWY : ∀ f : H, ∫ ω, W f ω * Y ω ∂P = ⟪f, h⟫ := by
    intro f
    have e : ∀ ω, W f ω * Y ω = ∑ i ∈ s, c i * (W f ω * W (g i) ω) := by
      intro ω
      rw [hY, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum s fun i _ => (hint (hmem f) (hmem (g i))).const_mul (c i)]
    simp_rw [integral_const_mul, hW.integral_mul]
    rw [hh, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_right _ _ _).symm
  have hYY : ∫ ω, Y ω * Y ω ∂P = ⟪h, h⟫ := by
    have e : ∀ ω, Y ω * Y ω = ∑ i ∈ s, c i * (W (g i) ω * Y ω) := by
      intro ω
      nth_rw 1 [hY]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum s fun i _ => (hint (hmem (g i)) hYm).const_mul (c i)]
    simp_rw [integral_const_mul, hWY]
    conv_rhs => arg 2; rw [hh]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
  have hzero : ∫ ω, (W h ω - Y ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (W h ω - Y ω) ^ 2 = W h ω * W h ω - 2 * (W h ω * Y ω) + Y ω * Y ω :=
      fun ω => by ring
    have i1 : Integrable (fun ω => W h ω * W h ω) P := hint (hmem h) (hmem h)
    have i2 : Integrable (fun ω => 2 * (W h ω * Y ω)) P := (hint (hmem h) hYm).const_mul 2
    have i3 : Integrable (fun ω => Y ω * Y ω) P := hint hYm hYm
    have i12 : Integrable (fun ω => W h ω * W h ω - 2 * (W h ω * Y ω)) P := i1.sub i2
    simp_rw [e]
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, hW.integral_mul,
      hWY, hYY]
    ring
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (W h ω - Y ω))
    ((hmem h).sub hYm).integrable_sq).mp hzero
  filter_upwards [h0] with ω hω
  have : W h ω - Y ω = 0 := pow_eq_zero_iff two_ne_zero |>.mp hω
  exact sub_eq_zero.mp this

/-- A family that is close to an orthonormal family satisfies Bessel's inequality with a constant
close to one. -/
private theorem sum_sq_inner_le_of_close {m : ℕ} {e f : Fin m → H} (he : Orthonormal ℝ e) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ i, ‖f i - e i‖ ≤ δ) (v : H) :
    ∑ i, ⟪f i, v⟫ ^ 2 ≤ (1 + Real.sqrt m * δ) ^ 2 * ‖v‖ ^ 2 := by
  have ha : ∑ i, ⟪e i, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (he.sum_inner_products_le v (s := Finset.univ))
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hd : ∑ i, ⟪f i - e i, v⟫ ^ 2 ≤ (Real.sqrt m * δ * ‖v‖) ^ 2 := by
    have h1 : ∀ i, ⟪f i - e i, v⟫ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
      intro i
      have := (abs_real_inner_le_norm (f i - e i) v).trans
        (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg v))
      exact sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this)
    calc ∑ i, ⟪f i - e i, v⟫ ^ 2 ≤ ∑ _i : Fin m, (δ * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (Real.sqrt m * δ * ‖v‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          conv_rhs => rw [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hcross : ∑ i, ⟪e i, v⟫ * ⟪f i - e i, v⟫ ≤ ‖v‖ * (Real.sqrt m * δ * ‖v‖) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have h1 := Real.sqrt_le_sqrt ha
    have h2 := Real.sqrt_le_sqrt hd
    rw [Real.sqrt_sq (norm_nonneg v)] at h1
    rw [Real.sqrt_sq (by positivity)] at h2
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg v)
  have e2 : ∑ i, ⟪f i, v⟫ ^ 2 = ∑ i, ⟪e i, v⟫ ^ 2 + 2 * ∑ i, ⟪e i, v⟫ * ⟪f i - e i, v⟫ +
      ∑ i, ⟪f i - e i, v⟫ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left]
    ring
  nlinarith [ha, hd, hcross]

/-- Passage from orthonormal families to families with a Bessel constant. -/
private theorem sum_sq_inner_le_of_hsle {V V' : Submodule ℝ H} {c : ℝ} (h : HSLe V V' c)
    {m n : ℕ} {f : Fin m → H} {f' : Fin n → H} (hf : ∀ i, f i ∈ V) (hf' : ∀ j, f' j ∈ V')
    {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hb : ∀ v, ∑ i, ⟪f i, v⟫ ^ 2 ≤ M * ‖v‖ ^ 2)
    (hb' : ∀ v, ∑ j, ⟪f' j, v⟫ ^ 2 ≤ M' * ‖v‖ ^ 2) :
    ∑ i, ∑ j, ⟪f i, f' j⟫ ^ 2 ≤ M * M' * c ^ 2 := by
  have key : ∀ {k : ℕ} (g : Fin k → H) (U : Submodule ℝ H), (∀ i, g i ∈ U) → ∀ (N : ℝ), 0 ≤ N →
      (∀ v, ∑ i, ⟪g i, v⟫ ^ 2 ≤ N * ‖v‖ ^ 2) →
      ∃ (d : ℕ) (b : Fin d → H), Orthonormal ℝ b ∧ (∀ l, b l ∈ U) ∧
        ∀ v, ∑ i, ⟪g i, v⟫ ^ 2 ≤ N * ∑ l, ⟪b l, v⟫ ^ 2 := by
    intro k g U hg N hN hgb
    let S : Submodule ℝ H := Submodule.span ℝ (Set.range g)
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
    let B := stdOrthonormalBasis ℝ S
    have hSU : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i)
    refine ⟨_, fun l => (B l : H), B.orthonormal.comp_linearIsometry S.subtypeₗᵢ,
      fun l => hSU (B l).2, fun v => ?_⟩
    set w : S := S.orthogonalProjectionOnto v with hw
    have hgw : ∀ i, ⟪g i, v⟫ = ⟪g i, (w : H)⟫ := by
      intro i
      have hmem : g i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      rw [hw]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨g i, hmem⟩ v).symm
    have hnw : ‖(w : H)‖ ^ 2 = ∑ l, ⟪(B l : H), v⟫ ^ 2 := by
      rw [Submodule.norm_coe, ← B.sum_sq_norm_inner_right w]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Real.norm_eq_abs, sq_abs]
    calc ∑ i, ⟪g i, v⟫ ^ 2 = ∑ i, ⟪g i, (w : H)⟫ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hgw i]
      _ ≤ N * ‖(w : H)‖ ^ 2 := hgb _
      _ = N * ∑ l, ⟪(B l : H), v⟫ ^ 2 := by rw [hnw]
  obtain ⟨d, b, hbo, hbV, hbb⟩ := key f V hf M hM hb
  obtain ⟨d', b', hbo', hbV', hbb'⟩ := key f' V' hf' M' hM' hb'
  calc ∑ i, ∑ j, ⟪f i, f' j⟫ ^ 2 = ∑ j, ∑ i, ⟪f i, f' j⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, M * ∑ l, ⟪b l, f' j⟫ ^ 2 := Finset.sum_le_sum fun j _ => hbb _
    _ = M * ∑ l, ∑ j, ⟪f' j, b l⟫ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [real_inner_comm (f' _)]
    _ ≤ M * ∑ l, M' * ∑ l', ⟪b' l', b l⟫ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hbb' _) hM
    _ = M * M' * ∑ l, ∑ l', ⟪b l, b' l'⟫ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
        simp_rw [real_inner_comm (b' _)]
    _ ≤ M * M' * c ^ 2 :=
        mul_le_mul_of_nonneg_left (h _ _ b b' hbo hbo' hbV hbV') (mul_nonneg hM hM')

/-- A bound `HSLe` for two subspaces holds for their closures. -/
theorem hsle_topologicalClosure {V V' : Submodule ℝ H} {c : ℝ} (h : HSLe V V' c) :
    HSLe V.topologicalClosure V'.topologicalClosure c := by
  intro m n e e' he he' hmem hmem'
  have approx : ∀ (x : H) (U : Submodule ℝ H), x ∈ U.topologicalClosure → ∀ t : ℕ,
      ∃ y ∈ U, ‖y - x‖ ≤ 1 / ((t : ℝ) + 1) := by
    intro x U hx t
    have hx' : x ∈ closure (U : Set H) := by
      rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx' (1 / ((t : ℝ) + 1))
      (by positivity)
    exact ⟨y, hy, by rw [← dist_eq_norm, dist_comm]; exact hd.le⟩
  choose f hfV hfd using fun (t : ℕ) (i : Fin m) => approx (e i) V (hmem i) t
  choose f' hfV' hfd' using fun (t : ℕ) (j : Fin n) => approx (e' j) V' (hmem' j) t
  have hδ : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htf : ∀ i, Tendsto (fun t => f t i) atTop (𝓝 (e i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun t => hfd t i) hδ)
  have htf' : ∀ j, Tendsto (fun t => f' t j) atTop (𝓝 (e' j)) := fun j =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun t => hfd' t j) hδ)
  have hlhs : Tendsto (fun t => ∑ i, ∑ j, ⟪f t i, f' t j⟫ ^ 2) atTop
      (𝓝 (∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((htf i).inner (htf' j)).pow 2
  have hrhs : Tendsto (fun t : ℕ => (1 + Real.sqrt m * (1 / ((t : ℝ) + 1))) ^ 2 *
      (1 + Real.sqrt n * (1 / ((t : ℝ) + 1))) ^ 2 * c ^ 2) atTop
      (𝓝 ((1 + Real.sqrt m * 0) ^ 2 * (1 + Real.sqrt n * 0) ^ 2 * c ^ 2)) :=
    ((((hδ.const_mul _).const_add 1).pow 2).mul (((hδ.const_mul _).const_add 1).pow 2)).mul_const _
  have hle := le_of_tendsto_of_tendsto' hlhs hrhs fun t =>
    sum_sq_inner_le_of_hsle h (hfV t) (hfV' t) (sq_nonneg _) (sq_nonneg _)
      (sum_sq_inner_le_of_close he (by positivity) (hfd t))
      (sum_sq_inner_le_of_close he' (by positivity) (hfd' t))
  simpa using hle

end PlanarASD.Decay
