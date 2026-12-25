module

public import PlanarASD.Proofs.PDE.Means.Columns

/-! The sum of the squared jumps between the means of neighbouring squares of generation `m` of the
unit square, from the oscillations in the squares of all generations. The oscillations are of size
`A ρ^j` with `√3 ρ ≠ 1`. If `√3 ρ > 1` the step function of generation `m` is decomposed into the
generations below `m`; no derivative is needed. If `√3 ρ < 1` the generations above `m` are used, on
columns, and the function must be absolutely continuous on lines. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

variable {α β : ℝ}

lemma l2_neg {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : l2 μ (-f) = l2 μ f := by
  simp [l2]

lemma l2_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : l2 μ (f - g) ≤ l2 μ f + l2 μ g := by
  rw [sub_eq_add_neg, ← l2_neg μ g]
  exact l2_add_le hf hg.neg

/-- The squared jumps between neighbouring squares of generation `m`, times the area. -/
@[expose] noncomputable def jumpSq (α β : ℝ) (m : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ K ∈ adj m, (((⨍ y in qcell α β 1 m (nxt K), f y) - ⨍ y in qcell α β 1 m K, f y) *
    (1 / 3 ^ m)) ^ 2

/-- The constant in the bound for the jumps. -/
noncomputable def jumpC (ρ : ℝ) : ℝ := 4 * √3 / |1 - √3 * ρ|

lemma abs_cm_le {l : ℝ} {m : ℕ} (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    |cm α β l m f q| ≤ ∑ k : Idx m, |⨍ y in qcell α β l m k, f y| := by
  rw [cm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact norm_indicator_le_norm_self _ _

/-- The means of generation `j` are constant on the squares of every later generation. -/
lemma cm_const_of_le {j n : ℕ} (hjn : j ≤ n) (f : ℝ × ℝ → ℝ) (K : Idx n) :
    ∃ c : ℝ, ∀ q ∈ qcell α β 1 n K, cm α β 1 j f q = c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjn
  obtain ⟨⟨k, r⟩, rfl⟩ := (comb j t).surjective K
  have hk : qcell α β 1 (j + t) (comb j t (k, r)) ⊆ qcell α β 1 j k := by
    rw [qcell_comb]
    exact qcell_subset (by positivity) r
  exact ⟨_, fun q hq => cm_of_mem zero_le_one f (hk hq)⟩

lemma l2_cm_succ_sub_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤ A * ρ ^ j) (i : ℕ) :
    l2 (volume.restrict (box α β 1)) (cm α β 1 (i + 1) f - cm α β 1 i f) ≤ 2 * A * ρ ^ i := by
  have hm : ∀ j, MemLp (f - cm α β 1 j f) 2 (volume.restrict (box α β 1)) :=
    fun j => hf.sub (memLp_cm α β 1 j f _ 2)
  have e : cm α β 1 (i + 1) f - cm α β 1 i f =
      (f - cm α β 1 i f) - (f - cm α β 1 (i + 1) f) := by ring
  rw [e]
  refine (l2_sub_le (hm i) (hm (i + 1))).trans ((add_le_add (hosc i) (hosc (i + 1))).trans ?_)
  have : A * ρ ^ (i + 1) ≤ A * ρ ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ1 (Nat.le_succ i)) hA
  linarith

/-- The case `√3 ρ > 1`. -/
theorem jumpSq_le_of_one_lt {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hr : 1 < √3 * ρ) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤ A * ρ ^ j) (m : ℕ) :
    jumpSq α β m f ≤ (jumpC ρ * A * ρ ^ m) ^ 2 := by
  set r := √3 * ρ with hr'
  set h : ℝ := 1 / 3 ^ m with hh
  have h0 : 0 < h := by positivity
  set D := dom α β h with hD
  set T : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun g q => g (q.1 + h, q.2) - g q with hT
  set Δ : ℕ → ℝ × ℝ → ℝ := fun i => cm α β 1 (i + 1) f - cm α β 1 i f with hΔ
  have hcmm : ∀ j, Measurable (cm α β 1 j f) := fun j => measurable_cm f
  have hTm : ∀ g : ℝ × ℝ → ℝ, Measurable g → Measurable (T g) := fun g hg =>
    (hg.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hg
  have hcmb : ∀ (j : ℕ) q, |cm α β 1 j f q| ≤ ∑ k : Idx j, |⨍ y in qcell α β 1 j k, f y| :=
    fun j q => abs_cm_le f q
  have hΔb : ∀ i q, |Δ i q| ≤ (∑ k : Idx (i + 1), |⨍ y in qcell α β 1 (i + 1) k, f y|) +
      ∑ k : Idx i, |⨍ y in qcell α β 1 i k, f y| :=
    fun i q => (abs_sub _ _).trans (add_le_add (hcmb _ _) (hcmb _ _))
  have hΔm : ∀ i, Measurable (Δ i) := fun i => (hcmm _).sub (hcmm _)
  have hTL : ∀ i, MemLp (T (Δ i)) 2 (volume.restrict D) := fun i =>
    memLp_of_bdd (hTm _ (hΔm i)) fun q => (abs_sub _ _).trans (add_le_add (hΔb i _) (hΔb i _))
  -- the sum of the jumps is the increment of the step function
  have hstep : ∫ q in D, T (cm α β 1 m f) q ^ 2 = jumpSq α β m f := by
    rw [hD, hT]
    dsimp only
    rw [setIntegral_dom_step (hcmm m) (hcmb m)
      (c := fun K => ⨍ y in qcell α β 1 m K, f y) (fun K q hq => cm_of_mem zero_le_one f hq)
      h0.le le_rfl, jumpSq]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← hh]
    ring
  -- decomposition into the generations
  have hdec : ∀ᵐ q ∂volume.restrict D, T (cm α β 1 m f) q = (∑ i ∈ Finset.range m, T (Δ i)) q := by
    filter_upwards [ae_restrict_mem (measurableSet_dom α β h)] with q hq
    have htel : ∀ p, cm α β 1 m f p = cm α β 1 0 f p + ∑ i ∈ Finset.range m, Δ i p := by
      intro p
      have := Finset.sum_range_sub (fun i => cm α β 1 i f p) m
      simp only [hΔ, Pi.sub_apply]
      rw [this]
      ring
    have h00 : cm α β 1 0 f (q.1 + h, q.2) = cm α β 1 0 f q := by
      rw [cm_zero one_pos (add_mem_box h0.le hq), cm_zero one_pos (dom_subset h0.le hq)]
    simp only [hT, Finset.sum_apply]
    rw [htel (q.1 + h, q.2), htel q, h00, Finset.sum_sub_distrib]
    ring
  have hsum : l2 (volume.restrict D) (∑ i ∈ Finset.range m, T (Δ i)) ≤
      ∑ i ∈ Finset.range m, l2 (volume.restrict D) (T (Δ i)) := by
    have : ∀ n, MemLp (∑ i ∈ Finset.range n, T (Δ i)) 2 (volume.restrict D) ∧
        l2 (volume.restrict D) (∑ i ∈ Finset.range n, T (Δ i)) ≤
          ∑ i ∈ Finset.range n, l2 (volume.restrict D) (T (Δ i)) := by
      intro n
      induction n with
      | zero => simp [l2]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact ⟨ih.1.add (hTL n), (l2_add_le ih.1 (hTL n)).trans (add_le_add ih.2 le_rfl)⟩
    exact (this m).2
  have h3m : (0 : ℝ) < √(3 ^ m) := by positivity
  have hterm : ∀ i ∈ Finset.range m,
      l2 (volume.restrict D) (T (Δ i)) ≤ 4 * √3 * A / √(3 ^ m) * r ^ i := by
    intro i hi
    have him : i + 1 ≤ m := Finset.mem_range.1 hi
    have hc : ∀ K : Idx (i + 1), ∀ q ∈ qcell α β 1 (i + 1) K, Δ i q =
        (cm_const_of_le (α := α) (β := β) le_rfl f K).choose -
          (cm_const_of_le (α := α) (β := β) (Nat.le_succ i) f K).choose := by
      intro K q hq
      simp only [hΔ, Pi.sub_apply]
      rw [(cm_const_of_le (α := α) (β := β) le_rfl f K).choose_spec q hq,
        (cm_const_of_le (α := α) (β := β) (Nat.le_succ i) f K).choose_spec q hq]
    have hhi : h ≤ 1 / 3 ^ (i + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) him)
    have hstepi := setIntegral_dom_step_le (hΔm i) (hΔb i) hc h0.le hhi
    have hn := l2_cm_succ_sub_le hA hρ hρ1 hf hosc i
    have hX : ∫ q in box α β 1, Δ i q ^ 2 ≤ (2 * A * ρ ^ i) ^ 2 := by
      rw [← sq_l2]
      exact pow_le_pow_left₀ (l2_nonneg _ _) hn 2
    have h1 : ∫ q in D, T (Δ i) q ^ 2 ≤ (4 * √3 * A / √(3 ^ m) * r ^ i) ^ 2 := by
      refine hstepi.trans ((mul_le_mul_of_nonneg_left hX
        (mul_nonneg (mul_nonneg (by norm_num) h0.le) (by positivity))).trans (le_of_eq ?_))
      have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      have s3m : √(3 ^ m) ^ 2 = (3 : ℝ) ^ m := Real.sq_sqrt (by positivity)
      have e : (r ^ i) ^ 2 = 3 ^ i * (ρ ^ i) ^ 2 := by
        rw [← pow_mul, mul_comm i 2, pow_mul, hr', mul_pow, s3, mul_pow, ← pow_mul ρ,
          mul_comm 2 i, pow_mul]
      have lhs : 4 * h * 3 ^ (i + 1) * (2 * A * ρ ^ i) ^ 2 =
          48 * A ^ 2 * (3 ^ i * (ρ ^ i) ^ 2) / 3 ^ m := by
        rw [hh, pow_succ]
        ring
      have rhs : (4 * √3 * A / √(3 ^ m) * r ^ i) ^ 2 =
          48 * A ^ 2 * (3 ^ i * (ρ ^ i) ^ 2) / 3 ^ m := by
        have : (4 * √3 * A / √(3 ^ m) * r ^ i) ^ 2 =
            16 * √3 ^ 2 * A ^ 2 * (r ^ i) ^ 2 / √(3 ^ m) ^ 2 := by ring
        rw [this, s3, s3m, e]
        ring
      rw [lhs, rhs]
    rw [l2]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_sq ?_))
    have : 0 ≤ r := (zero_lt_one.trans hr).le
    positivity
  have hgeo : ∑ i ∈ Finset.range m, r ^ i ≤ r ^ m / (r - 1) := by
    rw [geom_sum_eq hr.ne']
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hfin : l2 (volume.restrict D) (∑ i ∈ Finset.range m, T (Δ i)) ≤ jumpC ρ * A * ρ ^ m := by
    refine hsum.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans (le_of_eq ?_)
    have e1 : r ^ m = √(3 ^ m) * ρ ^ m := by
      rw [hr', mul_pow]
      congr 1
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (by norm_num)]
    have e2 : |1 - r| = r - 1 := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
    rw [jumpC, ← hr', e2, e1]
    have : r - 1 ≠ 0 := by linarith
    have := h3m.ne'
    field_simp
  rw [← hstep, integral_congr_ae (g := fun q => (∑ i ∈ Finset.range m, T (Δ i)) q ^ 2)
    (hdec.mono fun q hq => by dsimp only; rw [hq]), ← sq_l2]
  exact pow_le_pow_left₀ (l2_nonneg _ _) hfin 2

/-- Two sequences with the same limit and summable steps. -/
lemma abs_sub_le_tsum_of_tendsto {a b d e : ℕ → ℝ} (ha : ∀ n, |a (n + 1) - a n| ≤ d n)
    (hb : ∀ n, |b (n + 1) - b n| ≤ e n) (hab : Tendsto (fun n => b n - a n) atTop (nhds 0))
    (hs : Summable fun n => d n + e n) : |b 0 - a 0| ≤ ∑' n, (d n + e n) := by
  have h0 : ∀ n, 0 ≤ d n + e n := fun n =>
    add_nonneg ((abs_nonneg _).trans (ha n)) ((abs_nonneg _).trans (hb n))
  have h : ∀ N, |b 0 - a 0| ≤ |b N - a N| + ∑' n, (d n + e n) := by
    intro N
    have e1 : b 0 - a 0 = (b N - a N) - ∑ n ∈ Finset.range N,
        ((b (n + 1) - b n) - (a (n + 1) - a n)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
      ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => ?_).trans (hs.sum_le_tsum _ fun n _ => h0 n)
    exact (abs_sub _ _).trans (by
      rw [add_comm (d n)]
      exact add_le_add (hb n) (ha n))
  have hl := (hab.abs).add_const (∑' n, (d n + e n))
  rw [abs_zero, zero_add] at hl
  exact ge_of_tendsto' hl h

/-- The case `√3 ρ < 1`. -/
theorem jumpSq_le_of_lt_one {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hr : √3 * ρ < 1) {f g : ℝ × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hg : MemLp g 2 (volume.restrict (box α β 1)))
    (hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + 1)),
      LineAC α (α + 1) (fun x => f (x, y)) (fun x => g (x, y)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤ A * ρ ^ j) (m : ℕ) :
    jumpSq α β m f ≤ (jumpC ρ * A * ρ ^ m) ^ 2 := by
  set r := √3 * ρ with hr'
  have r0 : 0 ≤ r := by positivity
  set h : ℝ := 1 / 3 ^ m with hh
  have h0 : 0 < h := by positivity
  set hs : ℕ → ℝ := fun n => 1 / 3 ^ (m + n) with hhs
  have hs0 : ∀ n, 0 < hs n := fun n => by positivity
  set Δ : ℕ → ℝ × ℝ → ℝ := fun i => cm α β 1 (i + 1) f - cm α β 1 i f with hΔ
  set e : Idx m → ℝ := fun K => α + h * (((K 0 : ℕ) : ℝ) + 1) with he
  set J : Idx m → Set ℝ := fun K => Ioo (β + h * (K 1 : ℕ)) (β + h * (K 1 : ℕ) + h) with hJ
  set R : ℕ → Idx m → Set (ℝ × ℝ) := fun n K => Ioo (e K - hs n) (e K) ×ˢ J K with hR
  set L : ℕ → Idx m → Set (ℝ × ℝ) := fun n K => Ioo (e K) (e K + hs n) ×ˢ J K with hL
  set a : ℕ → Idx m → ℝ := fun n K => (∫ q in R n K, f q) / (hs n * h) with ha
  set b : ℕ → Idx m → ℝ := fun n K => (∫ q in L n K, f q) / (hs n * h) with hb
  set XR : ℕ → Idx m → ℝ := fun n K => ∫ q in R (n + 1) K, Δ (m + n) q ^ 2 with hXR
  set XL : ℕ → Idx m → ℝ := fun n K => ∫ q in L (n + 1) K, Δ (m + n) q ^ 2 with hXL
  set dR : ℕ → Idx m → ℝ := fun n K => √(XR n K) / √(hs (n + 1) * h) with hdR
  set dL : ℕ → Idx m → ℝ := fun n K => √(XL n K) / √(hs (n + 1) * h) with hdL
  set c : ℕ → adj m → ℝ := fun n K => h * (dR n K + dL n K) with hc
  set B : ℕ → ℝ := fun n => 4 * √3 * A * ρ ^ m * r ^ n with hB
  have hΔm : ∀ i, MemLp (Δ i) 2 (volume.restrict (box α β 1)) := fun i =>
    (memLp_cm α β 1 (i + 1) f _ 2).sub (memLp_cm α β 1 i f _ 2)
  have hle : ∀ n, hs n ≤ h := fun n =>
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m n))
  have eK : ∀ K : Idx m, e K - h = α + h * ((K 0 : ℕ) : ℝ) := by
    intro K
    simp only [he]
    ring
  have hRsub : ∀ n K, R n K ⊆ qcell α β 1 m K := by
    intro n K
    refine Set.prod_mono (Ioo_subset_Ioo ?_ ?_) Subset.rfl
    · rw [← hh, ← eK K]
      linarith [hle n]
    · rw [← hh, ← eK K, sub_add_cancel]
  have hLsub : ∀ n, ∀ K ∈ adj m, L n K ⊆ qcell α β 1 m (nxt K) := by
    intro n K hK
    have e0 : α + h * ((nxt K 0 : ℕ) : ℝ) = e K := by
      rw [nxt_zero hK]
      simp only [he]
      push_cast
      ring
    refine Set.prod_mono (Ioo_subset_Ioo ?_ ?_) ?_
    · rw [← hh, e0]
    · rw [← hh, e0]
      linarith [hle n]
    · rw [← hh, nxt_one]
  -- the sums of the squares of the differences of the generations
  have hbox : ∀ i, ∑ K : Idx m, ∫ q in qcell α β 1 m K, Δ i q ^ 2 = ∫ q in box α β 1, Δ i q ^ 2 :=
    fun i => (setIntegral_box_eq_sum zero_le_one m (hΔm i).integrable_sq).symm
  have hmono : ∀ (i : ℕ) (K : Idx m) (S : Set (ℝ × ℝ)), S ⊆ qcell α β 1 m K →
      ∫ q in S, Δ i q ^ 2 ≤ ∫ q in qcell α β 1 m K, Δ i q ^ 2 := by
    intro i K S hS
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun q => sq_nonneg _)
      (LE.le.eventuallySubset hS)
    exact IntegrableOn.mono_set (hΔm i).integrable_sq (qcell_subset zero_le_one K)
  have hsumR : ∀ n, ∑ K ∈ adj m, XR n K ≤ ∫ q in box α β 1, Δ (m + n) q ^ 2 := by
    intro n
    rw [← hbox]
    refine (Finset.sum_le_sum fun K _ => hmono _ K _ (hRsub _ K)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun K _ _ => integral_nonneg fun q => sq_nonneg _
  have hsumL : ∀ n, ∑ K ∈ adj m, XL n K ≤ ∫ q in box α β 1, Δ (m + n) q ^ 2 := by
    intro n
    rw [← hbox]
    refine (Finset.sum_le_sum fun K hK => hmono _ (nxt K) _ (hLsub _ K hK)).trans ?_
    exact sum_adj_nxt_le (F := fun K => ∫ q in qcell α β 1 m K, Δ (m + n) q ^ 2)
      fun K => integral_nonneg fun q => sq_nonneg _
  have hc0 : ∀ n K, 0 ≤ c n K := fun n K =>
    mul_nonneg h0.le (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hBn : ∀ n, 0 ≤ B n := fun n => by positivity
  have hcB : ∀ n, √(∑ K, c n K ^ 2) ≤ B n := by
    intro n
    have hY : ∫ q in box α β 1, Δ (m + n) q ^ 2 ≤ (2 * A * ρ ^ (m + n)) ^ 2 := by
      rw [← sq_l2]
      exact pow_le_pow_left₀ (l2_nonneg _ _) (l2_cm_succ_sub_le hA hρ hρ1 hf hosc (m + n)) 2
    have hq : 0 < hs (n + 1) * h := mul_pos (hs0 _) h0
    have hcK : ∀ K : adj m, c n K ^ 2 ≤ (2 * h ^ 2 / (hs (n + 1) * h)) * (XR n K + XL n K) := by
      intro K
      have x0 : 0 ≤ XR n K := integral_nonneg fun q => sq_nonneg _
      have y0 : 0 ≤ XL n K := integral_nonneg fun q => sq_nonneg _
      have s1 : dR n K ^ 2 = XR n K / (hs (n + 1) * h) := by
        simp only [hdR]
        rw [div_pow, Real.sq_sqrt x0, Real.sq_sqrt hq.le]
      have s2 : dL n K ^ 2 = XL n K / (hs (n + 1) * h) := by
        simp only [hdL]
        rw [div_pow, Real.sq_sqrt y0, Real.sq_sqrt hq.le]
      have s3 : (dR n K + dL n K) ^ 2 ≤ 2 * (dR n K ^ 2 + dL n K ^ 2) := by
        nlinarith [sq_nonneg (dR n K - dL n K)]
      simp only [hc]
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left s3 (sq_nonneg h)).trans (le_of_eq ?_)
      rw [s1, s2]
      ring
    have hsum : ∑ K : adj m, c n K ^ 2 ≤
        (2 * h ^ 2 / (hs (n + 1) * h)) * (2 * (2 * A * ρ ^ (m + n)) ^ 2) := by
      refine (Finset.sum_le_sum fun K _ => hcK K).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hq.le)
      rw [Finset.sum_coe_sort (adj m) (fun K => XR n K + XL n K), Finset.sum_add_distrib]
      linarith [hsumR n, hsumL n]
    have hBsq : (2 * h ^ 2 / (hs (n + 1) * h)) * (2 * (2 * A * ρ ^ (m + n)) ^ 2) = B n ^ 2 := by
      have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      have e1 : (r ^ n) ^ 2 = 3 ^ n * (ρ ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, hr', mul_pow, s3, mul_pow, ← pow_mul ρ,
          mul_comm 2 n, pow_mul]
      have e2 : 2 * h ^ 2 / (hs (n + 1) * h) = 2 * 3 ^ (n + 1) := by
        simp only [hhs, hh]
        rw [show m + (n + 1) = m + (n + 1) from rfl, pow_add 3 m]
        field_simp
      simp only [hB]
      rw [e2, mul_pow (4 * √3 * A * ρ ^ m), e1, pow_add ρ, pow_succ]
      simp only [mul_pow, s3]
      ring
    exact (Real.sqrt_le_sqrt (hsum.trans_eq hBsq)).trans_eq (Real.sqrt_sq (hBn n))
  have hBs : Summable B :=
    (summable_geometric_of_lt_one r0 hr).mul_left (4 * √3 * A * ρ ^ m)
  have hcsum : ∀ K, Summable fun n => c n K := by
    intro K
    refine Summable.of_nonneg_of_le (fun n => hc0 n K) (fun n => ?_) hBs
    refine le_trans ?_ (hcB n)
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun K => c n K ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ K)
  -- the jump across one edge
  have hjump : ∀ K : adj m, |(⨍ y in qcell α β 1 m (nxt K), f y) -
      ⨍ y in qcell α β 1 m K, f y| * h ≤ ∑' n, c n K := by
    intro ⟨K, hK⟩
    have hK0 : (K 0 : ℕ) + 1 < 3 ^ m := mem_adj.1 hK
    set k0 : ℕ := (K 0 : ℕ) with hk0
    have eK' : e K = α + h * ((k0 : ℝ) + 1) := rfl
    have hpow : ∀ n, hs n * (3 : ℝ) ^ n = h := by
      intro n
      simp only [hhs, hh]
      rw [pow_add]
      field_simp
    have hnat : ∀ n, 3 ^ n * (k0 + 1) < 3 ^ (m + n) := by
      intro n
      rw [pow_add, mul_comm (3 ^ m)]
      exact Nat.mul_lt_mul_of_pos_left hK0 (by positivity)
    have hinv : ∀ n, (1 : ℝ) / 3 ^ (m + n) = hs n := fun n => rfl
    have hstepR : ∀ n, |a (n + 1) K - a n K| ≤ dR n K := by
      intro n
      have h1 : 1 ≤ 3 ^ n * (k0 + 1) := Nat.mul_pos (by positivity) (Nat.succ_pos _)
      have h2 : 1 ≤ 3 ^ (n + 1) * (k0 + 1) := Nat.mul_pos (by positivity) (Nat.succ_pos _)
      have hx₀ : e K - hs n = α + 1 / 3 ^ (m + n) * ((3 ^ n * (k0 + 1) - 1 : ℕ) : ℝ) := by
        rw [hinv, eK', Nat.cast_sub h1, ← hpow n]
        push_cast
        ring
      have hx₁ : e K - hs (n + 1) =
          α + 1 / 3 ^ (m + n + 1) * ((3 ^ (n + 1) * (k0 + 1) - 1 : ℕ) : ℝ) := by
        rw [show m + n + 1 = m + (n + 1) from rfl, hinv, eK', Nat.cast_sub h2,
          ← hpow (n + 1)]
        push_cast
        ring
      have h31 : hs (n + 1) ≤ hs n :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have := abs_column_succ_le (α := α) (β := β) (i := m + n)
        (n := 3 ^ n * (k0 + 1) - 1) (n' := 3 ^ (n + 1) * (k0 + 1) - 1) (m := m)
        ((Nat.sub_le _ _).trans_lt (hnat n)) hf hx₀ hx₁ (k := (K 1 : ℕ))
        (by
          rw [show (1 : ℝ) / 3 ^ (m + n + 1) = hs (n + 1) from rfl, hinv, sub_add_cancel,
            sub_add_cancel]
          exact Ioo_subset_Ioo (by linarith) le_rfl)
        (K 1).isLt (Nat.le_add_right m n) (J := J K) rfl
      rw [show (1 : ℝ) / 3 ^ (m + n + 1) = hs (n + 1) from rfl, hinv, ← hh, sub_add_cancel,
        sub_add_cancel] at this
      exact this
    have hstepL : ∀ n, |b (n + 1) K - b n K| ≤ dL n K := by
      intro n
      have hx₀ : e K = α + 1 / 3 ^ (m + n) * ((3 ^ n * (k0 + 1) : ℕ) : ℝ) := by
        rw [hinv, eK', ← hpow n]
        push_cast
        ring
      have hx₁ : e K = α + 1 / 3 ^ (m + n + 1) * ((3 ^ (n + 1) * (k0 + 1) : ℕ) : ℝ) := by
        rw [show m + n + 1 = m + (n + 1) from rfl, hinv, eK', ← hpow (n + 1)]
        push_cast
        ring
      have h31 : hs (n + 1) ≤ hs n :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have := abs_column_succ_le (α := α) (β := β) (i := m + n)
        (n := 3 ^ n * (k0 + 1)) (n' := 3 ^ (n + 1) * (k0 + 1)) (m := m)
        (hnat n) hf hx₀ hx₁ (k := (K 1 : ℕ))
        (by
          rw [show (1 : ℝ) / 3 ^ (m + n + 1) = hs (n + 1) from rfl, hinv]
          exact Ioo_subset_Ioo le_rfl (by linarith))
        (K 1).isLt (Nat.le_add_right m n) (J := J K) rfl
      rw [show (1 : ℝ) / 3 ^ (m + n + 1) = hs (n + 1) from rfl, hinv, ← hh] at this
      exact this
    have hlim : Tendsto (fun n => b n K - a n K) atTop (nhds 0) := by
      have c1 : (1 : ℝ) ≤ (k0 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have c2 : (k0 : ℝ) + 2 ≤ 3 ^ m := by
        have : k0 + 2 ≤ 3 ^ m := hK0
        exact_mod_cast this
      have h3 : h * 3 ^ m = 1 := by
        rw [hh, div_mul_cancel₀ _ (by positivity)]
      refine tendsto_column_diff (α := α) (β := β) (m := m) (e := e K) (J := J K) (H := h)
        hfm hgm hf hg hor ?_ ?_ (Ioo_mul_subset (by norm_num) (K 1)) h0
      · rw [← hh, eK']
        have := mul_le_mul_of_nonneg_left c1 h0.le
        linarith
      · rw [← hh, eK']
        have := mul_le_mul_of_nonneg_left c2 h0.le
        rw [h3] at this
        linarith
    have hds : Summable fun n => dR n K + dL n K := by
      have := (hcsum ⟨K, hK⟩).mul_left h⁻¹
      refine this.congr fun n => ?_
      simp only [hc]
      rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
    have hmain := abs_sub_le_tsum_of_tendsto (a := fun n => a n K) (b := fun n => b n K)
      hstepR hstepL hlim hds
    have hav : ∀ k : Idx m, ⨍ y in qcell α β 1 m k, f y =
        (∫ q in qcell α β 1 m k, f q) / (h * h) := by
      intro k
      rw [setAverage_eq, measureReal_qcell zero_le_one, smul_eq_mul, ← hh, sq, inv_mul_eq_div]
    have hs00 : hs 0 = h := rfl
    have a0 : a 0 K = ⨍ y in qcell α β 1 m K, f y := by
      have : R 0 K = qcell α β 1 m K := by
        simp only [hR, hs00, qcell, box, ← hh]
        rw [eK K, show e K = α + h * (k0 : ℝ) + h by rw [eK']; ring]
      simp only [ha, this, hs00, hav]
    have b0 : b 0 K = ⨍ y in qcell α β 1 m (nxt K), f y := by
      have : L 0 K = qcell α β 1 m (nxt K) := by
        have e0 : α + h * ((nxt K 0 : ℕ) : ℝ) = e K := by
          rw [nxt_zero hK, eK']
          push_cast
          ring
        simp only [hL, hs00, qcell, box, ← hh, e0, nxt_one]
        rfl
      simp only [hb, this, hs00, hav]
    rw [a0, b0] at hmain
    refine (mul_le_mul_of_nonneg_right hmain h0.le).trans (le_of_eq ?_)
    rw [← tsum_mul_right]
    exact tsum_congr fun n => by simp only [hc]; ring
  have hfin := sqrt_sum_sq_le_tsum (ι := adj m) (b := c)
    (J := fun K : adj m => |(⨍ y in qcell α β 1 m (nxt K), f y) -
      ⨍ y in qcell α β 1 m K, f y| * h) (B := B)
    (fun K => mul_nonneg (abs_nonneg _) h0.le) hjump hcB hBs
  have htsum : ∑' n, B n = jumpC ρ * A * ρ ^ m := by
    simp only [hB]
    rw [tsum_mul_left, tsum_geometric_of_lt_one r0 hr, jumpC, ← hr',
      abs_of_pos (by linarith : 0 < 1 - r)]
    ring
  have heq : jumpSq α β m f = ∑ K : adj m, (|(⨍ y in qcell α β 1 m (nxt K), f y) -
      ⨍ y in qcell α β 1 m K, f y| * h) ^ 2 := by
    rw [jumpSq, ← Finset.sum_coe_sort (adj m)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [mul_pow, mul_pow, sq_abs, ← hh]
  rw [← heq, htsum] at hfin
  have hJ0 : 0 ≤ jumpSq α β m f := Finset.sum_nonneg fun K _ => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
  rwa [Real.sq_sqrt hJ0] at this

/-- The sum of the squared jumps, in both cases. -/
theorem jumpSq_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : √3 * ρ ≠ 1)
    {f g : ℝ × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hg : MemLp g 2 (volume.restrict (box α β 1)))
    (hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + 1)),
      LineAC α (α + 1) (fun x => f (x, y)) (fun x => g (x, y)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤ A * ρ ^ j) (m : ℕ) :
    jumpSq α β m f ≤ (jumpC ρ * A * ρ ^ m) ^ 2 := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact jumpSq_le_of_lt_one hA hρ hρ1 h hfm hgm hf hg hor hosc m
  · exact jumpSq_le_of_one_lt hA hρ hρ1 h hf hosc m

end PlanarASD.Means

end
