module

public import PlanarASD.Proofs.PDE.Means.Steps
public import PlanarASD.Proofs.PDE.Means.Translation

/-! The jumps of the means of a function of `H¹` of the unit square across the edges between
neighbouring squares of generation `m`, when `3^{-θ} < 3^{-1/2}`: compare the means on thinner and
thinner columns on the two sides of the edge; they converge to each other because the function is
absolutely continuous on the horizontal lines. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

variable {α β : ℝ}

/-- The indicator of a rectangle of the grid of generation `i` is constant on its squares. -/
lemma indicator_grid_const {i : ℕ} (n₁ n₂ n₃ n₄ : ℕ) (k : Idx i) :
    ∃ c : ℝ, ∀ q ∈ qcell α β 1 i k,
      (Ioo (α + 1 / 3 ^ i * n₁) (α + 1 / 3 ^ i * n₂) ×ˢ
        Ioo (β + 1 / 3 ^ i * n₃) (β + 1 / 3 ^ i * n₄)).indicator (fun _ => (1 : ℝ)) q = c := by
  have hh : (0 : ℝ) < 1 / 3 ^ i := by positivity
  have key : ∀ (a : ℝ) (j m₁ m₂ : ℕ),
      (∀ x ∈ Ioo (a + 1 / 3 ^ i * j) (a + 1 / 3 ^ i * j + 1 / 3 ^ i),
        x ∈ Ioo (a + 1 / 3 ^ i * m₁) (a + 1 / 3 ^ i * m₂)) ∨
      ∀ x ∈ Ioo (a + 1 / 3 ^ i * j) (a + 1 / 3 ^ i * j + 1 / 3 ^ i),
        x ∉ Ioo (a + 1 / 3 ^ i * m₁) (a + 1 / 3 ^ i * m₂) := by
    intro a j m₁ m₂
    by_cases h : m₁ ≤ j ∧ j + 1 ≤ m₂
    · left
      intro x hx
      have c1 : (m₁ : ℝ) ≤ j := by exact_mod_cast h.1
      have c2 : (j : ℝ) + 1 ≤ m₂ := by exact_mod_cast h.2
      have d1 := mul_le_mul_of_nonneg_left c1 hh.le
      have d2 := mul_le_mul_of_nonneg_left c2 hh.le
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · right
      intro x hx hm
      rcases not_and_or.1 h with h | h
      · have c1 : (j : ℝ) + 1 ≤ m₁ := by exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.1 h)
        have d1 := mul_le_mul_of_nonneg_left c1 hh.le
        linarith [hx.2, hm.1]
      · have c2 : (m₂ : ℝ) ≤ j := by
          exact_mod_cast Nat.le_of_lt_succ (Nat.not_le.1 h)
        have d2 := mul_le_mul_of_nonneg_left c2 hh.le
        linarith [hx.1, hm.2]
  rcases key α (k 0 : ℕ) n₁ n₂ with h1 | h1
  · rcases key β (k 1 : ℕ) n₃ n₄ with h2 | h2
    · exact ⟨1, fun q hq => indicator_of_mem (Set.mk_mem_prod (h1 _ hq.1) (h2 _ hq.2)) _⟩
    · exact ⟨0, fun q hq => indicator_of_notMem (fun hm => h2 _ hq.2 hm.2) _⟩
  · exact ⟨0, fun q hq => indicator_of_notMem (fun hm => h1 _ hq.1 hm.1) _⟩

/-- A rectangle of the grid is seen by the means. -/
lemma setIntegral_grid {i : ℕ} {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (box α β 1)))
    {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) (hsub : R ⊆ box α β 1)
    (hc : ∀ k : Idx i, ∃ c : ℝ, ∀ q ∈ qcell α β 1 i k, R.indicator (fun _ => (1 : ℝ)) q = c) :
    ∫ q in R, f q = ∫ q in R, cm α β 1 i f q := by
  have hcm : MemLp (cm α β 1 i f) 2 (volume.restrict (box α β 1)) := memLp_cm _ _ _ _ _ _ _
  have e : ∀ g : ℝ × ℝ → ℝ,
      (fun q => R.indicator (fun _ => (1 : ℝ)) q * g q) = R.indicator g := by
    intro g
    funext q
    by_cases hq : q ∈ R <;> simp [hq]
  have h1 : ∀ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict (box α β 1)) →
      IntegrableOn (fun q => R.indicator (fun _ => (1 : ℝ)) q * g q) (box α β 1) := by
    intro g hg
    rw [e]
    exact (hg.integrable (by norm_num)).indicator hR
  have := setIntegral_mul_cm one_pos hc (h1 f hf) (h1 _ hcm)
  rw [e, e, setIntegral_indicator hR, setIntegral_indicator hR,
    inter_eq_self_of_subset_right hsub] at this
  exact this

/-- On a column of width `3^{-i}` the means of generation `i` depend on the height only. -/
lemma setIntegral_third_column {i n : ℕ} (hn : n < 3 ^ i) (f : ℝ × ℝ → ℝ) {x₁ : ℝ}
    (hx : Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) ⊆ Ioo (α + 1 / 3 ^ i * n) (α + 1 / 3 ^ i * n + 1 / 3 ^ i))
    {J : Set ℝ} (hJ : J ⊆ Ioo β (β + 1)) :
    ∫ q in Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) ×ˢ J, cm α β 1 i f q =
      (1 / 3) * ∫ q in Ioo (α + 1 / 3 ^ i * n) (α + 1 / 3 ^ i * n + 1 / 3 ^ i) ×ˢ J,
        cm α β 1 i f q := by
  set x₀ := α + 1 / 3 ^ i * n with hx₀
  have hint : ∀ a b : ℝ, Integrable (cm α β 1 i f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict J)) := by
    intro a b
    have hfin : IsFiniteMeasure (volume.restrict J) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono hJ).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)⟩
    exact (memLp_cm α β 1 i f _ 2).integrable (by norm_num)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    integral_prod_symm _ (hint _ _), integral_prod_symm _ (hint _ _), ← integral_const_mul]
  refine integral_congr_ae ?_
  have hgrid : ∀ᵐ y ∂volume.restrict J,
      y ∈ ⋃ k : Fin (3 ^ i),
        Ioo (β + 1 / 3 ^ i * (k : ℕ)) (β + 1 / 3 ^ i * (k : ℕ) + 1 / 3 ^ i) := by
    have hcover : ∀ᵐ y : ℝ, y ∈ Ioo β (β + 1) →
        y ∈ ⋃ k : Fin (3 ^ i),
          Ioo (β + 1 / 3 ^ i * (k : ℕ)) (β + 1 / 3 ^ i * (k : ℕ) + 1 / 3 ^ i) := by
      have hne : ∀ᵐ y : ℝ, ∀ m : ℕ, y ≠ β + 1 / 3 ^ i * m := by
        rw [ae_all_iff]
        intro m
        exact Measure.ae_ne _ _
      filter_upwards [hne] with y hy hym
      have h3 : (0 : ℝ) < 3 ^ i := by positivity
      set t := (y - β) * 3 ^ i with ht
      have ht0 : 0 ≤ t := mul_nonneg (by linarith [hym.1]) h3.le
      have ht1 : t < 3 ^ i := by
        have : y - β < 1 := by linarith [hym.2]
        have h5 := mul_lt_mul_of_pos_right this h3
        rwa [one_mul] at h5
      set k := ⌊t⌋₊ with hk
      have hk1 : (k : ℝ) ≤ t := Nat.floor_le ht0
      have hk2 : t < k + 1 := Nat.lt_floor_add_one t
      have hk3 : k < 3 ^ i := by
        rw [hk, Nat.floor_lt ht0]
        exact_mod_cast ht1
      have ey : y = β + 1 / 3 ^ i * t := by
        rw [ht]
        field_simp
        ring
      refine mem_iUnion.2 ⟨⟨k, hk3⟩, lt_of_le_of_ne ?_ (hy k).symm, ?_⟩
      · rw [ey]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk1 (by positivity))
      · have := mul_lt_mul_of_pos_left hk2 (by positivity : (0 : ℝ) < 1 / 3 ^ i)
        rw [mul_add, mul_one] at this
        dsimp only
        linarith
    filter_upwards [ae_restrict_of_ae hcover, ae_restrict_of_ae_restrict_of_subset hJ
      (ae_restrict_mem measurableSet_Ioo)] with y h1 h2
    exact h1 h2
  filter_upwards [hgrid] with y hy
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  set K : Idx i := ![⟨n, hn⟩, k] with hK
  set v : ℝ := ⨍ z in qcell α β 1 i K, f z with hv
  have hconst : ∀ x ∈ Ioo x₀ (x₀ + 1 / 3 ^ i), cm α β 1 i f (x, y) = v := by
    intro x hxm
    have : (x, y) ∈ qcell α β 1 i K := by
      refine ⟨?_, ?_⟩
      · simpa [hK, hx₀] using hxm
      · simpa [hK] using hk
    rw [cm_of_mem zero_le_one f this]
  have hval : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, x ∈ Ioo x₀ (x₀ + 1 / 3 ^ i)) →
      ∫ x in Ioo a b, cm α β 1 i f (x, y) = (b - a) * v := by
    intro a b hab hs
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => v)
      (fun x hxm => hconst x (hs x hxm)), setIntegral_const,
      Real.volume_real_Ioo_of_le hab, smul_eq_mul]
  have p1 : (0 : ℝ) ≤ 1 / 3 ^ i := by positivity
  have p2 : (0 : ℝ) ≤ 1 / 3 ^ (i + 1) := by positivity
  rw [hval _ _ (le_add_of_nonneg_right p2) hx, hval _ _ (le_add_of_nonneg_right p1) fun x h => h,
    add_sub_cancel_left, add_sub_cancel_left, pow_succ]
  ring

/-- The sum of infinitely many vectors in finitely many dimensions. -/
lemma sqrt_sum_sq_le_tsum {ι : Type*} [Fintype ι] {b : ℕ → ι → ℝ} {J : ι → ℝ} {B : ℕ → ℝ}
    (hJ0 : ∀ K, 0 ≤ J K)
    (hJ : ∀ K, J K ≤ ∑' n, b n K) (hB : ∀ n, √(∑ K, b n K ^ 2) ≤ B n) (hBs : Summable B) :
    √(∑ K, J K ^ 2) ≤ ∑' n, B n := by
  set f : ℕ → EuclideanSpace ℝ ι := fun n => WithLp.toLp 2 (b n) with hf
  have hnorm : ∀ n, ‖f n‖ = √(∑ K, b n K ^ 2) := by
    intro n
    rw [EuclideanSpace.norm_eq]
    simp [hf]
  have hsn : Summable fun n => ‖f n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hnorm n).le.trans (hB n)) hBs
  have hsf : Summable f := hsn.of_norm
  have hcoord : ∀ K, (∑' n, f n) K = ∑' n, b n K := by
    intro K
    exact (EuclideanSpace.proj (𝕜 := ℝ) K).map_tsum hsf
  have h1 : √(∑ K, J K ^ 2) ≤ ‖∑' n, f n‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun K _ => ?_)
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (hJ0 K) (hJ K) 2
  refine h1.trans ((norm_tsum_le_tsum_norm hsn).trans ?_)
  exact hsn.tsum_le_tsum (fun n => (hnorm n).le.trans (hB n)) hBs

/-- The means on two consecutive columns. -/
lemma abs_column_succ_le {i n n' m : ℕ} (hn : n < 3 ^ i) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (box α β 1))) {x₀ x₁ : ℝ} (hx₀ : x₀ = α + 1 / 3 ^ i * n)
    (hx₁ : x₁ = α + 1 / 3 ^ (i + 1) * n')
    (hx : Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) ⊆ Ioo x₀ (x₀ + 1 / 3 ^ i))
    {k : ℕ} (hk : k < 3 ^ m) (hmi : m ≤ i) {J : Set ℝ}
    (hJ : J = Ioo (β + 1 / 3 ^ m * k) (β + 1 / 3 ^ m * k + 1 / 3 ^ m)) :
    |(∫ q in Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) ×ˢ J, f q) / (1 / 3 ^ (i + 1) * (1 / 3 ^ m)) -
        (∫ q in Ioo x₀ (x₀ + 1 / 3 ^ i) ×ˢ J, f q) / (1 / 3 ^ i * (1 / 3 ^ m))| ≤
      √(∫ q in Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) ×ˢ J,
          (cm α β 1 (i + 1) f - cm α β 1 i f) q ^ 2) / √(1 / 3 ^ (i + 1) * (1 / 3 ^ m)) := by
  set I₀ := Ioo x₀ (x₀ + 1 / 3 ^ i) with hI₀
  set I₁ := Ioo x₁ (x₁ + 1 / 3 ^ (i + 1)) with hI₁
  set h₁ : ℝ := 1 / 3 ^ (i + 1) with hh₁
  set H : ℝ := 1 / 3 ^ m with hH
  have h₁0 : 0 < h₁ := by positivity
  have H0 : 0 < H := by positivity
  have hJsub : J ⊆ Ioo β (β + 1) := by
    rw [hJ]
    exact Ioo_mul_subset (j := m) (by norm_num) ⟨k, hk⟩
  have hI₀sub : I₀ ⊆ Ioo α (α + 1) := by
    rw [hI₀, hx₀]
    exact Ioo_mul_subset (j := i) (by norm_num) ⟨n, hn⟩
  have hsub₀ : I₀ ×ˢ J ⊆ box α β 1 := prod_mono hI₀sub hJsub
  have hsub₁ : I₁ ×ˢ J ⊆ box α β 1 := prod_mono (hx.trans hI₀sub) hJsub
  have hJm : MeasurableSet J := hJ ▸ measurableSet_Ioo
  -- the rectangles belong to the grids
  set p : ℕ := 3 ^ (i - m) with hp
  have hpH : ∀ j : ℕ, H * (j : ℝ) = 1 / 3 ^ i * ((p * j : ℕ) : ℝ) := by
    intro j
    have e : (3 : ℝ) ^ i = 3 ^ m * 3 ^ (i - m) := by rw [← pow_add, Nat.add_sub_cancel' hmi]
    rw [hp, hH, e]
    push_cast
    field_simp
  have hJ0 : J = Ioo (β + 1 / 3 ^ i * ((p * k : ℕ) : ℝ))
      (β + 1 / 3 ^ i * ((p * (k + 1) : ℕ) : ℝ)) := by
    rw [hJ, ← hpH, ← hpH]
    congr 1
    push_cast
    ring
  have hJ1 : J = Ioo (β + 1 / 3 ^ (i + 1) * ((3 * (p * k) : ℕ) : ℝ))
      (β + 1 / 3 ^ (i + 1) * ((3 * (p * (k + 1)) : ℕ) : ℝ)) := by
    have e : ∀ j : ℕ, (1 : ℝ) / 3 ^ (i + 1) * ((3 * j : ℕ) : ℝ) = 1 / 3 ^ i * (j : ℝ) := by
      intro j
      rw [pow_succ]
      push_cast
      field_simp
    rw [hJ0, e, e]
  have g0 : ∫ q in I₀ ×ˢ J, f q = ∫ q in I₀ ×ˢ J, cm α β 1 i f q := by
    refine setIntegral_grid hf (measurableSet_Ioo.prod hJm) hsub₀ fun K => ?_
    have e : I₀ = Ioo (α + 1 / 3 ^ i * n) (α + 1 / 3 ^ i * ((n + 1 : ℕ) : ℝ)) := by
      rw [hI₀, hx₀]
      congr 1
      push_cast
      ring
    rw [e, hJ0]
    exact indicator_grid_const _ _ _ _ K
  have g1 : ∫ q in I₁ ×ˢ J, f q = ∫ q in I₁ ×ˢ J, cm α β 1 (i + 1) f q := by
    refine setIntegral_grid hf (measurableSet_Ioo.prod hJm) hsub₁ fun K => ?_
    have e : I₁ = Ioo (α + 1 / 3 ^ (i + 1) * n') (α + 1 / 3 ^ (i + 1) * ((n' + 1 : ℕ) : ℝ)) := by
      rw [hI₁, hx₁, hh₁]
      congr 1
      push_cast
      ring
    rw [e, hJ1]
    exact indicator_grid_const _ _ _ _ K
  have third : ∫ q in I₁ ×ˢ J, cm α β 1 i f q = (1 / 3) * ∫ q in I₀ ×ˢ J, f q := by
    rw [g0, hI₀, hI₁, hx₀]
    exact setIntegral_third_column hn f (by rw [← hx₀]; exact hx) hJsub
  have hrest : volume.restrict (I₁ ×ˢ J) ≤ volume.restrict (box α β 1) :=
    Measure.restrict_mono hsub₁ le_rfl
  have hfin : volume (I₁ ×ˢ J) ≠ ∞ := by
    refine ((measure_mono hsub₁).trans_lt ?_).ne
    rw [volume_box]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hΔ : MemLp (cm α β 1 (i + 1) f - cm α β 1 i f) 2 (volume.restrict (I₁ ×ˢ J)) :=
    ((memLp_cm α β 1 (i + 1) f _ 2).sub (memLp_cm α β 1 i f _ 2)).mono_measure hrest
  have hvol : volume.real (I₁ ×ˢ J) = h₁ * H := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, hI₁, hJ, Real.volume_Ioo,
      Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdiff : (∫ q in I₁ ×ˢ J, f q) / (h₁ * H) - (∫ q in I₀ ×ˢ J, f q) / (1 / 3 ^ i * H) =
      (∫ q in I₁ ×ˢ J, (cm α β 1 (i + 1) f - cm α β 1 i f) q) / (h₁ * H) := by
    have i1 : Integrable (cm α β 1 (i + 1) f) (volume.restrict (I₁ ×ˢ J)) :=
      ((memLp_cm α β 1 (i + 1) f (volume.restrict (box α β 1)) 2).mono_measure hrest
        |>.integrable_norm_pow two_ne_zero |> fun _ =>
          ((memLp_cm α β 1 (i + 1) f (volume.restrict (box α β 1)) 2).integrable
            (by norm_num)).mono_measure hrest)
    have i2 : Integrable (cm α β 1 i f) (volume.restrict (I₁ ×ˢ J)) :=
      ((memLp_cm α β 1 i f (volume.restrict (box α β 1)) 2).integrable
        (by norm_num)).mono_measure hrest
    simp only [Pi.sub_apply]
    rw [integral_sub i1 i2, ← g1, third]
    have e : (1 : ℝ) / 3 ^ i = 3 * h₁ := by
      rw [hh₁, pow_succ]
      field_simp
    rw [e]
    field_simp
  have hcs := sq_setIntegral_le hfin hΔ
  rw [hvol] at hcs
  have hhH : 0 < h₁ * H := mul_pos h₁0 H0
  rw [hdiff, abs_div, abs_of_pos hhH]
  set X := ∫ q in I₁ ×ˢ J, (cm α β 1 (i + 1) f - cm α β 1 i f) q ^ 2 with hX
  have hX0 : 0 ≤ X := integral_nonneg fun q => sq_nonneg _
  have habs : |∫ q in I₁ ×ˢ J, (cm α β 1 (i + 1) f - cm α β 1 i f) q| ≤ √(h₁ * H) * √X := by
    rw [← Real.sqrt_mul hhH.le]
    exact Real.abs_le_sqrt hcs
  refine (div_le_div_of_nonneg_right habs hhH.le).trans (le_of_eq ?_)
  have s0 : √(h₁ * H) ≠ 0 := (Real.sqrt_pos.2 hhH).ne'
  rw [div_eq_div_iff hhH.ne' s0]
  have := Real.mul_self_sqrt hhH.le
  linear_combination √X * this

/-- The two columns at the common edge have asymptotically the same mean. -/
lemma tendsto_column_diff {m : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfm : MemLp f 2 (volume.restrict (box α β 1)))
    (hgm : MemLp g 2 (volume.restrict (box α β 1)))
    (hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + 1)),
      LineAC α (α + 1) (fun x => f (x, y)) (fun x => g (x, y)))
    {e : ℝ} (he₁ : α + 1 / 3 ^ m ≤ e) (he₂ : e + 1 / 3 ^ m ≤ α + 1) {J : Set ℝ}
    (hJ : J ⊆ Ioo β (β + 1)) {H : ℝ} (hH : 0 < H) :
    Tendsto (fun N : ℕ =>
      (∫ q in Ioo e (e + 1 / 3 ^ (m + N)) ×ˢ J, f q) / (1 / 3 ^ (m + N) * H) -
      (∫ q in Ioo (e - 1 / 3 ^ (m + N)) e ×ˢ J, f q) / (1 / 3 ^ (m + N) * H))
      atTop (nhds 0) := by
  set h : ℕ → ℝ := fun N => 1 / 3 ^ (m + N) with hh
  have h0 : ∀ N, 0 < h N := fun N => by positivity
  have hle : ∀ N, h N ≤ 1 / 3 ^ m := by
    intro N
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m N))
  set S : ℕ → Set (ℝ × ℝ) := fun N => Ioo (e - h N) (e + h N) ×ˢ J with hS
  set μ := volume.restrict (box α β 1) with hμ
  have hSbox : ∀ N, S N ⊆ box α β 1 := fun N =>
    prod_mono (Ioo_subset_Ioo (by linarith [hle N]) (by linarith [hle N])) hJ
  have hg1 : Integrable (fun q => |g q|) μ := (hgm.integrable (by norm_num)).abs
  have hlim : Tendsto (fun N => ∫ q in S N, |g q| ∂μ) atTop (nhds 0) := by
    refine hg1.tendsto_setIntegral_nhds_zero ?_
    have hvol : ∀ N, μ (S N) ≤ ENNReal.ofReal (2 * h N) := by
      intro N
      refine (Measure.restrict_apply_le _ _).trans ?_
      have : S N ⊆ Ioo (e - h N) (e + h N) ×ˢ Ioo β (β + 1) := prod_mono Subset.rfl hJ
      refine (measure_mono this).trans (le_of_eq ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show β + 1 - β = 1 by ring, ENNReal.ofReal_one, mul_one]
      congr 1
      ring
    have h2 : Tendsto (fun N => ENNReal.ofReal (2 * h N)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h3 : Tendsto (fun N : ℕ => (3 : ℝ)⁻¹ ^ (m + N)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_atTop_mono (fun N => Nat.le_add_left N m) tendsto_id)
      have h4 := h3.const_mul 2
      rw [mul_zero] at h4
      exact h4.congr fun N => by simp only [hh, inv_pow, one_div]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) hvol
  have hbound : ∀ N, ‖(∫ q in Ioo e (e + h N) ×ˢ J, f q) / (h N * H) -
      (∫ q in Ioo (e - h N) e ×ˢ J, f q) / (h N * H)‖ ≤ H⁻¹ * ∫ q in S N, |g q| ∂μ := by
    intro N
    set R : Set (ℝ × ℝ) := Ioo (e - h N) e ×ˢ J with hR
    have hRbox : R ⊆ box α β 1 :=
      (Set.prod_mono (Ioo_subset_Ioo le_rfl (by linarith [h0 N])) Subset.rfl).trans (hSbox N)
    have hLbox : Ioo e (e + h N) ×ˢ J ⊆ box α β 1 :=
      (Set.prod_mono (Ioo_subset_Ioo (by linarith [h0 N]) le_rfl) Subset.rfl).trans (hSbox N)
    have hmp : MeasurePreserving (Prod.map (fun x : ℝ => x + h N) (id : ℝ → ℝ)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_add_right volume (h N)).prod (MeasurePreserving.id volume)
    have hemb : MeasurableEmbedding (Prod.map (fun x : ℝ => x + h N) (id : ℝ → ℝ)) :=
      (measurableEmbedding_addRight (h N)).prodMap MeasurableEmbedding.id
    have hpre : Prod.map (fun x : ℝ => x + h N) (id : ℝ → ℝ) ⁻¹' (Ioo e (e + h N) ×ˢ J) = R := by
      rw [preimage_prod_map_prod, preimage_add_const_Ioo, preimage_id, add_sub_cancel_right]
    have htr : ∫ q in Ioo e (e + h N) ×ˢ J, f q = ∫ q in R, f (q.1 + h N, q.2) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb hemb f _).symm
    have hfR : IntegrableOn f R := IntegrableOn.mono_set (hfm.integrable (by norm_num)) hRbox
    have hTfR : IntegrableOn (fun q => f (q.1 + h N, q.2)) R := by
      have : IntegrableOn f (Ioo e (e + h N) ×ˢ J) :=
        IntegrableOn.mono_set (hfm.integrable (by norm_num)) hLbox
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).2 this
    set P : ℝ → ℝ := fun y => ∫ t in Ioo (e - h N) (e + h N), |g (t, y)| with hP
    have hgS : Integrable (fun q => |g q|)
        ((volume.restrict (Ioo (e - h N) (e + h N))).prod (volume.restrict J)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact IntegrableOn.mono_set hg1 (hSbox N)
    have hPi : Integrable P (volume.restrict J) := hgS.integral_prod_right
    have hIR : volume.restrict R =
        (volume.restrict (Ioo (e - h N) e)).prod (volume.restrict J) := by
      rw [hR, Measure.volume_eq_prod, Measure.prod_restrict]
    have hPR : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * P q.2) (volume.restrict R) := by
      rw [hIR]
      exact Integrable.mul_prod (integrable_const (1 : ℝ)) hPi
    have hpt : ∀ᵐ q ∂volume.restrict R, ‖f (q.1 + h N, q.2) - f q‖ ≤ 1 * P q.2 := by
      have hAC : ∀ᵐ y ∂volume.restrict J, ∀ᵐ x ∂volume.restrict (Ioo (e - h N) e),
          ‖f (x + h N, y) - f (x, y)‖ ≤ P y := by
        have hsec : ∀ᵐ y ∂volume.restrict J,
            Integrable (fun t => |g (t, y)|) (volume.restrict (Ioo (e - h N) (e + h N))) :=
          hgS.prod_left_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ hor, hsec] with y hy hys
        have hsub : Ioo (e - h N) e ⊆ Ioo α (α + 1 - h N) :=
          Ioo_subset_Ioo (by linarith [hle N]) (by linarith [hle N])
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_incr_eq hy (h0 N).le),
          ae_restrict_mem measurableSet_Ioo] with x hx hxm
        rw [hx, intervalIntegral.integral_of_le (by linarith [h0 N])]
        refine (norm_integral_le_integral_norm _).trans ?_
        simp only [Real.norm_eq_abs]
        refine setIntegral_mono_set hys (Eventually.of_forall fun t => abs_nonneg _) ?_
        refine LE.le.eventuallySubset fun t ht =>
          ⟨hxm.1.trans ht.1, ht.2.trans_lt (by linarith [hxm.2])⟩
      have hm : MeasurableSet {q : ℝ × ℝ | ‖f (q.1 + h N, q.2) - f q‖ ≤
          ∫ t in Ioo (e - h N) (e + h N), |g (t, q.2)|} := by
        refine measurableSet_le (((hf.comp ((measurable_fst.add_const (h N)).prodMk
          measurable_snd)).sub hf).norm) ?_
        have hgm' : Measurable fun w : ℝ × ℝ => |g (w.2, w.1)| :=
          continuous_abs.measurable.comp (hg.comp (measurable_snd.prodMk measurable_fst))
        have hPm : Measurable P :=
          (hgm'.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ioo (e - h N) (e + h N)))).measurable
        exact hPm.comp measurable_snd
      rw [hIR]
      simp only [one_mul]
      have hsw : ∀ᵐ w ∂(volume.restrict J).prod (volume.restrict (Ioo (e - h N) e)),
          ‖f (w.2 + h N, w.1) - f (w.2, w.1)‖ ≤ P w.1 := by
        refine (Measure.ae_prod_iff_ae_ae ?_).2 hAC
        exact measurable_swap hm
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsw
    have hmain : ‖∫ q in R, (f (q.1 + h N, q.2) - f q)‖ ≤ h N * ∫ y in J, P y := by
      refine (norm_integral_le_of_norm_le hPR hpt).trans (le_of_eq ?_)
      rw [hIR, integral_prod_mul (fun _ : ℝ => (1 : ℝ)) P, setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith [h0 N]), smul_eq_mul, mul_one, sub_sub_cancel]
    have hPS : ∫ y in J, P y = ∫ q in S N, |g q| ∂μ := by
      rw [hμ, Measure.restrict_restrict_of_subset (hSbox N)]
      have e2 : volume.restrict (S N) =
          (volume.restrict (Ioo (e - h N) (e + h N))).prod (volume.restrict J) := by
        rw [hS, Measure.volume_eq_prod, Measure.prod_restrict]
      rw [e2, integral_prod_symm _ hgS]
    rw [htr, ← sub_div, ← integral_sub hTfR hfR, norm_div,
      Real.norm_of_nonneg (mul_nonneg (h0 N).le hH.le)]
    rw [hPS] at hmain
    refine (div_le_div_of_nonneg_right hmain (mul_nonneg (h0 N).le hH.le)).trans (le_of_eq ?_)
    have := (h0 N).ne'
    field_simp
  have hlim2 := hlim.const_mul H⁻¹
  rw [mul_zero] at hlim2
  exact squeeze_zero_norm hbound hlim2

end PlanarASD.Means

end
