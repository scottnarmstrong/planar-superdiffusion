module

public import PlanarASD.Statements.Insertion.Conclusion
public import PlanarASD.Statements.Contours.Lines
import PlanarASD.Proofs.PDE.Means.LineSlices
import PlanarASD.Proofs.PDE.Means.LineHolder
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The sum over the curves around the squares

Proof of `GridSum.Stmt` (step `u.slices`, (10.19), proof of Proposition 3.5). The curve is the
boundary of `3Q + θ`; its sides are segments of length `3a`, to which Lemma 9.3 (ii) is applied
directly. The two coordinates of the shift `θ` are chosen separately.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarASD

/-- The squared seminorm on the interval `σ` of the function on the line `t`. -/
private theorem measurable_lineSeminorm {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    (s : ℝ) (σ : Set ℝ) : Measurable fun t => lineSeminormSq s σ (g t) := by
  unfold lineSeminormSq
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (|g q.1.1 q.1.2 - g q.1.1 q.2| ^ 2 / |q.1.2 - q.2| ^ (1 + 2 * s)) := by
    have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 :=
      hg.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))
    have h3 : Measurable fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.2 :=
      hg.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (((h2.sub h3).abs.pow_const 2).div
      (((measurable_snd.comp measurable_fst).sub measurable_snd).abs.pow_const _)).ennreal_ofReal
  exact (h1.lintegral_prod_right' (ν := volume.restrict σ)).lintegral_prod_right'
    (ν := volume.restrict σ)

/-- Intervals of which no point lies in more than four: the seminorms add up to at most four times
the seminorm on the large interval. -/
private theorem sum_lineSeminorm_le {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) (σ : Set ℝ)
    (N : Finset ℤ) (I : ℤ → Set ℝ) (hI : ∀ n ∈ N, MeasurableSet (I n)) (hIσ : ∀ n ∈ N, I n ⊆ σ)
    (hover : ∀ x : ℝ, ∑ n ∈ N, (I n).indicator (1 : ℝ → ℝ≥0∞) x ≤ 4) :
    ∑ n ∈ N, lineSeminormSq s (I n) f ≤ 4 * lineSeminormSq s σ f := by
  set F : ℝ → ℝ≥0∞ := fun x => ∫⁻ y in σ, ENNReal.ofReal (|f x - f y| ^ 2 / |x - y| ^ (1 + 2 * s))
    with hF
  have hFm : Measurable F := by
    have h1 : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (|f q.1 - f q.2| ^ 2 / |q.1 - q.2| ^ (1 + 2 * s)) :=
      ((((hf.measurable.comp measurable_fst).sub (hf.measurable.comp measurable_snd)).abs.pow_const
        2).div ((measurable_fst.sub measurable_snd).abs.pow_const _)).ennreal_ofReal
    exact h1.lintegral_prod_right' (ν := volume.restrict σ)
  have h1 : ∀ n ∈ N, lineSeminormSq s (I n) f ≤ ∫⁻ x in σ, (I n).indicator F x := by
    intro n hn
    rw [setLIntegral_indicator (hI n hn), inter_eq_left.2 (hIσ n hn)]
    exact lintegral_mono fun x => lintegral_mono_set (hIσ n hn)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← lintegral_finsetSum N fun n hn => hFm.indicator (hI n hn)]
  change _ ≤ 4 * ∫⁻ x in σ, F x
  rw [← lintegral_const_mul _ hFm]
  refine lintegral_mono fun x => ?_
  have e : ∀ n, (I n).indicator F x = (I n).indicator (1 : ℝ → ℝ≥0∞) x * F x := fun n => by
    by_cases hx : x ∈ I n <;> simp [hx]
  simp only [e]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (hover x) _

/-- Integrals over disjoint translates of `[0,a)`. -/
private theorem sum_shift_le {G : ℝ → ℝ≥0∞} (hG : Measurable G) {a : ℝ} (ha : 0 < a)
    (K : Finset ℤ) (c : ℤ) {lo hi : ℝ} (hK : ∀ m ∈ K, lo ≤ a * (m + c) ∧ a * (m + c + 1) ≤ hi) :
    ∫⁻ t in Ico 0 a, ∑ m ∈ K, G (a * (m + c) + t) ≤ ∫⁻ t in Ioo lo hi, G t := by
  have h1 : ∀ m : ℤ, ∫⁻ t in Ico 0 a, G (a * (m + c) + t) =
      ∫⁻ t in Ico (a * (m + c)) (a * (m + c + 1)), G t := by
    intro m
    have h2 := (measurePreserving_add_left volume (a * (m + c))).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft (a * (m + c))).measurableEmbedding G
      (Ico (a * (m + c)) (a * (m + c + 1)))
    have e : (fun t => a * (m + c) + t) ⁻¹' Ico (a * (m + c)) (a * (m + c + 1)) = Ico 0 a := by
      rw [preimage_const_add_Ico, sub_self]
      congr 1; ring
    rwa [e] at h2
  rw [lintegral_finsetSum K fun m _ => by fun_prop]
  rw [Finset.sum_congr rfl fun m _ => h1 m]
  have hdisj : (K : Set ℤ).PairwiseDisjoint fun m => Ico (a * (m + c)) (a * (m + c + 1)) := by
    have key : ∀ m n : ℤ, m < n →
        Disjoint (Ico (a * (m + c)) (a * (m + c + 1))) (Ico (a * (n + c)) (a * (n + c + 1))) := by
      intro m n hmn
      have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hmn
      have h3 : a * (m + c + 1) ≤ a * (n + c) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      exact disjoint_left.2 fun x hx hx' => lt_irrefl x (hx.2.trans_le (h3.trans hx'.1))
    intro m _ n _ hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  rw [← lintegral_biUnion_finset hdisj fun m _ => measurableSet_Ico]
  refine (lintegral_mono_set (iUnion₂_subset fun m hm => ?_)).trans
    (setLIntegral_congr Ioo_ae_eq_Icc.symm).le
  exact Ico_subset_Icc_self.trans (Icc_subset_Icc (hK m hm).1 (hK m hm).2)

/-- The choice of one coordinate of the shift. The sides of the curves in the direction of the
coordinate `i` lie on lines indexed by the coordinate `j`. -/
private theorem exists_shift {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (s : ℝ)
    {a : ℝ} (ha : 0 < a) (T : Finset (Fin 2 → ℤ)) (i j : Fin 2) (hij : i ≠ j) (lo hi : Plane)
    (hT : ∀ k ∈ T, ∀ l, lo l ≤ a * (k l - 2) ∧ a * (k l + 3) ≤ hi l) :
    ∃ θ ∈ Ico 0 a, ∀ θ' ∈ Ico 0 a,
      (∑ k ∈ T, (lineSeminormSq s (Icc (a * (k i - 1) + θ') (a * (k i + 2) + θ'))
            (g (a * (k j - 1) + θ)) +
          lineSeminormSq s (Icc (a * (k i - 1) + θ') (a * (k i + 2) + θ'))
            (g (a * (k j + 2) + θ)))) ≤
        8 * (∫⁻ t in Ioo (lo j) (hi j), lineSeminormSq s (Ioo (lo i) (hi i)) (g t)) /
          ENNReal.ofReal a := by
  set G : ℝ → ℝ≥0∞ := fun t => lineSeminormSq s (Ioo (lo i) (hi i)) (g t) with hG
  have hGm : Measurable G := measurable_lineSeminorm hg s _
  set E := ∫⁻ t in Ioo (lo j) (hi j), G t with hE
  classical
  set K := T.image fun k => k j with hK
  set Φ : ℝ → ℝ≥0∞ := fun t => ∑ m ∈ K, 4 * G (a * (m + (-1 : ℤ)) + t) +
    ∑ m ∈ K, 4 * G (a * (m + (2 : ℤ)) + t) with hΦ
  have hΦm : Measurable Φ := by fun_prop
  have hint : ∫⁻ t in Ico 0 a, Φ t ≤ 8 * E := by
    have h1 : ∀ c : ℤ, (c = -1 ∨ c = 2) →
        ∫⁻ t in Ico 0 a, ∑ m ∈ K, 4 * G (a * (m + c) + t) ≤ 4 * E := by
      intro c hc
      have e : (fun t => ∑ m ∈ K, 4 * G (a * (m + c) + t)) =
          fun t => 4 * ∑ m ∈ K, G (a * (m + c) + t) := by
        funext t; rw [Finset.mul_sum]
      rw [e, lintegral_const_mul _ (by fun_prop)]
      refine mul_le_mul_right (sum_shift_le hGm ha K c fun m hm => ?_) _
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      have h2 := hT k hk j
      have h3 : (-1 : ℝ) ≤ c ∧ (c : ℝ) ≤ 2 := by
        rcases hc with rfl | rfl <;> norm_num
      exact ⟨h2.1.trans (mul_le_mul_of_nonneg_left (by linarith [h3.1]) ha.le),
        (mul_le_mul_of_nonneg_left (by linarith [h3.2]) ha.le).trans h2.2⟩
    have h4 : (8 : ℝ≥0∞) * E = 4 * E + 4 * E := by rw [← add_mul]; norm_num
    simp only [hΦ]
    rw [lintegral_add_left (by fun_prop), h4]
    exact add_le_add (h1 _ (Or.inl rfl)) (h1 _ (Or.inr rfl))
  have hvol : volume (Ico (0 : ℝ) a) = ENNReal.ofReal a := by rw [Real.volume_Ico, sub_zero]
  have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  obtain ⟨θ, hθ, hle⟩ := exists_le_setLAverage (μ := volume) (s := Ico (0 : ℝ) a) (f := Φ)
    (by rw [hvol]; exact ha') (by rw [hvol]; exact ENNReal.ofReal_ne_top) hΦm.aemeasurable
  rw [setLAverage_eq, hvol] at hle
  refine ⟨θ, hθ, fun θ' hθ' => le_trans ?_ (hle.trans (ENNReal.div_le_div_right hint _))⟩
  rw [Finset.sum_add_distrib]
  -- the sides on one line overlap at most four times
  have hfib : ∀ c : ℝ, ∀ m ∈ K, ∑ k ∈ T with k j = m,
      lineSeminormSq s (Icc (a * (k i - 1) + θ') (a * (k i + 2) + θ')) (g (a * (m + c) + θ)) ≤
      4 * G (a * (m + c) + θ) := by
    intro c m _
    set I : ℤ → Set ℝ := fun n => Icc (a * (n - 1) + θ') (a * (n + 2) + θ') with hI
    set N := (T.filter fun k => k j = m).image fun k => k i with hN
    have hinj : Set.InjOn (fun k : Fin 2 → ℤ => k i) (T.filter fun k => k j = m) := by
      intro k hk k' hk' hkk
      funext l
      have hl : l = i ∨ l = j := by omega
      rcases hl with rfl | rfl
      · exact hkk
      · exact (Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm
    have hsum : ∑ k ∈ T with k j = m, lineSeminormSq s (I (k i)) (g (a * (m + c) + θ)) =
        ∑ n ∈ N, lineSeminormSq s (I n) (g (a * (m + c) + θ)) := by
      rw [hN, Finset.sum_image hinj]
    change ∑ k ∈ T with k j = m, lineSeminormSq s (I (k i)) (g (a * (m + c) + θ)) ≤ _
    rw [hsum]
    refine sum_lineSeminorm_le (hg.comp (Continuous.prodMk_right (a * (m + c) + θ))) s _ N I
      (fun n _ => measurableSet_Icc) (fun n hn => ?_) fun x => ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      have h2 := hT k (Finset.mem_filter.1 hk).1 i
      refine Icc_subset_Ioo ?_ ?_
      · have h3 : a * ((k i : ℝ) - 2) < a * (k i - 1) := mul_lt_mul_of_pos_left (by linarith) ha
        linarith [h2.1, hθ'.1]
      · have h3 : a * ((k i : ℝ) + 2) + a = a * (k i + 3) := by ring
        linarith [h2.2, hθ'.2]
    · have e : ∀ n, (I n).indicator (1 : ℝ → ℝ≥0∞) x = if x ∈ I n then 1 else 0 := fun n => by
        by_cases hx : x ∈ I n <;> simp [hx]
      simp only [e]
      rw [Finset.sum_boole]
      set y := (x - θ') / a with hy
      have hsub : (N.filter fun n => x ∈ I n) ⊆ Finset.Icc (⌈y⌉ - 2) (⌈y⌉ + 1) := by
        intro n hn
        have h1 := (Finset.mem_filter.1 hn).2
        have h2 : (n : ℝ) - 1 ≤ y := by
          rw [hy, le_div_iff₀ ha]; linarith [h1.1]
        have h3 : y ≤ n + 2 := by
          rw [hy, div_le_iff₀ ha]; linarith [h1.2]
        have h4 : ⌈y⌉ ≤ n + 2 := Int.ceil_le.2 (by exact_mod_cast h3)
        have h5 : n - 1 ≤ ⌈y⌉ := by
          have h6 : ((n - 1 : ℤ) : ℝ) ≤ (⌈y⌉ : ℝ) := by
            push_cast; exact h2.trans (Int.le_ceil y)
          exact_mod_cast h6
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h1 := Finset.card_le_card hsub
      have h2 : (Finset.Icc (⌈y⌉ - 2) (⌈y⌉ + 1)).card = 4 := by
        rw [Int.card_Icc]
        have : ⌈y⌉ + 1 + 1 - (⌈y⌉ - 2) = 4 := by ring
        rw [this]; rfl
      exact_mod_cast h1.trans_eq h2
  have hmain : ∀ c : ℤ, ∑ k ∈ T,
      lineSeminormSq s (Icc (a * (k i - 1) + θ') (a * (k i + 2) + θ'))
        (g (a * (k j + c) + θ)) ≤ ∑ m ∈ K, 4 * G (a * (m + c) + θ) := by
    intro c
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Fin 2 → ℤ => k j) (t := K)
      fun k hk => Finset.mem_image_of_mem _ hk]
    refine Finset.sum_le_sum fun m hm => le_trans (le_of_eq ?_) (hfib c m hm)
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  have h1 := hmain (-1)
  have h2 := hmain 2
  have e1 : ∀ x : ℝ, x + ((-1 : ℤ) : ℝ) = x - 1 := fun x => by push_cast; ring
  have e2 : ∀ x : ℝ, x + ((2 : ℤ) : ℝ) = x + 2 := fun x => by norm_num
  simp only [hΦ]
  simp only [e1, e2] at h1 h2 ⊢
  exact add_le_add h1 h2

/-- Step `u.slices`, (10.19), proof of Proposition 3.5. -/
theorem GridSum.proof : GridSum.Stmt := by
  intro s hs lo hi hlohi
  have hs0 : 0 < s := by linarith [hs.1]
  have h0 : 0 < hi 0 - lo 0 := sub_pos.2 (hlohi 0)
  have h1 : 0 < hi 1 - lo 1 := sub_pos.2 (hlohi 1)
  set Λ := max 1 ((hi 0 - lo 0) / (hi 1 - lo 1) + (hi 1 - lo 1) / (hi 0 - lo 0)) with hΛ
  obtain ⟨C₁, hC₁, hslice⟩ := LineSlices.proof s ⟨hs0, hs.2⟩ Λ (le_max_left _ _)
  obtain ⟨C₂, hC₂, hosc⟩ := LineOsc.proof s hs
  set C : ℝ := 16 * C₂ * 3 ^ (2 * s - 1) * 8 * C₁ with hC
  have h3s : (0 : ℝ) < 3 ^ (2 * s - 1) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C, by positivity, fun U hU hHs a ha T hT => ?_⟩
  -- a continuous extension of `U`
  set cl : Fin 2 → ℝ → ℝ := fun l x => max (lo l) (min x (hi l)) with hcl
  have hclm : ∀ l x, cl l x ∈ Icc (lo l) (hi l) := fun l x =>
    ⟨le_max_left _ _, max_le (hlohi l).le (min_le_right _ _)⟩
  have hclid : ∀ l x, x ∈ Icc (lo l) (hi l) → cl l x = x := fun l x hx => by
    simp only [hcl]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  set π : Plane → Plane := fun x => !₂[cl 0 (x 0), cl 1 (x 1)] with hπ
  have hπm : ∀ x, π x ∈ closedRect lo hi := by
    intro x l
    fin_cases l
    · exact hclm 0 _
    · exact hclm 1 _
  have hπid : ∀ x ∈ closedRect lo hi, π x = x := by
    intro x hx
    ext l
    fin_cases l
    · exact hclid 0 _ (hx 0)
    · exact hclid 1 _ (hx 1)
  have hπc : Continuous π := by
    have hc : ∀ l : Fin 2, Continuous fun x : Plane => cl l (x l) := fun l => by
      have h : Continuous fun x : Plane => x l := PiLp.continuous_apply 2 _ l
      exact continuous_const.max (h.min continuous_const)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    fin_cases l
    · exact hc 0
    · exact hc 1
  set V : Plane → ℝ := fun x => U (π x) with hV
  have hVc : Continuous V := hU.comp_continuous hπc hπm
  have hVU : ∀ x ∈ closedRect lo hi, V x = U x := fun x hx => by rw [hV]; simp only [hπid x hx]
  have hBm : MeasurableSet (closedRect lo hi) := by
    have e : closedRect lo hi = ⋂ l, {x : Plane | lo l ≤ x l} ∩ {x | x l ≤ hi l} := by
      ext x; simp [closedRect]
    rw [e]
    have hc : ∀ l : Fin 2, Continuous fun x : Plane => x l := fun l => PiLp.continuous_apply 2 _ l
    exact (isClosed_iInter fun l => (isClosed_le continuous_const (hc l)).inter
      (isClosed_le (hc l) continuous_const)).measurableSet
  have hsemi : hsSeminormSq s (closedRect lo hi) V = hsSeminormSq s (closedRect lo hi) U := by
    unfold hsSeminormSq
    refine setLIntegral_congr_fun hBm fun x hx => ?_
    exact setLIntegral_congr_fun hBm fun y hy => by rw [hVU x hx, hVU y hy]
  -- the two families of lines
  set gh : ℝ → ℝ → ℝ := fun t x => V !₂[x, t] with hgh
  set gv : ℝ → ℝ → ℝ := fun t y => V !₂[t, y] with hgv
  have hpt : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    fin_cases l
    · exact continuous_fst
    · exact continuous_snd
  have hghc : Continuous (Function.uncurry gh) := hVc.comp (hpt.comp continuous_swap)
  have hgvc : Continuous (Function.uncurry gv) := hVc.comp hpt
  have hT' : ∀ k ∈ T, ∀ l, lo l ≤ a * (k l - 2) ∧ a * (k l + 3) ≤ hi l := by
    intro k hk l
    have key : ∀ e : ℝ, |e| ≤ 5 * a / 2 →
        meshCentre a k + WithLp.toLp 2 (fun _ => e) ∈ closedRect lo hi := by
      intro e he
      refine hT k hk fun m => ?_
      have h : (meshCentre a k + WithLp.toLp 2 (fun _ => e) : Plane) m - meshCentre a k m = e := by
        simp
      rwa [h]
    have e1 := (key (-(5 * a / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]) l).1
    have e2 := (key (5 * a / 2) (by rw [abs_of_pos (by positivity)]) l).2
    have h4 : ∀ e : ℝ, (meshCentre a k + WithLp.toLp 2 (fun _ => e) : Plane) l =
        a * (k l + 1 / 2) + e := fun e => by simp [meshCentre]
    rw [h4] at e1 e2
    constructor
    · have : a * ((k l : ℝ) - 2) = a * (k l + 1 / 2) + -(5 * a / 2) := by ring
      rwa [this]
    · have : a * ((k l : ℝ) + 3) = a * (k l + 1 / 2) + 5 * a / 2 := by ring
      rwa [this]
  obtain ⟨θ₁, hθ₁, hH⟩ := exists_shift hghc s ha T 0 1 (by decide) lo hi hT'
  obtain ⟨θ₀, hθ₀, hW⟩ := exists_shift hgvc s ha T 1 0 (by decide) lo hi hT'
  refine ⟨!₂[θ₀, θ₁], fun l => ?_, ?_⟩
  · fin_cases l
    · exact hθ₀
    · exact hθ₁
  set θ : Plane := !₂[θ₀, θ₁] with hθ
  have hθ0 : θ 0 = θ₀ := rfl
  have hθ1 : θ 1 = θ₁ := rfl
  have hH' := hH θ₀ hθ₀
  have hW' := hW θ₁ hθ₁
  -- the four sides of one curve
  set Iv : (Fin 2 → ℤ) → Fin 2 → Set ℝ := fun k l =>
    Icc (a * (k l - 1) + θ l) (a * (k l + 2) + θ l) with hIv
  set Sh : (Fin 2 → ℤ) → ℝ≥0∞ := fun k =>
    lineSeminormSq s (Iv k 0) (gh (a * (k 1 - 1) + θ₁)) +
      lineSeminormSq s (Iv k 0) (gh (a * (k 1 + 2) + θ₁)) with hSh
  set Sv : (Fin 2 → ℤ) → ℝ≥0∞ := fun k =>
    lineSeminormSq s (Iv k 1) (gv (a * (k 0 - 1) + θ₀)) +
      lineSeminormSq s (Iv k 1) (gv (a * (k 0 + 2) + θ₀)) with hSv
  set κ : ℝ≥0∞ := ENNReal.ofReal (C₂ * (3 * a) ^ (2 * s - 1)) with hκ
  have hone : ∀ k ∈ T,
      ENNReal.ofReal (osc U (frontier (closedSquare (meshCentre a k + θ) (3 * a))) ^ 2) ≤
        16 * (κ * (Sh k + Sv k)) := by
    intro k hk
    by_cases htop : κ * (Sh k + Sv k) = ∞
    · rw [htop, ENNReal.mul_top (by norm_num)]
      exact le_top
    set z := meshCentre a k + θ with hz
    set p : Fin 2 → ℝ := fun l => a * (k l - 1) + θ l with hp
    set p' : Fin 2 → ℝ := fun l => a * (k l + 2) + θ l with hp'
    have hzl : ∀ l, z l = a * (k l + 1 / 2) + θ l := fun l => by simp [hz, meshCentre]
    have hpp : ∀ l, p l < p' l := fun l => by
      have : p' l = p l + 3 * a := by simp only [hp, hp']; ring
      linarith
    have hmem : ∀ x : Plane, x ∈ closedSquare z (3 * a) ↔ ∀ l, x l ∈ Icc (p l) (p' l) := by
      intro x
      refine forall_congr' fun l => ?_
      have e1 : p l = z l - 3 * a / 2 := by rw [hzl]; simp only [hp]; ring
      have e2 : p' l = z l + 3 * a / 2 := by rw [hzl]; simp only [hp']; ring
      rw [abs_le, mem_Icc, e1, e2]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hsqB : closedSquare z (3 * a) ⊆ closedRect lo hi := by
      intro x hx l
      have h2 := (hmem x).1 hx l
      have h3 := hT' k hk l
      have h4 : θ l ∈ Ico 0 a := by
        fin_cases l
        · exact hθ₀
        · exact hθ₁
      have h5 : a * ((k l : ℝ) - 2) ≤ a * (k l - 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      have h6 : a * ((k l : ℝ) + 2) + a = a * (k l + 3) := by ring
      simp only [hp, hp', mem_Icc] at h2
      exact ⟨by linarith [h2.1, h3.1, h4.1], by linarith [h2.2, h3.2, h4.2]⟩
    -- the oscillation on a side
    have hside : ∀ (I : Fin 2 → Set ℝ) (c d : ℝ) (w : ℝ → ℝ) (S : ℝ≥0∞), c < d → d - c = 3 * a →
        Continuous w → lineSeminormSq s (Icc c d) w ≤ S → κ * S ≠ ∞ →
        ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |w x - w y| ≤ √(κ * S).toReal := by
      intro _ c d w S hcd hlen hw hS hfin x hx y hy
      have h2 := hosc c d w hcd hw.continuousOn x hx y hy
      rw [hlen] at h2
      have h3 := ENNReal.toReal_mono hfin (h2.trans (mul_le_mul_right hS κ))
      rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h3
      exact Real.le_sqrt_of_sq_le h3
    have hfin : ∀ S ≤ Sh k + Sv k, κ * S ≠ ∞ := fun S hS =>
      ne_top_of_le_ne_top htop (mul_le_mul_right hS κ)
    have hlen : ∀ l, p' l - p l = 3 * a := fun l => by simp only [hp, hp']; ring
    have hwh : ∀ t, Continuous (gh t) := fun t => hghc.comp (Continuous.prodMk_right t)
    have hwv : ∀ t, Continuous (gv t) := fun t => hgvc.comp (Continuous.prodMk_right t)
    set Sb := lineSeminormSq s (Iv k 0) (gh (p 1)) with hSb
    set St := lineSeminormSq s (Iv k 0) (gh (p' 1)) with hSt
    set Sl := lineSeminormSq s (Iv k 1) (gv (p 0)) with hSl
    set Sr := lineSeminormSq s (Iv k 1) (gv (p' 0)) with hSr
    have hShk : Sh k = Sb + St := rfl
    have hSvk : Sv k = Sl + Sr := rfl
    have leb : Sb ≤ Sh k + Sv k := le_add_right (hShk ▸ le_self_add)
    have let' : St ≤ Sh k + Sv k := le_add_right (hShk ▸ le_add_self)
    have lel : Sl ≤ Sh k + Sv k := le_add_left (hSvk ▸ le_self_add)
    have ler : Sr ≤ Sh k + Sv k := le_add_left (hSvk ▸ le_add_self)
    set o : ℝ≥0∞ → ℝ := fun S => √(κ * S).toReal with ho
    have ho0 : ∀ S, 0 ≤ o S := fun S => Real.sqrt_nonneg _
    have hb := hside (Iv k) (p 0) (p' 0) (gh (p 1)) Sb (hpp 0) (hlen 0) (hwh _) le_rfl (hfin _ leb)
    have ht := hside (Iv k) (p 0) (p' 0) (gh (p' 1)) St (hpp 0) (hlen 0) (hwh _) le_rfl
      (hfin _ let')
    have hl := hside (Iv k) (p 1) (p' 1) (gv (p 0)) Sl (hpp 1) (hlen 1) (hwv _) le_rfl (hfin _ lel)
    have hr := hside (Iv k) (p 1) (p' 1) (gv (p' 0)) Sr (hpp 1) (hlen 1) (hwv _) le_rfl
      (hfin _ ler)
    set Os := o Sb + o St + o Sl + o Sr with hOs
    have hcorner : ∀ x ∈ frontier (closedSquare z (3 * a)), |V x - V !₂[p 0, p 1]| ≤ Os := by
      intro x hx
      have hxS : x ∈ closedSquare z (3 * a) := by
        have hc : IsClosed (closedSquare z (3 * a)) := by
          have e : closedSquare z (3 * a) = ⋂ l, {x : Plane | |x l - z l| ≤ 3 * a / 2} := by
            ext x; simp [closedSquare]
          rw [e]
          exact isClosed_iInter fun l => isClosed_le
            ((PiLp.continuous_apply 2 _ l).sub continuous_const).abs continuous_const
        exact hc.frontier_subset hx
      have hx' := (hmem x).1 hxS
      have hside' : ∃ l, x l = p l ∨ x l = p' l := by
        by_contra hcon
        push Not at hcon
        refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
        have h2 : ∀ᶠ y : Plane in nhds x, ∀ l, y l ∈ Ioo (p l) (p' l) := by
          refine Filter.eventually_all.2 fun l => ?_
          have hc : Continuous fun y : Plane => y l := PiLp.continuous_apply 2 _ l
          exact (hc.tendsto x).eventually (Ioo_mem_nhds
            (lt_of_le_of_ne (hx' l).1 (hcon l).1.symm) (lt_of_le_of_ne (hx' l).2 (hcon l).2))
        exact h2.mono fun y hy => (hmem y).2 fun l => Ioo_subset_Icc_self (hy l)
      have hxeq : x = !₂[x 0, x 1] := by
        ext l; fin_cases l <;> rfl
      have hp0 : p 0 ∈ Icc (p 0) (p' 0) := left_mem_Icc.2 (hpp 0).le
      have hp1 : p 1 ∈ Icc (p 1) (p' 1) := left_mem_Icc.2 (hpp 1).le
      have e0 := ho0 Sb
      have e1 := ho0 St
      have e2 := ho0 Sl
      have e3 := ho0 Sr
      obtain ⟨l, hl'⟩ := hside'
      fin_cases l
      · change x 0 = p 0 ∨ x 0 = p' 0 at hl'
        rcases hl' with h | h
        · have h2 : |V x - V !₂[p 0, p 1]| ≤ o Sl := by
            have h3 := hl (x 1) (hx' 1) (p 1) hp1
            rw [hxeq, h]
            exact h3
          linarith
        · have h2 : |V x - V !₂[p' 0, p 1]| ≤ o Sr := by
            have h3 := hr (x 1) (hx' 1) (p 1) hp1
            rw [hxeq, h]
            exact h3
          have h4 : |V !₂[p' 0, p 1] - V !₂[p 0, p 1]| ≤ o Sb :=
            hb (p' 0) (right_mem_Icc.2 (hpp 0).le) (p 0) hp0
          linarith [abs_sub_le (V x) (V !₂[p' 0, p 1]) (V !₂[p 0, p 1])]
      · change x 1 = p 1 ∨ x 1 = p' 1 at hl'
        rcases hl' with h | h
        · have h2 : |V x - V !₂[p 0, p 1]| ≤ o Sb := by
            have h3 := hb (x 0) (hx' 0) (p 0) hp0
            rw [hxeq, h]
            exact h3
          linarith
        · have h2 : |V x - V !₂[p 0, p' 1]| ≤ o St := by
            have h3 := ht (x 0) (hx' 0) (p 0) hp0
            rw [hxeq, h]
            exact h3
          have h4 : |V !₂[p 0, p' 1] - V !₂[p 0, p 1]| ≤ o Sl :=
            hl (p' 1) (right_mem_Icc.2 (hpp 1).le) (p 1) hp1
          linarith [abs_sub_le (V x) (V !₂[p 0, p' 1]) (V !₂[p 0, p 1])]
    have hOs0 : 0 ≤ Os := by
      have := ho0 Sb
      have := ho0 St
      have := ho0 Sl
      have := ho0 Sr
      positivity
    have hoscle : osc U (frontier (closedSquare z (3 * a))) ≤ 2 * Os := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hfr : ∀ x ∈ frontier (closedSquare z (3 * a)), x ∈ closedRect lo hi := by
        intro x hx
        have hc : IsClosed (closedSquare z (3 * a)) := by
          have e : closedSquare z (3 * a) = ⋂ l, {x : Plane | |x l - z l| ≤ 3 * a / 2} := by
            ext x; simp [closedSquare]
          rw [e]
          exact isClosed_iInter fun l => isClosed_le
            ((PiLp.continuous_apply 2 _ l).sub continuous_const).abs continuous_const
        exact hsqB (hc.frontier_subset hx)
      rw [Real.dist_eq, ← hVU x (hfr x hx), ← hVU y (hfr y hy)]
      have h2 := hcorner x hx
      have h3 := hcorner y hy
      rw [abs_sub_comm] at h3
      linarith [abs_sub_le (V x) (V !₂[p 0, p 1]) (V y)]
    have hsq : osc U (frontier (closedSquare z (3 * a))) ^ 2 ≤
        16 * (o Sb ^ 2 + o St ^ 2 + o Sl ^ 2 + o Sr ^ 2) := by
      refine (pow_le_pow_left₀ (show 0 ≤ osc U _ from diam_nonneg) hoscle 2).trans ?_
      rw [hOs]
      nlinarith [sq_nonneg (o Sb - o St), sq_nonneg (o Sb - o Sl), sq_nonneg (o Sb - o Sr),
        sq_nonneg (o St - o Sl), sq_nonneg (o St - o Sr), sq_nonneg (o Sl - o Sr)]
    have hos : ∀ S ≤ Sh k + Sv k, ENNReal.ofReal (o S ^ 2) = κ * S := fun S hS => by
      rw [ho]
      simp only
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin S hS)]
    refine (ENNReal.ofReal_le_ofReal hsq).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hos _ leb, hos _ let', hos _ lel,
      hos _ ler, ENNReal.ofReal_ofNat, hShk, hSvk]
    ring
  -- the sum
  set Eh := horizontalEnergy s (Ioo (lo 0) (hi 0)) (Ioo (lo 1) (hi 1)) V with hEh
  set Ev := verticalEnergy s (Ioo (lo 0) (hi 0)) (Ioo (lo 1) (hi 1)) V with hEv
  have hΛ0 : hi 0 - lo 0 ≤ Λ * (hi 1 - lo 1) := by
    rw [← div_le_iff₀ h1]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
  have hΛ1 : hi 1 - lo 1 ≤ Λ * (hi 0 - lo 0) := by
    rw [← div_le_iff₀ h0]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hEV : Eh + Ev ≤ ENNReal.ofReal C₁ * hsSeminormSq s (closedRect lo hi) U := by
    rw [← hsemi]
    exact hslice lo hi hlohi hΛ0 hΛ1 V hVc.aestronglyMeasurable
  have hSsum : ∑ k ∈ T, (Sh k + Sv k) ≤ 8 * (Eh + Ev) / ENNReal.ofReal a := by
    rw [Finset.sum_add_distrib, mul_add, ENNReal.add_div]
    exact add_le_add hH' hW'
  have htotal : ENNReal.ofReal
        (∑ k ∈ T, osc U (frontier (closedSquare (meshCentre a k + θ) (3 * a))) ^ 2) ≤
      ENNReal.ofReal (C * a ^ (2 * s - 2)) * hsNormSq s (closedRect lo hi) U := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine (mul_le_mul_right (mul_le_mul_right (hSsum.trans (ENNReal.div_le_div_right
      (mul_le_mul_right hEV _) _)) _) _).trans ?_
    have hle : hsSeminormSq s (closedRect lo hi) U ≤ hsNormSq s (closedRect lo hi) U :=
      le_add_self
    have e : 16 * (κ * (8 * (ENNReal.ofReal C₁ * hsSeminormSq s (closedRect lo hi) U) /
          ENNReal.ofReal a)) =
        ENNReal.ofReal (C * a ^ (2 * s - 2)) * hsSeminormSq s (closedRect lo hi) U := by
      have e1 : C * a ^ (2 * s - 2) = 16 * (C₂ * (3 * a) ^ (2 * s - 1) * (8 * C₁ / a)) := by
        have e2 : a ^ (2 * s - 1) = a ^ (2 * s - 2) * a := by
          rw [← Real.rpow_add_one ha.ne']; congr 1; ring
        rw [hC, Real.mul_rpow (by norm_num) ha.le, e2]
        field_simp
      have e3 : ENNReal.ofReal (8 * C₁ / a) = 8 * ENNReal.ofReal C₁ / ENNReal.ofReal a := by
        rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      have e4 : (0 : ℝ) ≤ (3 * a) ^ (2 * s - 1) := Real.rpow_nonneg (by positivity) _
      rw [e1, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (mul_nonneg hC₂.le e4),
        ENNReal.ofReal_ofNat, ← hκ, e3]
      simp only [div_eq_mul_inv]
      ring
    rw [e]
    exact mul_le_mul_right hle _
  have hfin : ENNReal.ofReal (C * a ^ (2 * s - 2)) * hsNormSq s (closedRect lo hi) U ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHs.2.ne
  have h2 := ENNReal.toReal_mono hfin htotal
  have hCa : 0 ≤ C * a ^ (2 * s - 2) := mul_nonneg (by positivity) (Real.rpow_nonneg ha.le _)
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hCa] at h2

end PlanarASD
