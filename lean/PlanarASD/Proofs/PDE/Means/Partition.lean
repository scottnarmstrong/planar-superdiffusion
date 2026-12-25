module

public import PlanarASD.Proofs.PDE.Means.Coords
public import PlanarASD.Defs.Cells
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The triadic partitions of a square in coordinates and the means on their cells (§5.3):
nesting, self-adjointness, contraction in `L²` and convergence. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

/-- The indices of the `9^j` squares of generation `j`. -/
abbrev Idx (j : ℕ) : Type := Fin 2 → Fin (3 ^ j)

/-- The square of generation `j` with index `k`, in coordinates. -/
def qcell (α β l : ℝ) (j : ℕ) (k : Idx j) : Set (ℝ × ℝ) :=
  box (α + l / 3 ^ j * (k 0 : ℕ)) (β + l / 3 ^ j * (k 1 : ℕ)) (l / 3 ^ j)

/-- The mean of `g` on each square of generation `j`. -/
noncomputable def cm (α β l : ℝ) (j : ℕ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑ k : Idx j, (qcell α β l j k).indicator (fun _ => ⨍ y in qcell α β l j k, g y) q

variable {α β l : ℝ} {j : ℕ}

lemma measurableSet_qcell (k : Idx j) : MeasurableSet (qcell α β l j k) := measurableSet_box _ _ _

lemma disjoint_Ioo_mul {a h : ℝ} (hh : 0 ≤ h) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Ioo (a + h * m) (a + h * m + h)) (Ioo (a + h * n) (a + h * n + h)) := by
  have key : ∀ m n : ℕ, m < n →
      Disjoint (Ioo (a + h * m) (a + h * m + h)) (Ioo (a + h * n) (a + h * n + h)) := by
    intro m n hlt
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have h2 : h * ((m : ℝ) + 1) ≤ h * n := mul_le_mul_of_nonneg_left h1 hh
    linarith [hx.2, hy.1]
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact key m n hlt
  · exact (key n m hlt).symm

lemma pairwise_disjoint_qcell (hl : 0 ≤ l) :
    Pairwise (Function.onFun Disjoint (qcell α β l j)) := by
  intro k k' hk
  have hh : 0 ≤ l / 3 ^ j := by positivity
  have : k 0 ≠ k' 0 ∨ k 1 ≠ k' 1 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hk (funext fun i => by fin_cases i <;> [exact hc.1; exact hc.2])
  rcases this with h | h
  · exact Disjoint.set_prod_left (disjoint_Ioo_mul hh (Fin.val_injective.ne h)) _ _
  · exact Disjoint.set_prod_right (disjoint_Ioo_mul hh (Fin.val_injective.ne h)) _ _

lemma Ioo_mul_subset {a l : ℝ} (hl : 0 ≤ l) (m : Fin (3 ^ j)) :
    Ioo (a + l / 3 ^ j * (m : ℕ)) (a + l / 3 ^ j * (m : ℕ) + l / 3 ^ j) ⊆ Ioo a (a + l) := by
  have hh : 0 ≤ l / 3 ^ j := by positivity
  have h1 : ((m : ℕ) : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast Nat.succ_le_of_lt m.2
  have h2 : l / 3 ^ j * (((m : ℕ) : ℝ) + 1) ≤ l / 3 ^ j * 3 ^ j :=
    mul_le_mul_of_nonneg_left h1 hh
  rw [div_mul_cancel₀ l (by positivity : (3 : ℝ) ^ j ≠ 0)] at h2
  have h3 : 0 ≤ l / 3 ^ j * ((m : ℕ) : ℝ) := by positivity
  exact Ioo_subset_Ioo (by linarith) (by linarith)

lemma qcell_subset (hl : 0 ≤ l) (k : Idx j) : qcell α β l j k ⊆ box α β l :=
  prod_mono (Ioo_mul_subset hl (k 0)) (Ioo_mul_subset hl (k 1))

lemma volume_qcell (k : Idx j) :
    volume (qcell α β l j k) =
      ENNReal.ofReal (l / 3 ^ j) * ENNReal.ofReal (l / 3 ^ j) := volume_box _ _ _

lemma measureReal_qcell (hl : 0 ≤ l) (k : Idx j) :
    volume.real (qcell α β l j k) = (l / 3 ^ j) ^ 2 := measureReal_box (by positivity)

lemma card_idx (j : ℕ) : Fintype.card (Idx j) = 9 ^ j := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma ae_eq_iUnion_qcell (hl : 0 ≤ l) :
    (⋃ k, qcell α β l j k : Set (ℝ × ℝ)) =ᵐ[volume] box α β l := by
  have hsub : (⋃ k, qcell α β l j k) ⊆ box α β l := iUnion_subset fun k => qcell_subset hl k
  have hm : MeasurableSet (⋃ k, qcell α β l j k) :=
    MeasurableSet.iUnion fun k => measurableSet_qcell k
  refine ae_eq_of_subset_of_measure_ge hsub (le_of_eq ?_) hm.nullMeasurableSet ?_
  · rw [measure_iUnion (pairwise_disjoint_qcell hl) fun k => measurableSet_qcell k, tsum_fintype]
    simp only [volume_qcell, volume_box, Finset.sum_const, Finset.card_univ, card_idx,
      nsmul_eq_mul]
    have h3 : (0 : ℝ) < 3 ^ j := by positivity
    have e : ENNReal.ofReal l =
        ENNReal.ofReal (l / 3 ^ j) * ENNReal.ofReal (3 ^ j) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ l h3.ne']
    have e3 : ENNReal.ofReal (3 ^ j) = 3 ^ j := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [e, e3, show ((9 ^ j : ℕ) : ℝ≥0∞) = 3 ^ j * 3 ^ j by
      push_cast
      rw [← mul_pow]
      norm_num]
    ring
  · rw [volume_box]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne

lemma setIntegral_box_eq_sum (hl : 0 ≤ l) (j : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (box α β l)) :
    ∫ q in box α β l, g q = ∑ k : Idx j, ∫ q in qcell α β l j k, g q := by
  rw [← setIntegral_congr_set (ae_eq_iUnion_qcell (j := j) hl),
    integral_iUnion_fintype (fun k => measurableSet_qcell k) (pairwise_disjoint_qcell hl)
      fun k => hg.mono_set (qcell_subset hl k)]

lemma cm_of_mem (hl : 0 ≤ l) (g : ℝ × ℝ → ℝ) {k : Idx j} {q : ℝ × ℝ}
    (hq : q ∈ qcell α β l j k) : cm α β l j g q = ⨍ y in qcell α β l j k, g y := by
  rw [cm, Finset.sum_eq_single k]
  · rw [indicator_of_mem hq]
  · intro k' _ hk
    exact indicator_of_notMem
      (fun h => (pairwise_disjoint_qcell hl hk).le_bot ⟨h, hq⟩) _
  · exact fun h => absurd (Finset.mem_univ k) h

lemma measurable_cm (g : ℝ × ℝ → ℝ) : Measurable (cm α β l j g) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_qcell k)

lemma memLp_cm (α β l : ℝ) (j : ℕ) (g : ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (r : ℝ≥0∞) : MemLp (cm α β l j g) r μ :=
  memLp_finsetSum _ fun k _ => (memLp_const _).indicator (measurableSet_qcell k)

/-- A function of the means, integrated over the square. -/
lemma setIntegral_comp_cm (hl : 0 ≤ l) (g : ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    (hF : IntegrableOn (fun q => F (cm α β l j g q)) (box α β l)) :
    ∫ q in box α β l, F (cm α β l j g q) =
      ∑ k : Idx j, (l / 3 ^ j) ^ 2 * F (⨍ y in qcell α β l j k, g y) := by
  rw [setIntegral_box_eq_sum hl j hF]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_congr_fun (measurableSet_qcell k)
    (g := fun _ => F (⨍ y in qcell α β l j k, g y))
    (fun q hq => by dsimp only; rw [cm_of_mem hl g hq]), setIntegral_const,
    measureReal_qcell hl, smul_eq_mul]

lemma setIntegral_cm_sq (hl : 0 ≤ l) (g : ℝ × ℝ → ℝ) :
    ∫ q in box α β l, cm α β l j g q ^ 2 =
      ∑ k : Idx j, (l / 3 ^ j) ^ 2 * (⨍ y in qcell α β l j k, g y) ^ 2 :=
  setIntegral_comp_cm hl g (fun t => t ^ 2) (memLp_cm α β l j g _ 2).integrable_sq

/-- Against a function which is constant on the squares, only the means of `g` count. -/
lemma setIntegral_mul_cm (hl : 0 < l) {f g : ℝ × ℝ → ℝ}
    (hf : ∀ k : Idx j, ∃ c, ∀ q ∈ qcell α β l j k, f q = c)
    (hfg : IntegrableOn (fun q => f q * g q) (box α β l))
    (hfc : IntegrableOn (fun q => f q * cm α β l j g q) (box α β l)) :
    ∫ q in box α β l, f q * g q = ∫ q in box α β l, f q * cm α β l j g q := by
  rw [setIntegral_box_eq_sum hl.le j hfg, setIntegral_box_eq_sum hl.le j hfc]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hf k
  have hv : (l / 3 ^ j) ^ 2 ≠ 0 := by positivity
  rw [setIntegral_congr_fun (measurableSet_qcell k) (g := fun q => c * g q)
      (fun q hq => by dsimp only; rw [hc q hq]),
    setIntegral_congr_fun (measurableSet_qcell k)
      (f := fun q => f q * cm α β l j g q) (g := fun _ => c * ⨍ y in qcell α β l j k, g y)
      (fun q hq => by dsimp only; rw [hc q hq, cm_of_mem hl.le g hq]),
    integral_const_mul, setIntegral_const, setAverage_eq, measureReal_qcell hl.le]
  simp only [smul_eq_mul]
  field_simp

/-- Jensen's inequality for a mean, in the form used here. -/
lemma sq_setIntegral_le {s : Set (ℝ × ℝ)} (hs : volume s ≠ ∞) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict s)) :
    (∫ q in s, g q) ^ 2 ≤ volume.real s * ∫ q in s, g q ^ 2 := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
  have hgi : Integrable g (volume.restrict s) := hg.integrable (by norm_num)
  have h2 : Integrable (fun q => g q ^ 2) (volume.restrict s) := hg.integrable_sq
  set c := volume.real s with hc
  set I := ∫ q in s, g q with hI
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real s) with h0 | h0
  · have : volume s = 0 := (measureReal_eq_zero_iff hs).1 h0.symm
    simp [hI, Measure.restrict_eq_zero.2 this, hc, ← h0]
  have key : 0 ≤ ∫ q in s, (c * g q - I) ^ 2 := integral_nonneg fun q => sq_nonneg _
  have e : ∫ q in s, (c * g q - I) ^ 2 = c * (c * (∫ q in s, g q ^ 2) - I ^ 2) := by
    have : (fun q => (c * g q - I) ^ 2) =
        fun q => c ^ 2 * g q ^ 2 - 2 * c * I * g q + I ^ 2 := by
      funext q
      ring
    have i1 : Integrable (fun q => c ^ 2 * g q ^ 2 - 2 * c * I * g q) (volume.restrict s) :=
      (h2.const_mul (c ^ 2)).sub (hgi.const_mul (2 * c * I))
    rw [this, integral_add i1 (integrable_const _),
      integral_sub (h2.const_mul (c ^ 2)) (hgi.const_mul (2 * c * I)), integral_const_mul,
      integral_const_mul, setIntegral_const, smul_eq_mul, ← hI, ← hc]
    ring
  rw [e] at key
  have := nonneg_of_mul_nonneg_right key (hc ▸ h0)
  linarith

/-- The means are a contraction in `L²`. -/
lemma setIntegral_cm_sq_le (hl : 0 < l) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (box α β l))) :
    ∫ q in box α β l, cm α β l j g q ^ 2 ≤ ∫ q in box α β l, g q ^ 2 := by
  rw [setIntegral_cm_sq hl.le, setIntegral_box_eq_sum hl.le j hg.integrable_sq]
  refine Finset.sum_le_sum fun k _ => ?_
  have hgk : MemLp g 2 (volume.restrict (qcell α β l j k)) :=
    hg.mono_measure (Measure.restrict_mono (qcell_subset hl.le k) le_rfl)
  have hv : 0 < (l / 3 ^ j) ^ 2 := by positivity
  have h := sq_setIntegral_le (s := qcell α β l j k) (by
    rw [volume_qcell]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne) hgk
  rw [measureReal_qcell hl.le] at h
  rw [setAverage_eq, measureReal_qcell hl.le, smul_eq_mul, mul_pow, ← mul_assoc,
    show (l / 3 ^ j) ^ 2 * ((l / 3 ^ j) ^ 2)⁻¹ ^ 2 = ((l / 3 ^ j) ^ 2)⁻¹ by field_simp]
  rw [inv_mul_le_iff₀ hv]
  exact h

/-! ### Nesting -/

/-- The index of generation `m + i` of the square `r` of generation `i` inside the square `K`. -/
def comb (m i : ℕ) : Idx m × Idx i ≃ Idx (m + i) :=
  (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin (3 ^ m)) (fun _ => Fin (3 ^ i))).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr (pow_add 3 m i).symm))

lemma comb_val (m i : ℕ) (K : Idx m) (r : Idx i) (d : Fin 2) :
    (comb m i (K, r) d : ℕ) = (r d : ℕ) + 3 ^ i * (K d : ℕ) := rfl

lemma qcell_comb (m i : ℕ) (K : Idx m) (r : Idx i) :
    qcell α β l (m + i) (comb m i (K, r)) =
      qcell (α + l / 3 ^ m * (K 0 : ℕ)) (β + l / 3 ^ m * (K 1 : ℕ)) (l / 3 ^ m) i r := by
  have hs : l / 3 ^ m / 3 ^ i = l / 3 ^ (m + i) := by rw [div_div, ← pow_add]
  have key : ∀ (a : ℝ) (d : Fin 2), a + l / 3 ^ (m + i) * ((comb m i (K, r) d : ℕ) : ℝ) =
      a + l / 3 ^ m * ((K d : ℕ) : ℝ) + l / 3 ^ (m + i) * ((r d : ℕ) : ℝ) := by
    intro a d
    rw [comb_val]
    push_cast
    rw [pow_add]
    field_simp
    ring
  simp only [qcell, hs, key]

lemma sum_comb (m i : ℕ) (F : Idx (m + i) → ℝ) :
    ∑ k, F k = ∑ K : Idx m, ∑ r : Idx i, F (comb m i (K, r)) := by
  rw [← Equiv.sum_comp (comb m i) F, Fintype.sum_prod_type]

/-- A square of generation `j + 1` lies in a square of generation `j`. -/
lemma exists_qcell_subset (hl : 0 ≤ l) (j : ℕ) (k : Idx (j + 1)) :
    ∃ K : Idx j, qcell α β l (j + 1) k ⊆ qcell α β l j K := by
  obtain ⟨⟨K, r⟩, rfl⟩ := (comb j 1).surjective k
  refine ⟨K, ?_⟩
  rw [qcell_comb]
  exact qcell_subset (by positivity) r

lemma cm_zero (hl : 0 < l) {q : ℝ × ℝ} (hq : q ∈ box α β l) (g : ℝ × ℝ → ℝ) :
    cm α β l 0 g q = ⨍ y in box α β l, g y := by
  have e : qcell α β l 0 (fun _ => 0) = box α β l := by
    simp [qcell]
  rw [cm_of_mem hl.le g (k := fun _ => 0) (by rw [e]; exact hq), e]

/-! ### Convergence -/

lemma cm_sub {g₁ g₂ : ℝ × ℝ → ℝ} (hl : 0 ≤ l) (h1 : IntegrableOn g₁ (box α β l))
    (h2 : IntegrableOn g₂ (box α β l)) (q : ℝ × ℝ) :
    cm α β l j (g₁ - g₂) q = cm α β l j g₁ q - cm α β l j g₂ q := by
  unfold cm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ⨍ y in qcell α β l j k, (g₁ - g₂) y =
      (⨍ y in qcell α β l j k, g₁ y) - ⨍ y in qcell α β l j k, g₂ y := by
    simp only [setAverage_eq, Pi.sub_apply]
    rw [integral_sub (h1.mono_set (qcell_subset hl k)) (h2.mono_set (qcell_subset hl k)),
      smul_sub]
  rw [this]
  exact congrFun (indicator_sub' (qcell α β l j k) (fun _ => ⨍ y in qcell α β l j k, g₁ y)
    fun _ => ⨍ y in qcell α β l j k, g₂ y) q

/-- On a square of generation `j` the mean of `H` differs from `H` by at most its oscillation. -/
lemma abs_setAverage_sub_le (hl : 0 < l) {H : ℝ × ℝ → ℝ} {k : Idx j}
    (hH : IntegrableOn H (qcell α β l j k)) {ε : ℝ} {q : ℝ × ℝ}
    (hosc : ∀ x ∈ qcell α β l j k, |H x - H q| ≤ ε) :
    |(⨍ y in qcell α β l j k, H y) - H q| ≤ ε := by
  have hv : 0 < (l / 3 ^ j) ^ 2 := by positivity
  have hfin : volume (qcell α β l j k) < ∞ := by
    rw [volume_qcell]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (qcell α β l j k)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have e : (⨍ y in qcell α β l j k, H y) - H q =
      ((l / 3 ^ j) ^ 2)⁻¹ * ∫ y in qcell α β l j k, (H y - H q) := by
    rw [integral_sub hH (integrable_const _), setIntegral_const, setAverage_eq,
      measureReal_qcell hl.le]
    simp only [smul_eq_mul]
    field_simp
  have hb : |∫ y in qcell α β l j k, (H y - H q)| ≤ ε * (l / 3 ^ j) ^ 2 := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun y => H y - H q) hfin
      (C := ε) (fun x hx => by simpa using hosc x hx)
    rwa [Real.norm_eq_abs, measureReal_qcell hl.le] at this
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hv), inv_mul_le_iff₀ hv, mul_comm ((l / 3 ^ j) ^ 2)]
  exact hb

/-- The `L²` norm on the square. -/
noncomputable def nrm (α β l : ℝ) (g : ℝ × ℝ → ℝ) : ℝ := √(∫ q in box α β l, g q ^ 2)

lemma nrm_nonneg (g : ℝ × ℝ → ℝ) : 0 ≤ nrm α β l g := Real.sqrt_nonneg _

lemma nrm_eq_toReal {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (box α β l))) :
    nrm α β l g = (eLpNorm g 2 (volume.restrict (box α β l))).toReal := by
  rw [nrm, hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  norm_num

lemma nrm_add_le {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (box α β l)))
    (hg : MemLp g 2 (volume.restrict (box α β l))) :
    nrm α β l (f + g) ≤ nrm α β l f + nrm α β l g := by
  rw [nrm_eq_toReal hf, nrm_eq_toReal hg, nrm_eq_toReal (hf.add hg),
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

lemma nrm_neg (f : ℝ × ℝ → ℝ) : nrm α β l (-f) = nrm α β l f := by
  simp [nrm]

lemma nrm_sub_comm (f g : ℝ × ℝ → ℝ) : nrm α β l (f - g) = nrm α β l (g - f) := by
  rw [← neg_sub, nrm_neg]

lemma nrm_cm_le (hl : 0 < l) {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (box α β l))) :
    nrm α β l (cm α β l j g) ≤ nrm α β l g :=
  Real.sqrt_le_sqrt (setIntegral_cm_sq_le hl hg)

/-- The means converge in `L²`. -/
theorem tendsto_nrm_cm_sub (hl : 0 < l) {u : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (box α β l))) :
    Tendsto (fun j => nrm α β l (cm α β l j u - u)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set μ := volume.restrict (box α β l) with hμ
  set δ : ℝ := ε / (4 * (l + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨g, hgc, hgu, hgcont, hg2⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ε := ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hsub : nrm α β l (u - g) ≤ ε / 4 := by
    rw [nrm_eq_toReal (hu.sub hg2)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgu
  have huc := hgc.uniformContinuous_of_continuous hgcont
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1 huc δ hδ0
  have h13 : Tendsto (fun j : ℕ => l / 3 ^ j) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul l
    rw [mul_zero] at this
    exact this.congr fun j => by rw [inv_pow, div_eq_mul_inv]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h13.eventually (gt_mem_nhds hη))
  refine ⟨N, fun j hj => ?_⟩
  have hgi : IntegrableOn g (box α β l) := hg2.integrable (by norm_num)
  have hui : IntegrableOn u (box α β l) := hu.integrable (by norm_num)
  have hclose : ∀ᵐ q ∂μ, (cm α β l j g q - g q) ^ 2 ≤ δ ^ 2 := by
    have hcover : ∀ᵐ q ∂μ, q ∈ ⋃ k : Idx j, qcell α β l j k := by
      have h1 : ∀ᵐ q ∂μ, q ∈ box α β l := ae_restrict_mem (measurableSet_box _ _ _)
      have h2 : ∀ᵐ q ∂μ, (q ∈ (⋃ k, qcell α β l j k)) = (q ∈ box α β l) :=
        ae_restrict_of_ae (ae_eq_iUnion_qcell (j := j) hl.le)
      filter_upwards [h1, h2] with q hq hq'
      rw [hq']
      exact hq
    filter_upwards [hcover] with q hq
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    rw [cm_of_mem hl.le g hk]
    refine sq_le_sq' ?_ ?_
    all_goals
      have := abs_setAverage_sub_le (H := g) hl (hgi.mono_set (qcell_subset hl.le k))
        (ε := δ) (q := q) (fun x hx => by
          rw [← Real.dist_eq]
          refine (hηg ?_).le
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          have hh := hN j hj
          have a1 : |x.1 - q.1| < l / 3 ^ j := by
            rw [abs_lt]
            constructor <;> linarith [hx.1.1, hx.1.2, hk.1.1, hk.1.2]
          have a2 : |x.2 - q.2| < l / 3 ^ j := by
            rw [abs_lt]
            constructor <;> linarith [hx.2.1, hx.2.2, hk.2.1, hk.2.2]
          exact ⟨a1.trans hh, a2.trans hh⟩)
      rw [abs_le] at this
    · exact this.1
    · exact this.2
  have hmid : nrm α β l (cm α β l j g - g) ≤ ε / 4 := by
    have h1 : ∫ q in box α β l, (cm α β l j g - g) q ^ 2 ≤ (l * δ) ^ 2 := by
      have := integral_mono_ae (μ := μ) (f := fun q => (cm α β l j g - g) q ^ 2)
        (g := fun _ => δ ^ 2) ((memLp_cm α β l j g μ 2).sub hg2).integrable_sq
        (integrable_const _) hclose
      rw [setIntegral_const, measureReal_box hl.le, smul_eq_mul] at this
      rw [mul_pow]
      exact this
    calc nrm α β l (cm α β l j g - g) ≤ √((l * δ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = l * δ := Real.sqrt_sq (by positivity)
      _ ≤ ε / 4 := by
        rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hfirst : nrm α β l (cm α β l j u - cm α β l j g) ≤ ε / 4 := by
    have : cm α β l j u - cm α β l j g = cm α β l j (u - g) := by
      funext q
      rw [Pi.sub_apply, cm_sub hl.le hui hgi]
    rw [this]
    exact (nrm_cm_le hl (hu.sub hg2)).trans hsub
  have hsplit : cm α β l j u - u =
      (cm α β l j u - cm α β l j g) + ((cm α β l j g - g) + (g - u)) := by
    abel
  have m1 : MemLp (cm α β l j u - cm α β l j g) 2 μ :=
    (memLp_cm α β l j u μ 2).sub (memLp_cm α β l j g μ 2)
  have m2 : MemLp (cm α β l j g - g) 2 μ := (memLp_cm α β l j g μ 2).sub hg2
  have m3 : MemLp (g - u) 2 μ := hg2.sub hu
  have h3 : nrm α β l (g - u) ≤ ε / 4 := by rwa [nrm_sub_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nrm_nonneg _), hsplit]
  have h4 := nrm_add_le m1 (m2.add m3)
  have h5 := nrm_add_le m2 m3
  linarith

/-! ### The link with `PlanarASD.cellMean` -/

lemma preimage_cell (z : Plane) (k : Idx j) :
    pt ⁻¹' cell z l j k = qcell (z 0 - l / 2) (z 1 - l / 2) l j k := by
  have key : ∀ i : Fin 2, subCentre z l (3 ^ j) k i - l / 3 ^ j / 2 =
      z i - l / 2 + l / 3 ^ j * ((k i : ℕ) : ℝ) := by
    intro i
    simp only [subCentre]
    push_cast
    ring
  rw [cell, preimage_openSquare, qcell, key 0, key 1]

lemma setAverage_cell (z : Plane) (k : Idx j) (g : Plane → ℝ) :
    ⨍ y in cell z l j k, g y = ⨍ q in qcell (z 0 - l / 2) (z 1 - l / 2) l j k, g (pt q) := by
  have hv : volume.real (cell z l j k) =
      volume.real (qcell (z 0 - l / 2) (z 1 - l / 2) l j k) := by
    rw [← preimage_cell z k, Measure.real, Measure.real,
      measurePreserving_pt.measure_preimage
        (s := cell z l j k) (isOpen_openSquare _ _).measurableSet.nullMeasurableSet]
  rw [setAverage_eq, setAverage_eq, hv, cell, setIntegral_openSquare, ← preimage_openSquare,
    ← cell, preimage_cell]

/-- The means of `PlanarASD.cellMean` are the means in coordinates. -/
lemma cellMean_pt (z : Plane) (j : ℕ) (g : Plane → ℝ) (q : ℝ × ℝ) :
    cellMean z l j g (pt q) =
      cm (z 0 - l / 2) (z 1 - l / 2) l j (fun q => g (pt q)) q := by
  unfold cellMean cm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setAverage_cell, ← preimage_cell z k]
  rfl

end PlanarASD.Means

end
