module

public import PlanarASD.Proofs.PDE.Means.LinesToSquare
public import PlanarASD.Statements.Contours.Lines

/-! Lemma 9.3 (i) (`LineSlices.Stmt`): the energies of a function on the
horizontal and vertical lines of a rectangle are bounded by its seminorm in `H^s` of the rectangle.
Two points of a horizontal line at distance `τ` are compared through the points of a rectangle of
width `τ` and height `τ / (2 L)` above or below the segment between them. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Means

/-- The tail of a power on the line. -/
lemma lintegral_far {r p : ℝ} (hr : 0 < r) (hp : 1 < p) (x : ℝ) :
    ∫⁻ x', {x' : ℝ | r ≤ |x - x'|}.indicator (fun x' => ENNReal.ofReal (|x - x'| ^ (-p))) x' ≤
      ENNReal.ofReal (2 * r ^ (1 - p) / (p - 1)) := by
  set φ : ℝ → ℝ≥0∞ := {t : ℝ | r ≤ |t|}.indicator (fun t => ENNReal.ofReal (|t| ^ (-p))) with hφ
  have h1 : ∫⁻ x', {x' : ℝ | r ≤ |x - x'|}.indicator
      (fun x' => ENNReal.ofReal (|x - x'| ^ (-p))) x' = ∫⁻ t, φ t := by
    rw [← lintegral_sub_left_eq_self φ x]
    rfl
  have hI : ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-p)) =
      ENNReal.ofReal (r ^ (1 - p) / (p - 1)) := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hr
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [integral_Ioi_rpow_of_lt (by linarith) hr, show -p + 1 = 1 - p by ring]
      have : 1 - p ≠ 0 := by linarith
      have : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hr.trans ht).le _
  have h2 : ∫⁻ t in Ici r, φ t = ENNReal.ofReal (r ^ (1 - p) / (p - 1)) := by
    rw [← hI, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : 0 < t := hr.trans ht
    have hm : t ∈ {t : ℝ | r ≤ |t|} := by
      change r ≤ |t|
      rw [abs_of_pos h0]
      exact ht.le
    rw [hφ, indicator_of_mem hm, abs_of_pos h0]
  have h3 : ∫⁻ t in Iic (-r), φ t = ENNReal.ofReal (r ^ (1 - p) / (p - 1)) := by
    rw [← h2]
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ici r = Iic (-r) := by
      ext t
      simp only [mem_preimage, mem_Ici, mem_Iic]
      exact le_neg
    rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb hemb φ (Ici r)]
    refine lintegral_congr fun t => ?_
    simp only [hφ, indicator, mem_ofPred_eq, abs_neg]
  have h4 : ∫⁻ t, φ t ≤ (∫⁻ t in Iic (-r), φ t) + ∫⁻ t in Ici r, φ t := by
    refine le_trans (le_of_eq ?_) (lintegral_union_le φ (Iic (-r)) (Ici r))
    refine (setLIntegral_eq_of_support_subset fun t ht => ?_).symm
    have hm : r ≤ |t| := by
      by_contra h
      exact ht (indicator_of_notMem (show t ∉ {t : ℝ | r ≤ |t|} from h) _)
    rcases le_abs.1 hm with h | h
    · exact Or.inr h
    · exact Or.inl (le_neg.1 h)
  rw [h1]
  refine h4.trans (le_of_eq ?_)
  have h0 : 0 ≤ r ^ (1 - p) / (p - 1) := div_nonneg (Real.rpow_nonneg hr.le _) (by linarith)
  rw [h2, h3, ← ENNReal.ofReal_add h0 h0]
  congr 1
  ring

/-- The rectangle of width `|x - x'|` and height `|x - x'| / (2 L)` which is attached to the segment
from `(x, y)` to `(x', y)`, above it if `y ≤ c` and below it otherwise. -/
def side (L c x x' y : ℝ) : Set (ℝ × ℝ) :=
  Ioo (min x x') (max x x') ×ˢ
    (if y ≤ c then Ioo y (y + |x - x'| / (2 * L)) else Ioo (y - |x - x'| / (2 * L)) y)

lemma side_comm (L c x x' y : ℝ) : side L c x x' y = side L c x' x y := by
  rw [side, side, min_comm, max_comm, abs_sub_comm]

/-- The weight of the point `ξ` for the pair `(x, y)`, `(x', y)`. -/
noncomputable def wt (s L c x x' y : ℝ) (ξ : ℝ × ℝ) : ℝ≥0∞ :=
  (side L c x x' y).indicator (fun _ => ENNReal.ofReal (4 * L * |x - x'| ^ (-(3 + 2 * s)))) ξ

lemma wt_comm (s L c x x' y : ℝ) (ξ : ℝ × ℝ) : wt s L c x x' y ξ = wt s L c x' x y ξ := by
  rw [wt, wt, side_comm, abs_sub_comm]

lemma measurable_wt {X : Type*} [MeasurableSpace X] (s L c : ℝ) {x x' y : X → ℝ}
    {ξ : X → ℝ × ℝ} (hx : Measurable x) (hx' : Measurable x') (hy : Measurable y)
    (hξ : Measurable ξ) : Measurable fun w => wt s L c (x w) (x' w) (y w) (ξ w) := by
  classical
  have hτ : Measurable fun w => |x w - x' w| := continuous_abs.measurable.comp (hx.sub hx')
  have hS : MeasurableSet {w | ξ w ∈ side L c (x w) (x' w) (y w)} := by
    have e : {w | ξ w ∈ side L c (x w) (x' w) (y w)} =
        ({w | min (x w) (x' w) < (ξ w).1} ∩ {w | (ξ w).1 < max (x w) (x' w)}) ∩
          (({w | y w ≤ c} ∩ ({w | y w < (ξ w).2} ∩
              {w | (ξ w).2 < y w + |x w - x' w| / (2 * L)})) ∪
            ({w | y w ≤ c}ᶜ ∩ ({w | y w - |x w - x' w| / (2 * L) < (ξ w).2} ∩
              {w | (ξ w).2 < y w}))) := by
      ext w
      by_cases h : y w ≤ c
      · simp [side, mem_prod, h]
      · simp [side, mem_prod, h]
    rw [e]
    refine ((measurableSet_lt (hx.min hx') hξ.fst).inter
      (measurableSet_lt hξ.fst (hx.max hx'))).inter (MeasurableSet.union ?_ ?_)
    · exact (measurableSet_le hy measurable_const).inter
        ((measurableSet_lt hy hξ.snd).inter
          (measurableSet_lt hξ.snd (hy.add (hτ.div_const _))))
    · exact (measurableSet_le hy measurable_const).compl.inter
        ((measurableSet_lt (hy.sub (hτ.div_const _)) hξ.snd).inter
          (measurableSet_lt hξ.snd hy))
  have e : (fun w => wt s L c (x w) (x' w) (y w) (ξ w)) =
      {w | ξ w ∈ side L c (x w) (x' w) (y w)}.indicator
        (fun w => ENNReal.ofReal (4 * L * |x w - x' w| ^ (-(3 + 2 * s)))) := by
    funext w
    simp only [wt, indicator_apply, mem_ofPred_eq]
  rw [e]
  exact (ENNReal.measurable_ofReal.comp ((hτ.pow_const _).const_mul _)).indicator hS

section

variable {s L α β W H : ℝ}

/-- The increment on a line is bounded by the increments towards the points of the rectangle. -/
lemma line_increment_le (hL : 1 ≤ L) (hWH : W ≤ L * H) (f : ℝ × ℝ → ℝ)
    {x x' y : ℝ} (hx : x ∈ Ioo α (α + W)) (hx' : x' ∈ Ioo α (α + W)) (hy : y ∈ Ioo β (β + H))
    (hne : x ≠ x') :
    ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ≤
      ∫⁻ ξ in Ioo α (α + W) ×ˢ Ioo β (β + H),
        wt s L (β + H / 2) x x' y ξ *
          (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2)) := by
  set τ := |x - x'| with hτ
  have τ0 : 0 < τ := abs_pos.2 (sub_ne_zero.2 hne)
  have L0 : 0 < L := by linarith
  set c := β + H / 2 with hc
  set h := τ / (2 * L) with hh
  have h0 : 0 < h := div_pos τ0 (by positivity)
  have hτW : τ ≤ W := by
    rw [hτ, abs_le]
    constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hhH : h ≤ H / 2 := by
    rw [hh, div_le_iff₀ (by positivity)]
    nlinarith
  set R := side L c x x' y with hR
  have hRm : MeasurableSet R := by
    rw [hR, side]
    split <;> exact measurableSet_Ioo.prod measurableSet_Ioo
  have hRbox : R ⊆ Ioo α (α + W) ×ˢ Ioo β (β + H) := by
    rw [hR, side]
    refine Set.prod_mono (Ioo_subset_Ioo (le_min hx.1.le hx'.1.le) (max_le hx.2.le hx'.2.le)) ?_
    rw [← hτ, ← hh]
    split
    · rename_i hyc
      exact Ioo_subset_Ioo hy.1.le (by linarith)
    · rename_i hyc
      exact Ioo_subset_Ioo (by linarith) hy.2.le
  have hvol : volume R = ENNReal.ofReal (τ * h) := by
    have hmm : max x x' - min x x' = τ := by rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [hR, side, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, hmm, ← hτ, ← hh,
      ENNReal.ofReal_mul τ0.le]
    congr 1
    split <;> rw [Real.volume_Ioo] <;> congr 1 <;> ring
  set Δ := f (x, y) - f (x', y) with hΔ
  have hpt : ∀ ξ, ENNReal.ofReal (Δ ^ 2 / 2) ≤
      ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2) := by
    intro ξ
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hΔ]
    nlinarith [sq_nonneg ((f (x, y) - f ξ) + (f (x', y) - f ξ))]
  have e1 : ∫⁻ ξ in Ioo α (α + W) ×ˢ Ioo β (β + H),
        wt s L c x x' y ξ *
          (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2)) =
      ENNReal.ofReal (4 * L * τ ^ (-(3 + 2 * s))) * ∫⁻ ξ in R,
        (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2)) := by
    have e : ∀ ξ, wt s L c x x' y ξ *
        (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2)) =
        R.indicator (fun ξ => ENNReal.ofReal (4 * L * τ ^ (-(3 + 2 * s))) *
          (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2))) ξ := by
      intro ξ
      unfold wt
      rw [← hR, ← hτ]
      by_cases h : ξ ∈ R
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    simp only [e]
    rw [lintegral_indicator hRm, Measure.restrict_restrict_of_subset hRbox,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [e1]
  have low : ENNReal.ofReal (Δ ^ 2 / 2) * ENNReal.ofReal (τ * h) ≤ ∫⁻ ξ in R,
      (ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) + ENNReal.ofReal ((f (x', y) - f ξ) ^ 2)) := by
    rw [← hvol, ← setLIntegral_const]
    exact lintegral_mono hpt
  refine le_trans (le_of_eq ?_) (mul_le_mul_right low _)
  have p0 : 0 ≤ 4 * L * τ ^ (-(3 + 2 * s)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg τ0.le _)
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by norm_num)), ← ENNReal.ofReal_mul p0]
  congr 1
  have ep : τ ^ (-(3 + 2 * s)) * τ ^ 2 = (τ ^ (1 + 2 * s))⁻¹ := by
    rw [← Real.rpow_natCast τ 2, ← Real.rpow_add τ0, ← Real.rpow_neg τ0.le]
    congr 1
    push_cast
    ring
  rw [sq_abs, div_eq_mul_inv, ← ep, hh]
  field_simp
  ring

/-- The integral of the weight in the second point. -/
lemma lintegral_wt_le (hs : 0 < s) (hs1 : s < 1) (hL : 1 ≤ L) (c x y : ℝ) {ξ : ℝ × ℝ}
    (hD : 0 < (x - ξ.1) ^ 2 + (y - ξ.2) ^ 2) (I : Set ℝ) :
    ∫⁻ x' in I, wt s L c x x' y ξ ≤
      ENNReal.ofReal (64 * L / ((x - ξ.1) ^ 2 + (y - ξ.2) ^ 2) ^ (1 + s)) := by
  set D := (x - ξ.1) ^ 2 + (y - ξ.2) ^ 2 with hDd
  set r := √D / 2 with hr
  have L0 : 0 < L := by linarith
  have r0 : 0 < r := div_pos (Real.sqrt_pos.2 hD) (by norm_num)
  have hb : ∀ x', wt s L c x x' y ξ ≤ ENNReal.ofReal (4 * L) *
      {x' : ℝ | r ≤ |x - x'|}.indicator
        (fun x' => ENNReal.ofReal (|x - x'| ^ (-(3 + 2 * s)))) x' := by
    intro x'
    unfold wt
    by_cases h : ξ ∈ side L c x x' y
    · have hr' : r ≤ |x - x'| := by
        set τ := |x - x'| with hτ
        have τ0 : 0 ≤ τ := abs_nonneg _
        rw [side] at h
        have h1 : |x - ξ.1| ≤ τ := by
          have hmm : max x x' - min x x' = τ := by rw [max_sub_min_eq_abs, abs_sub_comm]
          have a := h.1.1
          have b := h.1.2
          have c1 := min_le_left x x'
          have c2 := le_max_left x x'
          rw [abs_le]
          constructor <;> linarith
        have h2 : |y - ξ.2| ≤ τ / 2 := by
          have hhτ : τ / (2 * L) ≤ τ / 2 :=
            div_le_div_of_nonneg_left τ0 (by norm_num) (by linarith)
          have h22 := h.2
          rw [← hτ] at h22
          rw [abs_le]
          split at h22 <;> constructor <;> linarith [h22.1, h22.2]
        have h3 : D ≤ (2 * τ) ^ 2 := by
          have a := pow_le_pow_left₀ (abs_nonneg _) h1 2
          have b := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs] at a b
          rw [hDd]
          nlinarith
        have h4 : √D ≤ 2 * τ := (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
        rw [hr]
        linarith
      rw [indicator_of_mem h, indicator_of_mem (show x' ∈ {x' : ℝ | r ≤ |x - x'|} from hr'),
        ← ENNReal.ofReal_mul (by positivity)]
    · rw [indicator_of_notMem h]
      exact zero_le
  refine (setLIntegral_le_lintegral I _).trans ((lintegral_mono hb).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_far r0 (by linarith : (1 : ℝ) < 3 + 2 * s) x) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : r ^ (1 - (3 + 2 * s)) = 2 ^ (2 + 2 * s) / D ^ (1 + s) := by
    rw [show 1 - (3 + 2 * s) = -(2 + 2 * s) by ring, Real.rpow_neg r0.le, hr,
      Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), inv_div, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hD.le, show 1 / 2 * (2 + 2 * s) = 1 + s by ring]
  have h16 : (2 : ℝ) ^ (2 + 2 * s) ≤ 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : 2 + 2 * s ≤ 4)).trans (le_of_eq ?_)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hDp : 0 < D ^ (1 + s) := Real.rpow_pos_of_pos hD _
  rw [e1, show 3 + 2 * s - 1 = 2 + 2 * s by ring]
  have h2 : (4 : ℝ) * L * (2 * (2 ^ (2 + 2 * s) / D ^ (1 + s)) / (2 + 2 * s)) =
      (8 * L * 2 ^ (2 + 2 * s) / (2 + 2 * s)) / D ^ (1 + s) := by ring
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ hDp.le
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ 8 * L),
    mul_nonneg L0.le hs.le]

/-- The energy on the horizontal lines of a rectangle. -/
lemma lines_le_plane (hs : 0 < s) (hs1 : s < 1) (hL : 1 ≤ L) (hWH : W ≤ L * H) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ y in Ioo β (β + H), ∫⁻ x in Ioo α (α + W), ∫⁻ x' in Ioo α (α + W),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ≤
      ENNReal.ofReal (128 * L) *
        ∫⁻ p in Ioo α (α + W) ×ˢ Ioo β (β + H), ∫⁻ ξ in Ioo α (α + W) ×ˢ Ioo β (β + H),
          ENNReal.ofReal ((f p - f ξ) ^ 2 / ((p.1 - ξ.1) ^ 2 + (p.2 - ξ.2) ^ 2) ^ (1 + s)) := by
  set I := Ioo α (α + W) with hI
  set J := Ioo β (β + H) with hJ
  set c := β + H / 2 with hc
  set μ := volume.restrict I with hμ
  set ν := volume.restrict J with hν
  set Q := volume.restrict (I ×ˢ J) with hQ
  set F : ℝ → ℝ → ℝ × ℝ → ℝ≥0∞ := fun x y ξ => ENNReal.ofReal ((f (x, y) - f ξ) ^ 2) with hF
  have hFm : ∀ {X : Type} [MeasurableSpace X] (x y : X → ℝ) (ξ : X → ℝ × ℝ), Measurable x →
      Measurable y → Measurable ξ → Measurable fun w => F (x w) (y w) (ξ w) := by
    intro X _ x y ξ hx hy hξ
    exact ENNReal.measurable_ofReal.comp
      (((hf.comp (hx.prodMk hy)).sub (hf.comp hξ)).pow_const 2)
  -- the integrals in `ξ` of the two terms
  set T₁ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun y x x' => ∫⁻ ξ, wt s L c x x' y ξ * F x y ξ ∂Q with hT₁
  set T₂ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun y x x' => ∫⁻ ξ, wt s L c x x' y ξ * F x' y ξ ∂Q with hT₂
  have hT1m : Measurable fun w : (ℝ × ℝ) × ℝ => T₁ w.1.1 w.1.2 w.2 := by
    refine Measurable.lintegral_prod_right'
      (f := fun z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        wt s L c z.1.1.2 z.1.2 z.1.1.1 z.2 * F z.1.1.2 z.1.1.1 z.2) ?_
    exact (measurable_wt s L c (by fun_prop) (by fun_prop) (by fun_prop) measurable_snd).mul
      (hFm _ _ _ (by fun_prop) (by fun_prop) measurable_snd)
  have hT2m : Measurable fun w : (ℝ × ℝ) × ℝ => T₂ w.1.1 w.1.2 w.2 := by
    refine Measurable.lintegral_prod_right'
      (f := fun z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        wt s L c z.1.1.2 z.1.2 z.1.1.1 z.2 * F z.1.2 z.1.1.1 z.2) ?_
    exact (measurable_wt s L c (by fun_prop) (by fun_prop) (by fun_prop) measurable_snd).mul
      (hFm _ _ _ (by fun_prop) (by fun_prop) measurable_snd)
  have s1 : ∫⁻ y, ∫⁻ x, ∫⁻ x', ENNReal.ofReal
        (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ∂μ ∂μ ∂ν ≤
      ∫⁻ y, ∫⁻ x, ∫⁻ x', (T₁ y x x' + T₂ y x x') ∂μ ∂μ ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume x)]
      with x' hx' hne
    refine (line_increment_le hL hWH f hx hx' hy (Ne.symm hne)).trans (le_of_eq ?_)
    rw [← hI, ← hJ, ← hQ, hT₁, hT₂]
    dsimp only
    rw [← lintegral_add_left]
    · simp only [mul_add, hF, hc]
    · exact (measurable_wt s L c measurable_const measurable_const measurable_const
        measurable_id).mul (hFm _ _ _ measurable_const measurable_const measurable_id)
  have s2 : ∀ y, ∫⁻ x, ∫⁻ x', (T₁ y x x' + T₂ y x x') ∂μ ∂μ = 2 * ∫⁻ x, ∫⁻ x', T₁ y x x' ∂μ ∂μ := by
    intro y
    have m1 : Measurable fun w : ℝ × ℝ => T₁ y w.1 w.2 :=
      hT1m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have m2 : Measurable fun w : ℝ × ℝ => T₂ y w.1 w.2 :=
      hT2m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have e1 : ∫⁻ x, ∫⁻ x', (T₁ y x x' + T₂ y x x') ∂μ ∂μ =
        (∫⁻ x, ∫⁻ x', T₁ y x x' ∂μ ∂μ) + ∫⁻ x, ∫⁻ x', T₂ y x x' ∂μ ∂μ := by
      rw [← lintegral_add_left (m1.lintegral_prod_right' (ν := μ))]
      refine lintegral_congr fun x => ?_
      exact lintegral_add_left (m1.comp (measurable_prodMk_left (x := x))) _
    have e2 : ∫⁻ x, ∫⁻ x', T₂ y x x' ∂μ ∂μ = ∫⁻ x, ∫⁻ x', T₁ y x x' ∂μ ∂μ := by
      rw [lintegral_lintegral_swap (f := fun x x' => T₂ y x x') m2.aemeasurable]
      refine lintegral_congr fun x => lintegral_congr fun x' => ?_
      simp only [hT₁, hT₂, wt_comm s L c x' x]
    rw [e1, e2, two_mul]
  have s3 : ∀ y x, ∫⁻ x', T₁ y x x' ∂μ ≤ ∫⁻ ξ, ENNReal.ofReal (64 * L * ((f (x, y) - f ξ) ^ 2 /
      ((x - ξ.1) ^ 2 + (y - ξ.2) ^ 2) ^ (1 + s))) ∂Q := by
    intro y x
    have m : Measurable fun w : ℝ × (ℝ × ℝ) => wt s L c x w.1 y w.2 * F x y w.2 :=
      (measurable_wt s L c measurable_const measurable_fst measurable_const measurable_snd).mul
        (hFm _ _ _ measurable_const measurable_const measurable_snd)
    rw [hT₁]
    dsimp only
    rw [lintegral_lintegral_swap (f := fun x' ξ => wt s L c x x' y ξ * F x y ξ) m.aemeasurable]
    refine lintegral_mono fun ξ => ?_
    have mw : Measurable fun x' => wt s L c x x' y ξ :=
      measurable_wt s L c measurable_const measurable_id measurable_const measurable_const
    rw [lintegral_mul_const _ mw]
    rcases (add_nonneg (sq_nonneg (x - ξ.1)) (sq_nonneg (y - ξ.2))).lt_or_eq with hD | hD
    · refine (mul_le_mul_left (lintegral_wt_le hs hs1 hL c x y hD I) _).trans (le_of_eq ?_)
      have hDp := Real.rpow_pos_of_pos hD (1 + s)
      rw [hF]
      dsimp only
      rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hDp.le)]
      congr 1
      ring
    · have h1 : x - ξ.1 = 0 := by
        have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hD.symm
        exact pow_eq_zero_iff two_ne_zero |>.1 this.1
      have h2 : y - ξ.2 = 0 := by
        have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hD.symm
        exact pow_eq_zero_iff two_ne_zero |>.1 this.2
      have h3 : (x, y) = ξ := Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
      simp [hF, h3]
  refine s1.trans ?_
  have m3 : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal
      ((f z.1 - f z.2) ^ 2 / ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2) ^ (1 + s)) := by
    fun_prop
  have m4 := m3.lintegral_prod_right' (ν := Q)
  have hbox : Q = μ.prod ν := by
    rw [hQ, hμ, hν, Measure.volume_eq_prod, Measure.prod_restrict]
  have s4 : ∀ y x, ∫⁻ x', T₁ y x x' ∂μ ≤ ENNReal.ofReal (64 * L) * ∫⁻ ξ, ENNReal.ofReal
      ((f (x, y) - f ξ) ^ 2 / ((x - ξ.1) ^ 2 + (y - ξ.2) ^ 2) ^ (1 + s)) ∂Q := by
    intro y x
    refine (s3 y x).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ => ?_
    exact ENNReal.ofReal_mul (by linarith)
  have s5 : ∫⁻ y, ∫⁻ x, ∫⁻ x', (T₁ y x x' + T₂ y x x') ∂μ ∂μ ∂ν ≤
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (128 * L) * ∫⁻ ξ, ENNReal.ofReal
        ((f (x, y) - f ξ) ^ 2 / ((x - ξ.1) ^ 2 + (y - ξ.2) ^ 2) ^ (1 + s)) ∂Q ∂μ ∂ν := by
    refine lintegral_mono fun y => ?_
    rw [s2 y, ← lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ∞)]
    refine lintegral_mono fun x => ?_
    refine (mul_le_mul_right (s4 y x) 2).trans (le_of_eq ?_)
    rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), show 2 * (64 * L) = 128 * L by ring]
  refine s5.trans (le_of_eq ?_)
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  conv_rhs => rw [hbox]
  rw [lintegral_prod_symm _ (hbox ▸ m4.aemeasurable)]
  refine lintegral_congr fun y => lintegral_congr fun x => ?_
  rw [hbox]

end

end PlanarASD.Means

namespace PlanarASD

open Means

/-- **Lemma 9.3 (i)**: the slices of a function of `H^s` of a rectangle. -/
theorem LineSlices.proof : LineSlices.Stmt := by
  intro s hs L hL
  have L0 : 0 < L := by linarith
  refine ⟨256 * L, by positivity, fun a b hab hWH hHW w hw => ?_⟩
  set α := a 0 with hα
  set β := a 1 with hβ
  set W := b 0 - a 0 with hW
  set H := b 1 - a 1 with hH
  have eb0 : b 0 = α + W := by rw [hW]; ring
  have eb1 : b 1 = β + H := by rw [hH]; ring
  set I := Ioo α (α + W) with hI
  set J := Ioo β (β + H) with hJ
  have hpre : pt ⁻¹' closedRect a b = Icc α (α + W) ×ˢ Icc β (β + H) := by
    ext q
    simp only [mem_preimage, closedRect, mem_ofPred_eq, Fin.forall_fin_two, pt_apply_zero,
      pt_apply_one, mem_prod, mem_Icc, ← hα, ← hβ, ← eb0, ← eb1]
  have hclosed : MeasurableSet (closedRect a b) := by
    have : closedRect a b = ⋂ i : Fin 2, {x : Plane | a i ≤ x i ∧ x i ≤ b i} := by
      ext x
      simp [closedRect]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have m : Measurable fun x : Plane => x i := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)
  have hmp : MeasurePreserving pt (volume.restrict (I ×ˢ J))
      (volume.restrict (closedRect a b)) := by
    have h := measurePreserving_pt.restrict_preimage_emb measurableEmbedding_pt (closedRect a b)
    rw [hpre] at h
    have e : volume.restrict (I ×ˢ J) = volume.restrict (Icc α (α + W) ×ˢ Icc β (β + H)) := by
      refine Measure.restrict_congr_set ?_
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    rw [e]
    exact h
  have hwf : AEStronglyMeasurable (fun q => w (pt q)) (volume.restrict (I ×ˢ J)) :=
    hw.comp_measurePreserving hmp
  set f := hwf.mk _ with hf
  have hfm : Measurable f := hwf.stronglyMeasurable_mk.measurable
  have hfe : (fun q => w (pt q)) =ᵐ[volume.restrict (I ×ˢ J)] f := hwf.ae_eq_mk
  have hbox : volume.restrict (I ×ˢ J) = (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hfe' : ∀ᵐ q ∂(volume.restrict I).prod (volume.restrict J), w (pt q) = f q := hbox ▸ hfe
  set P : ℝ≥0∞ := ∫⁻ p in I ×ˢ J, ∫⁻ ξ in I ×ˢ J,
    ENNReal.ofReal ((f p - f ξ) ^ 2 / ((p.1 - ξ.1) ^ 2 + (p.2 - ξ.2) ^ 2) ^ (1 + s)) with hP
  have hsemi : hsSeminormSq s (closedRect a b) w = P := by
    have h1 : hsSeminormSq s (closedRect a b) w =
        ∫⁻ q in I ×ˢ J, ∫⁻ q' in I ×ˢ J,
          ENNReal.ofReal (|w (pt q) - w (pt q')| ^ 2 / ‖pt q - pt q'‖ ^ (2 + 2 * s)) := by
      rw [hsSeminormSq, ← hmp.lintegral_comp_emb measurableEmbedding_pt]
      exact lintegral_congr fun q =>
        (hmp.lintegral_comp_emb measurableEmbedding_pt _).symm
    rw [h1, hP]
    refine lintegral_congr_ae (hfe.mono fun q hq => ?_)
    refine lintegral_congr_ae (hfe.mono fun q' hq' => ?_)
    simp only at hq hq'
    simp only [hq, hq', sq_abs, norm_pt_sub_rpow]
  have Hh := lines_le_plane (α := α) (β := β) (W := W) (H := H) hs.1 hs.2 hL hWH hfm
  have Vv := lines_le_plane (α := β) (β := α) (W := H) (H := W) (f := fun q => f q.swap)
    hs.1 hs.2 hL hHW (hfm.comp measurable_swap)
  simp only [Prod.swap_prod_mk] at Vv
  rw [← hI, ← hJ] at Hh Vv
  have hsw : ∫⁻ p in J ×ˢ I, ∫⁻ ξ in J ×ˢ I, ENNReal.ofReal
      ((f p.swap - f ξ.swap) ^ 2 / ((p.1 - ξ.1) ^ 2 + (p.2 - ξ.2) ^ 2) ^ (1 + s)) = P := by
    have hmps : MeasurePreserving Prod.swap (volume.restrict (J ×ˢ I))
        (volume.restrict (I ×ˢ J)) := by
      have hbox' : volume.restrict (J ×ˢ I) = (volume.restrict J).prod (volume.restrict I) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hbox', hbox]
      exact Measure.measurePreserving_swap
    have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    rw [hP, ← hmps.lintegral_comp_emb hemb]
    refine lintegral_congr fun p => ?_
    rw [← hmps.lintegral_comp_emb hemb]
    refine lintegral_congr fun ξ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm ((p.1 - ξ.1) ^ 2)]
  rw [hsw] at Vv
  rw [← hP] at Hh
  rw [eb0, eb1, ← hI, ← hJ, hsemi, horizontalEnergy_congr hfe', verticalEnergy_congr hfe']
  refine (add_le_add Hh Vv).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show 128 * L + 128 * L = 256 * L by ring]

end PlanarASD

end
