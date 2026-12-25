module

public import PlanarASD.Proofs.PDE.Means.Translation

/-! Proof of `LinesToSquare.Stmt` and `H1ToHs.Stmt` (§5.3, proof of Proposition 9.2): the seminorm
of `H^s` of a square is bounded by the energies on its lines (go from `x` to `y` through a corner),
hence `H¹ ⊂ H^s`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

/-- The line representation is stable under changes on null sets. -/
lemma LineAC.congr {a b : ℝ} {f f' g g' : ℝ → ℝ} (h : LineAC a b f g)
    (hf : f =ᵐ[volume.restrict (Ioo a b)] f') (hg : g =ᵐ[volume.restrict (Ioo a b)] g') :
    LineAC a b f' g' := by
  refine ⟨h.1.congr_fun_ae hg, ?_⟩
  obtain ⟨c, hc⟩ := h.2
  refine ⟨c, ?_⟩
  filter_upwards [hc, hf, ae_restrict_mem measurableSet_Ioo] with x hx hfx hxm
  rw [← hfx, hx]
  congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hxm.1.le]
  exact ae_restrict_of_ae_restrict_of_subset (t := Ioo a b)
    (fun t ht => ⟨ht.1, ht.2.trans_lt hxm.2⟩) hg

/-- The integral of the kernel of the plane over one coordinate. -/
lemma lintegral_kernel_le {s a : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    ∫⁻ t, ENNReal.ofReal (((a ^ 2 + t ^ 2) ^ (1 + s))⁻¹) ≤
      ENNReal.ofReal (4 * (|a| ^ (1 + 2 * s))⁻¹) := by
  set b := |a| with hb
  have hb0 : 0 < b := abs_pos.2 ha
  have hab : a ^ 2 = b ^ 2 := (sq_abs a).symm
  have hpow : ∀ c : ℝ, 0 < c → (c ^ 2) ^ (1 + s) = c ^ (2 + 2 * s) := by
    intro c hc
    rw [← Real.rpow_two, ← Real.rpow_mul hc.le]
    congr 1
    ring
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (((a ^ 2 + t ^ 2) ^ (1 + s))⁻¹) with hF
  set M : ℝ := (b ^ (2 + 2 * s))⁻¹ with hM
  have hM0 : 0 ≤ M := inv_nonneg.2 (Real.rpow_nonneg hb0.le _)
  have hnear : ∫⁻ t in Icc (-b) b, F t ≤ ENNReal.ofReal (2 * b * M) := by
    have h1 : ∀ t, F t ≤ ENNReal.ofReal M := by
      intro t
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.rpow_pos_of_pos hb0 _) ?_)
      rw [← hpow b hb0, hab]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
        (by linarith)
    refine (setLIntegral_mono measurable_const fun t _ => h1 t).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Icc, mul_comm, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hr : -(2 + 2 * s) < -1 := by linarith
  have htail : ∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (-(2 + 2 * s))) ≤
      ENNReal.ofReal (b * M) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hr hb0)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        Real.rpow_nonneg (hb0.trans ht).le _), integral_Ioi_rpow_of_lt hr hb0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : b ^ (-(2 + 2 * s) + 1) = b * M := by
      rw [hM, Real.rpow_add hb0, Real.rpow_neg hb0.le, Real.rpow_one, mul_comm]
    rw [e, show -(b * M) / (-(2 + 2 * s) + 1) = b * M / (1 + 2 * s) by
      rw [show -(2 + 2 * s) + 1 = -(1 + 2 * s) by ring, neg_div_neg_eq]]
    exact div_le_self (mul_nonneg hb0.le hM0) (by linarith)
  have hfar : ∫⁻ t in Ioi b, F t ≤ ENNReal.ofReal (b * M) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) htail
    have ht0 : 0 < t := hb0.trans ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht0.le, ← hpow t ht0]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) (by linarith))
  have hfar' : ∫⁻ t in Iio (-b), F t ≤ ENNReal.ofReal (b * M) := by
    refine le_trans (le_of_eq ?_) hfar
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding F (Ioi b)
    have e : Neg.neg ⁻¹' Ioi b = Iio (-b) := by
      ext t
      simp [lt_neg]
    rw [e] at h
    rw [← h]
    exact lintegral_congr fun t => by simp [hF]
  have hcover : (univ : Set ℝ) ⊆ Icc (-b) b ∪ (Ioi b ∪ Iio (-b)) := by
    intro t _
    rcases lt_or_ge b t with h | h
    · exact Or.inr (Or.inl h)
    rcases lt_or_ge t (-b) with h' | h'
    · exact Or.inr (Or.inr h')
    exact Or.inl ⟨h', h⟩
  rw [← setLIntegral_univ]
  refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hnear ((lintegral_union_le _ _ _).trans (add_le_add hfar hfar'))).trans
    (le_of_eq ?_)
  have hbM : 0 ≤ b * M := mul_nonneg hb0.le hM0
  rw [← ENNReal.ofReal_add hbM hbM, ← ENNReal.ofReal_add (by positivity) (add_nonneg hbM hbM)]
  congr 1
  have e : b * M = (b ^ (1 + 2 * s))⁻¹ := by
    rw [hM, show 2 + 2 * s = (1 + 2 * s) + 1 by ring, Real.rpow_add hb0, Real.rpow_one]
    field_simp
  rw [← e]
  ring

/-- The kernel of one increment along a line, integrated over the other coordinate. -/
lemma lintegral_increment_kernel_le {s d a : ℝ} (hs : 0 < s) (J : Set ℝ) (c : ℝ)
    (hd : a = 0 → d = 0) :
    ∫⁻ t in J, ENNReal.ofReal (d ^ 2 / (a ^ 2 + (c - t) ^ 2) ^ (1 + s)) ≤
      4 * ENNReal.ofReal (|d| ^ 2 / |a| ^ (1 + 2 * s)) := by
  rcases eq_or_ne a 0 with ha | ha
  · simp [hd ha]
  have h1 : ∫⁻ t in J, ENNReal.ofReal (((a ^ 2 + (c - t) ^ 2) ^ (1 + s))⁻¹) ≤
      ENNReal.ofReal (4 * (|a| ^ (1 + 2 * s))⁻¹) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_sub_left_eq_self
      (fun t => ENNReal.ofReal (((a ^ 2 + t ^ 2) ^ (1 + s))⁻¹)) c]
    exact lintegral_kernel_le hs ha
  have e : ∀ t, ENNReal.ofReal (d ^ 2 / (a ^ 2 + (c - t) ^ 2) ^ (1 + s)) =
      ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (((a ^ 2 + (c - t) ^ 2) ^ (1 + s))⁻¹) := by
    intro t
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num), sq_abs]
  congr 1
  ring

/-- The kernel of the plane, `((x₁-y₁)² + (x₂-y₂)²)^(1+s)`. -/
noncomputable def rad (s : ℝ) (q q' : ℝ × ℝ) : ℝ :=
  ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ^ (1 + s)

lemma rad_nonneg (s : ℝ) (q q' : ℝ × ℝ) : 0 ≤ rad s q q' := Real.rpow_nonneg (by positivity) _

/-- The kernel of a line for the function `g`. -/
noncomputable def lineK (s : ℝ) (g : ℝ → ℝ) (x x' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|g x - g x'| ^ 2 / |x - x'| ^ (1 + 2 * s))

lemma measurable_lineK {X : Type*} [MeasurableSpace X] (s : ℝ) {g : X → ℝ → ℝ}
    (hg : Measurable fun w : X × ℝ => g w.1 w.2) {x x' : X → ℝ} (hx : Measurable x)
    (hx' : Measurable x') : Measurable fun w => lineK s (g w) (x w) (x' w) := by
  have h1 : Measurable fun w => g w (x w) := hg.comp (measurable_id.prodMk hx)
  have h2 : Measurable fun w => g w (x' w) := hg.comp (measurable_id.prodMk hx')
  exact ENNReal.measurable_ofReal.comp
    (((continuous_abs.measurable.comp (h1.sub h2)).pow_const 2).div
      ((continuous_abs.measurable.comp (hx.sub hx')).pow_const (1 + 2 * s)))

/-- The part of the seminorm of the plane which comes from the horizontal increment. -/
lemma lintegral_rad_hor_le {s : ℝ} (hs : 0 < s) (I J : Set ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ q, ∫⁻ q', ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q')
        ∂(volume.restrict I).prod (volume.restrict J)
        ∂(volume.restrict I).prod (volume.restrict J) ≤
      4 * ∫⁻ y in J, ∫⁻ x in I, ∫⁻ x' in I, lineK s (fun t => f (t, y)) x x' := by
  set μ := volume.restrict I with hμ
  set ν := volume.restrict J with hν
  have h1 : ∀ q : ℝ × ℝ,
      ∫⁻ q', ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') ∂μ.prod ν ≤
        4 * ∫⁻ x', lineK s (fun t => f (t, q.2)) q.1 x' ∂μ := by
    intro q
    have hm : Measurable fun q' : ℝ × ℝ =>
        ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') := by
      unfold rad
      fun_prop
    rw [lintegral_prod _ hm.aemeasurable]
    have h2 : ∀ x', ∫⁻ y', ENNReal.ofReal ((f q - f (x', q.2)) ^ 2 / rad s q (x', y')) ∂ν ≤
        4 * lineK s (fun t => f (t, q.2)) q.1 x' := by
      intro x'
      exact lintegral_increment_kernel_le (d := f q - f (x', q.2)) (a := q.1 - x') hs J q.2
        (fun h => by rw [← sub_eq_zero.1 h, Prod.mk.eta, sub_self])
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    exact lintegral_const_mul' _ _ (by simp)
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  have hm : Measurable fun q : ℝ × ℝ => ∫⁻ x', lineK s (fun t => f (t, q.2)) q.1 x' ∂μ := by
    have hg : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => f (w.2, w.1.1.2) :=
      hf.comp (measurable_snd.prodMk measurable_fst.fst.snd)
    have := measurable_lineK s (g := fun (w : (ℝ × ℝ) × ℝ) t => f (t, w.1.2)) hg
      (x := fun w => w.1.1) (x' := fun w => w.2) measurable_fst.fst measurable_snd
    exact this.lintegral_prod_right'
  rw [lintegral_prod_symm _ hm.aemeasurable]

/-- The part of the seminorm of the plane which comes from the vertical increment. -/
lemma lintegral_rad_ver_le {s : ℝ} (hs : 0 < s) (I J : Set ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ q, ∫⁻ q', ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q')
        ∂(volume.restrict I).prod (volume.restrict J)
        ∂(volume.restrict I).prod (volume.restrict J) ≤
      4 * ∫⁻ x in I, ∫⁻ y in J, ∫⁻ y' in J, lineK s (fun t => f (x, t)) y y' := by
  set μ := volume.restrict I with hμ
  set ν := volume.restrict J with hν
  have hBm : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ((f (z.2.1, z.1.2) - f z.2) ^ 2 / rad s z.1 z.2) := by
    unfold rad
    fun_prop
  rw [lintegral_lintegral_swap
    (f := fun q q' => ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q'))
    hBm.aemeasurable]
  have h1 : ∀ q' : ℝ × ℝ,
      ∫⁻ q, ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') ∂μ.prod ν ≤
        4 * ∫⁻ y, lineK s (fun t => f (q'.1, t)) y q'.2 ∂ν := by
    intro q'
    have hm : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') := by
      unfold rad
      fun_prop
    rw [lintegral_prod_symm _ hm.aemeasurable]
    have h2 : ∀ y, ∫⁻ x, ENNReal.ofReal ((f (q'.1, y) - f q') ^ 2 / rad s (x, y) q') ∂μ ≤
        4 * lineK s (fun t => f (q'.1, t)) y q'.2 := by
      intro y
      have e : ∀ x : ℝ, rad s (x, y) q' = ((y - q'.2) ^ 2 + (q'.1 - x) ^ 2) ^ (1 + s) := by
        intro x
        unfold rad
        congr 1
        ring
      simp only [e]
      exact lintegral_increment_kernel_le (d := f (q'.1, y) - f q') (a := y - q'.2) hs I q'.1
        (fun h => by rw [sub_eq_zero.1 h, Prod.mk.eta, sub_self])
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    exact lintegral_const_mul' _ _ (by simp)
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  have hm : Measurable fun q' : ℝ × ℝ => ∫⁻ y, lineK s (fun t => f (q'.1, t)) y q'.2 ∂ν := by
    have hg : Measurable fun w : ((ℝ × ℝ) × ℝ) × ℝ => f (w.1.1.1, w.2) :=
      hf.comp (measurable_fst.fst.fst.prodMk measurable_snd)
    have := measurable_lineK s (g := fun (w : (ℝ × ℝ) × ℝ) t => f (w.1.1, t)) hg
      (x := fun w => w.2) (x' := fun w => w.1.2) measurable_snd measurable_fst.snd
    exact this.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm2 : Measurable fun w : ℝ × ℝ => lineK s (fun t => f (x, t)) w.2 w.1 := by
    have hg : Measurable fun w : (ℝ × ℝ) × ℝ => f (x, w.2) :=
      hf.comp ((measurable_const (a := x)).prodMk measurable_snd)
    exact measurable_lineK s (g := fun (_ : ℝ × ℝ) t => f (x, t)) hg
      (x := fun w => w.2) (x' := fun w => w.1) measurable_snd measurable_fst
  exact lintegral_lintegral_swap (f := fun y' y => lineK s (fun t => f (x, t)) y y')
    hm2.aemeasurable

/-- The seminorm of the plane on a product of sets is bounded by the energies on lines. -/
theorem lintegral_plane_le {s : ℝ} (hs : 0 < s) {I J : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ q in I ×ˢ J, ∫⁻ q' in I ×ˢ J, ENNReal.ofReal (|f q - f q'| ^ 2 / rad s q q') ≤
      8 * ((∫⁻ y in J, ∫⁻ x in I, ∫⁻ x' in I, lineK s (fun t => f (t, y)) x x') +
        ∫⁻ x in I, ∫⁻ y in J, ∫⁻ y' in J, lineK s (fun t => f (x, t)) y y') := by
  have hbox : volume.restrict (I ×ˢ J) = (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hbox]
  have hAm : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ((f z.1 - f (z.2.1, z.1.2)) ^ 2 / rad s z.1 z.2) := by
    unfold rad
    fun_prop
  have hBm : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ((f (z.2.1, z.1.2) - f z.2) ^ 2 / rad s z.1 z.2) := by
    unfold rad
    fun_prop
  have hpt : ∀ q q' : ℝ × ℝ, ENNReal.ofReal (|f q - f q'| ^ 2 / rad s q q') ≤
      2 * ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') +
        2 * ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') := by
    intro q q'
    have hρ0 := rad_nonneg s q q'
    rw [← mul_add, ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) hρ0)
      (div_nonneg (sq_nonneg _) hρ0), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← add_div, ← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hρ0)
    rw [sq_abs]
    nlinarith [sq_nonneg ((f q - f (q'.1, q.2)) - (f (q'.1, q.2) - f q'))]
  set μ := (volume.restrict I).prod (volume.restrict J) with hμ
  have hsplit : ∫⁻ q, ∫⁻ q', ENNReal.ofReal (|f q - f q'| ^ 2 / rad s q q') ∂μ ∂μ ≤
      2 * (∫⁻ q, ∫⁻ q', ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') ∂μ ∂μ) +
        2 * ∫⁻ q, ∫⁻ q', ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') ∂μ ∂μ := by
    have h1 : ∀ q, ∫⁻ q', ENNReal.ofReal (|f q - f q'| ^ 2 / rad s q q') ∂μ ≤
        2 * (∫⁻ q', ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') ∂μ) +
          2 * ∫⁻ q', ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') ∂μ := by
      intro q
      have m1 : Measurable fun q' : ℝ × ℝ =>
          ENNReal.ofReal ((f q - f (q'.1, q.2)) ^ 2 / rad s q q') := by
        unfold rad
        fun_prop
      have m2 : Measurable fun q' : ℝ × ℝ =>
          ENNReal.ofReal ((f (q'.1, q.2) - f q') ^ 2 / rad s q q') := by
        unfold rad
        fun_prop
      refine (lintegral_mono (hpt q)).trans (le_of_eq ?_)
      rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul 2 m1,
        lintegral_const_mul 2 m2]
    have n1 := hAm.lintegral_prod_right' (ν := μ)
    have n2 := hBm.lintegral_prod_right' (ν := μ)
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_add_left (n1.const_mul 2), lintegral_const_mul 2 n1, lintegral_const_mul 2 n2]
  have hA := lintegral_rad_hor_le hs I J hf
  have hB := lintegral_rad_ver_le hs I J hf
  rw [← hμ] at hA hB
  refine hsplit.trans ((add_le_add (mul_le_mul_right hA 2)
    (mul_le_mul_right hB 2)).trans (le_of_eq ?_))
  rw [← mul_assoc, ← mul_assoc, ← mul_add, show (2 : ℝ≥0∞) * 4 = 8 by norm_num]

/-- The squared distance in coordinates. -/
lemma norm_pt_sub_rpow (s : ℝ) (q q' : ℝ × ℝ) :
    ‖pt q - pt q'‖ ^ (2 + 2 * s) = ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ^ (1 + s) := by
  have e : ‖pt q - pt q'‖ ^ 2 = (q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [pt_apply_zero, pt_apply_one]
  rw [← e, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma lintegral_openSquare (z : Plane) (l : ℝ) (g : Plane → ℝ≥0∞) :
    ∫⁻ x in openSquare z l, g x = ∫⁻ q in box (z 0 - l / 2) (z 1 - l / 2) l, g (pt q) :=
  ((measurePreserving_pt_box z l).lintegral_comp_emb measurableEmbedding_pt g).symm

lemma hsSeminormSq_openSquare (s : ℝ) (z : Plane) (l : ℝ) (w : Plane → ℝ) :
    hsSeminormSq s (openSquare z l) w =
      ∫⁻ q in box (z 0 - l / 2) (z 1 - l / 2) l, ∫⁻ q' in box (z 0 - l / 2) (z 1 - l / 2) l,
        ENNReal.ofReal (|w (pt q) - w (pt q')| ^ 2 /
          ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ^ (1 + s)) := by
  rw [hsSeminormSq, lintegral_openSquare]
  refine lintegral_congr fun q => ?_
  rw [lintegral_openSquare]
  simp only [norm_pt_sub_rpow]

lemma sideInterval_eq (z : Plane) (l : ℝ) (i : Fin 2) :
    sideInterval z l i = Ioo (z i - l / 2) (z i - l / 2 + l) := by
  rw [sideInterval, show z i - l / 2 + l = z i + l / 2 by ring]

/-- The energy on horizontal lines in coordinates, for a representative. -/
lemma horizontalEnergy_congr {s : ℝ} {I J : Set ℝ} {w : Plane → ℝ} {f : ℝ × ℝ → ℝ}
    (h : ∀ᵐ q ∂(volume.restrict I).prod (volume.restrict J), w (pt q) = f q) :
    horizontalEnergy s I J w = ∫⁻ y in J, ∫⁻ x in I, ∫⁻ x' in I,
      ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) := by
  have hsw : ∀ᵐ y ∂volume.restrict J, ∀ᵐ x ∂volume.restrict I, w (pt (x, y)) = f (x, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  rw [horizontalEnergy]
  refine lintegral_congr_ae (hsw.mono fun y hy => ?_)
  dsimp only
  rw [lineSeminormSq]
  refine lintegral_congr_ae (hy.mono fun x hx => ?_)
  dsimp only
  refine lintegral_congr_ae (hy.mono fun x' hx' => ?_)
  dsimp only
  rw [← pt_eq_vec, ← pt_eq_vec, hx, hx']

/-- The energy on vertical lines in coordinates, for a representative. -/
lemma verticalEnergy_congr {s : ℝ} {I J : Set ℝ} {w : Plane → ℝ} {f : ℝ × ℝ → ℝ}
    (h : ∀ᵐ q ∂(volume.restrict I).prod (volume.restrict J), w (pt q) = f q) :
    verticalEnergy s I J w = ∫⁻ x in I, ∫⁻ y in J, ∫⁻ y' in J,
      ENNReal.ofReal (|f (x, y) - f (x, y')| ^ 2 / |y - y'| ^ (1 + 2 * s)) := by
  have hsw := Measure.ae_ae_of_ae_prod h
  rw [verticalEnergy]
  refine lintegral_congr_ae (hsw.mono fun x hx => ?_)
  dsimp only
  rw [lineSeminormSq]
  refine lintegral_congr_ae (hx.mono fun y hy => ?_)
  dsimp only
  refine lintegral_congr_ae (hx.mono fun y' hy' => ?_)
  dsimp only
  rw [← pt_eq_vec, ← pt_eq_vec, hy, hy']

/-- The seminorm of `H^s` of a square against the energies on its lines. -/
theorem hsSeminormSq_le_energy {s : ℝ} (hs : 0 < s) (z : Plane) (l : ℝ) {w : Plane → ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (openSquare z l))) :
    hsSeminormSq s (openSquare z l) w ≤
      8 * (horizontalEnergy s (sideInterval z l 0) (sideInterval z l 1) w +
        verticalEnergy s (sideInterval z l 0) (sideInterval z l 1) w) := by
  set w' := hw.mk w with hw'
  have hw'm : Measurable w' := hw.stronglyMeasurable_mk.measurable
  set f : ℝ × ℝ → ℝ := fun q => w' (pt q) with hf
  have hfm : Measurable f := hw'm.comp measurableEmbedding_pt.measurable
  have hae : ∀ᵐ q ∂volume.restrict (box (z 0 - l / 2) (z 1 - l / 2) l), w (pt q) = f q :=
    (measurePreserving_pt_box z l).quasiMeasurePreserving.ae hw.ae_eq_mk
  have h1 : hsSeminormSq s (openSquare z l) w =
      ∫⁻ q in box (z 0 - l / 2) (z 1 - l / 2) l, ∫⁻ q' in box (z 0 - l / 2) (z 1 - l / 2) l,
        ENNReal.ofReal (|f q - f q'| ^ 2 / ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ^ (1 + s)) := by
    rw [hsSeminormSq_openSquare]
    refine lintegral_congr_ae (hae.mono fun q hq => ?_)
    refine lintegral_congr_ae (hae.mono fun q' hq' => ?_)
    dsimp only
    rw [hq, hq']
  rw [restrict_box] at hae
  rw [h1, sideInterval_eq, sideInterval_eq, horizontalEnergy_congr hae,
    verticalEnergy_congr hae]
  exact lintegral_plane_le hs hfm

/-- The energies on the lines of a function of `H¹` of a square. -/
theorem energy_le_of_isH1 {s l : ℝ} (hs : s < 1) (hl : 0 < l) {z : Plane} {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 (openSquare z l) u p) :
    horizontalEnergy s (sideInterval z l 0) (sideInterval z l 1) u +
        verticalEnergy s (sideInterval z l 0) (sideInterval z l 1) u ≤
      ENNReal.ofReal (l ^ (2 - 2 * s) / (1 - s) * ∫ x in openSquare z l, ‖p x‖ ^ 2) := by
  set α := z 0 - l / 2 with hα
  set β := z 1 - l / 2 with hβ
  have hS := (sqH1_of_isH1 hl h).1
  rw [← hα, ← hβ] at hS
  set μ := volume.restrict (Ioo α (α + l)) with hμ
  set ν := volume.restrict (Ioo β (β + l)) with hν
  have hbox : volume.restrict (box α β l) = μ.prod ν := restrict_box α β l
  have hu : AEStronglyMeasurable (fun q => u (pt q)) (μ.prod ν) :=
    hbox ▸ hS.memLp.aestronglyMeasurable
  have hp1 : MemLp (fun q => p (pt q) 0) 2 (μ.prod ν) := hbox ▸ hS.memLp₁
  have hp2 : MemLp (fun q => p (pt q) 1) 2 (μ.prod ν) := hbox ▸ hS.memLp₂
  set f := hu.mk _ with hf
  set g₁ := hp1.aestronglyMeasurable.mk _ with hg₁
  set g₂ := hp2.aestronglyMeasurable.mk _ with hg₂
  have hfm : Measurable f := hu.stronglyMeasurable_mk.measurable
  have hg1m : Measurable g₁ := hp1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg2m : Measurable g₂ := hp2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : ∀ᵐ q ∂μ.prod ν, u (pt q) = f q := hu.ae_eq_mk
  have h1e : (fun q => p (pt q) 0) =ᵐ[μ.prod ν] g₁ := hp1.aestronglyMeasurable.ae_eq_mk
  have h2e : (fun q => p (pt q) 1) =ᵐ[μ.prod ν] g₂ := hp2.aestronglyMeasurable.ae_eq_mk
  have hsw : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hg1 : MemLp g₁ 2 (μ.prod ν) := hp1.ae_eq h1e
  have hg2 : MemLp (fun q => g₂ q.swap) 2 (ν.prod μ) := (hp2.ae_eq h2e).comp_measurePreserving hsw
  have hhor : ∀ᵐ y ∂ν, LineAC α (α + l) (fun x => f (x, y)) (fun x => g₁ (x, y)) := by
    have e1 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, u (pt (x, y)) = f (x, y) :=
      Measure.ae_ae_of_ae_prod (hsw.quasiMeasurePreserving.ae hfe)
    have e2 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (pt (x, y)) 0 = g₁ (x, y) :=
      Measure.ae_ae_of_ae_prod (hsw.quasiMeasurePreserving.ae h1e)
    filter_upwards [hS.hor, e1, e2] with y hy h1 h2
    exact hy.congr h1 h2
  have hver : ∀ᵐ x ∂μ, LineAC β (β + l) (fun y => f (x, y)) (fun y => g₂ (x, y)) := by
    have e1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, u (pt (x, y)) = f (x, y) := Measure.ae_ae_of_ae_prod hfe
    have e2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (pt (x, y)) 1 = g₂ (x, y) := Measure.ae_ae_of_ae_prod h2e
    filter_upwards [hS.ver, e1, e2] with x hx h1 h2
    exact hx.congr h1 h2
  have H := lintegral_lines_le_of_lineAC (a := α) (l := l) (s := s) (J := Ioo β (β + l))
    (f := f) (g := g₁) hl hs hfm hg1m hg1 hhor
  have V := lintegral_lines_le_of_lineAC (a := β) (l := l) (s := s) (J := Ioo α (α + l))
    (f := fun q => f q.swap) (g := fun q => g₂ q.swap) hl hs (hfm.comp measurable_swap)
    (hg2m.comp measurable_swap) hg2 hver
  simp only [Prod.swap_prod_mk, ← hμ, ← hν] at H V
  rw [sideInterval_eq, sideInterval_eq, ← hα, ← hβ, horizontalEnergy_congr hfe,
    verticalEnergy_congr hfe, ← hμ, ← hν]
  refine (add_le_add H V).trans (le_of_eq ?_)
  set c := l ^ (2 - 2 * s) / (1 - s) with hc
  have hc0 : 0 ≤ c := div_nonneg (Real.rpow_nonneg hl.le _) (by linarith)
  have i1 := hg1.integrable_sq
  have i2 := (hp2.ae_eq h2e).integrable_sq
  have e2 : ∫ q, g₂ q.swap ^ 2 ∂ν.prod μ = ∫ q, g₂ q ^ 2 ∂μ.prod ν :=
    integral_prod_swap (μ := μ) (ν := ν) (fun q => g₂ q ^ 2)
  rw [e2, ← ENNReal.ofReal_add (mul_nonneg hc0 (integral_nonneg fun q => sq_nonneg _))
    (mul_nonneg hc0 (integral_nonneg fun q => sq_nonneg _)), ← mul_add, ← integral_add i1 i2]
  congr 2
  rw [setIntegral_openSquare, ← hα, ← hβ, hbox]
  refine integral_congr_ae ?_
  filter_upwards [h1e, h2e] with q h1 h2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← h1, ← h2]
  simp only [Real.norm_eq_abs, sq_abs]

end PlanarASD.Means

namespace PlanarASD

open Means

/-- The seminorm of `H^s(S)` is bounded by the energies on lines. -/
theorem LinesToSquare.proof : LinesToSquare.Stmt := by
  intro s hs _
  refine ⟨8, by norm_num, fun z l _ w hw => ?_⟩
  rw [show ENNReal.ofReal 8 = 8 by simp]
  exact hsSeminormSq_le_energy hs z l hw

/-- `H¹(S) ⊂ H^s(S)` for a square of side one. -/
theorem H1ToHs.proof : H1ToHs.Stmt := by
  intro s hs hs1
  have h1s : 0 < 1 - s := by linarith
  refine ⟨8 / (1 - s), div_pos (by norm_num) h1s, fun z u p h => ?_⟩
  refine (hsSeminormSq_le_energy hs z 1 h.memLp.aestronglyMeasurable).trans ?_
  refine (mul_le_mul_right (energy_le_of_isH1 hs1 one_pos h) 8).trans (le_of_eq ?_)
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num),
    Real.one_rpow]
  congr 1
  ring

end PlanarASD

end
