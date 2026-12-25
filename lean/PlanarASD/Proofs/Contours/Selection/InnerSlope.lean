module

public import PlanarASD.Statements.Contours.Selection
public import PlanarASD.Statements.Contours.Lines
public import PlanarASD.Statements.Background.PDE.Means
import PlanarASD.Proofs.PDE.Means.H1Slices
import PlanarASD.Proofs.PDE.Means.LineSlices
import PlanarASD.Proofs.PDE.Means.LineHolder
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The mean slope is seen between the vertical sides of the inner square

Proof of `InnerSlope.Stmt` (a step of the proof of Proposition 3.4). The slices of a
function of `H¹` come from `H1Slices`, their variation from Lemma 9.3.
-/

public section

open MeasureTheory Set Filter Topology PlanarASD.Means
open scoped ENNReal

namespace PlanarASD

private theorem enorm_le_of_sq {t : ℝ} {k S : ℝ≥0∞} (h : ENNReal.ofReal (|t| ^ 2) ≤ k * S) :
    ‖t‖ₑ ≤ k ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (abs_nonneg _)] at h1
  rwa [← ofReal_norm, Real.norm_eq_abs]

/-- The inequality of Cauchy and Schwarz for a square root. -/
private theorem lintegral_sqrt_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : α → ℝ≥0∞}
    (hS : Measurable S) :
    ∫⁻ x, S x ^ (1 / 2 : ℝ) ∂ν ≤ (∫⁻ x, S x ∂ν) ^ (1 / 2 : ℝ) * ν univ ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun x => S x ^ (1 / 2 : ℝ)) (g := fun _ => 1) (hS.pow_const _).aemeasurable
    aemeasurable_const
  have e : ∀ x, (S x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = S x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, mul_one, e, ENNReal.one_rpow, lintegral_const, one_mul] at h
  exact h

private theorem measurable_slices {g : ℝ × ℝ → ℝ} (hg : Measurable g) (s : ℝ) (I : Set ℝ) :
    Measurable fun y => lineSeminormSq s I fun x => g (x, y) := by
  unfold lineSeminormSq
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (|g (q.1.2, q.1.1) - g (q.2, q.1.1)| ^ 2 / |q.1.2 - q.2| ^ (1 + 2 * s)) := by
    have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => g (q.1.2, q.1.1) :=
      hg.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    have h3 : Measurable fun q : (ℝ × ℝ) × ℝ => g (q.2, q.1.1) :=
      hg.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact (((h2.sub h3).abs.pow_const 2).div
      (((measurable_snd.comp measurable_fst).sub measurable_snd).abs.pow_const _)).ennreal_ofReal
  exact (h1.lintegral_prod_right' (ν := volume.restrict I)).lintegral_prod_right'
    (ν := volume.restrict I)

private theorem closedSquare_ae_eq (z : Plane) :
    closedSquare z 1 =ᵐ[volume] openSquare z 1 := by
  have h1 : closedSquare z 1 = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (univ.pi fun i => Icc (z i - 1 / 2) (z i + 1 / 2)) := by
    ext x
    simp only [closedSquare, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have h2 : openSquare z 1 = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (univ.pi fun i => Ioo (z i - 1 / 2) (z i + 1 / 2)) := by
    ext x
    simp only [openSquare, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, abs_lt]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [h1, h2, pi_univ_Icc]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.preimage_ae_eq
    Measure.univ_pi_Ioo_ae_eq_Icc.symm

/-- Proof of Proposition 3.4: the mean slope is seen between the vertical sides of the inner square,
up to a small error. -/
theorem InnerSlope.proof : InnerSlope.Stmt := by
  intro s hs
  have hs0 : 0 < s := by linarith [hs.1]
  obtain ⟨C₁, hC₁, hosc⟩ := LineOsc.proof s hs
  obtain ⟨C₂, hC₂, hslice⟩ := LineSlices.proof s ⟨hs0, hs.2⟩ 1 le_rfl
  refine ⟨4 * √C₁ * √C₂, mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hC₁))
    (Real.sqrt_pos.2 hC₂), fun z a ha u p hu huc => ?_⟩
  have ha0 := ha.1
  have ha8 := ha.2
  set rhsC : ℝ := 4 * √C₁ * √C₂ * (a ^ (s - 1 / 2) + a ^ (1 / 2 : ℝ)) with hrhs
  have hrhs0 : 0 < rhsC := by
    have h1 := Real.rpow_pos_of_pos ha0 (s - 1 / 2)
    have h2 := Real.rpow_pos_of_pos ha0 (1 / 2 : ℝ)
    have h3 := Real.sqrt_pos.2 hC₁
    have h4 := Real.sqrt_pos.2 hC₂
    positivity
  by_cases htop : hsSize s z u = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hrhs0).ne']
    exact le_top
  set α := z 0 - 1 / 2 with hα
  set β := z 1 - 1 / 2 with hβ
  set I := Ioo α (α + 1) with hI
  set I' := Ioo β (β + 1) with hI'
  set Q := openSquare z 1 with hQ
  have hQo : IsOpen Q := isOpen_openSquare z 1
  -- the measurable representatives
  classical
  set v : Plane → ℝ := Q.piecewise u fun _ => 0 with hv
  have hvm : Measurable v :=
    huc.measurable_piecewise continuousOn_const hQo.measurableSet
  have hvu : ∀ x ∈ Q, v x = u x := fun x hx => by rw [hv]; exact piecewise_eq_of_mem _ _ _ hx
  set p' := hu.gradMemLp.aestronglyMeasurable.mk p with hp'
  have hp'm : Measurable p' :=
    hu.gradMemLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hpe : p =ᵐ[volume.restrict Q] p' := hu.gradMemLp.aestronglyMeasurable.ae_eq_mk
  have hptm : Measurable pt := measurableEmbedding_pt.measurable
  have hpre : pt ⁻¹' Q = box α β 1 := preimage_openSquare z 1
  have hmp : MeasurePreserving pt (volume.restrict (box α β 1)) (volume.restrict Q) := by
    have h := measurePreserving_pt.restrict_preimage_emb measurableEmbedding_pt Q
    rwa [hpre] at h
  have hbox : volume.restrict (box α β 1) = (volume.restrict I).prod (volume.restrict I') := by
    rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
  have hmem : ∀ x ∈ I, ∀ y ∈ I', pt (x, y) ∈ Q := fun x hx y hy => by
    have h : (x, y) ∈ box α β 1 := ⟨hx, hy⟩
    rwa [← hpre] at h
  set P : ℝ × ℝ → ℝ := fun q => p' (pt q) 0 with hP
  have hPm : Measurable P := by
    have h : Measurable fun x : Plane => p' x 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp hp'm
    exact h.comp hptm
  have hp'2 : MemLp p' 2 (volume.restrict Q) := hu.gradMemLp.ae_eq hpe
  have hP1 : Integrable (fun x => p' x 0) (volume.restrict Q) := by
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by
        rw [Measure.restrict_apply_univ, ← measure_congr (closedSquare_ae_eq z)]
        refine (Metric.isBounded_closedBall (x := z) (r := 1)).subset (fun x hx => ?_)
          |>.measure_lt_top
        rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        have h : ∀ i, dist (x i) (z i) ^ 2 ≤ (1 / 2) ^ 2 := fun i => by
          rw [Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
        nlinarith [h 0, h 1]⟩
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hp'2).integrable one_le_two
  have hPi : Integrable P ((volume.restrict I).prod (volume.restrict I')) := by
    rw [← hbox]
    exact (hmp.integrable_comp_emb measurableEmbedding_pt).2 hP1
  -- the slices
  have hsw : ∀ {R : ℝ × ℝ → Prop},
      (∀ᵐ q ∂(volume.restrict I).prod (volume.restrict I'), R q) →
      ∀ᵐ y ∂volume.restrict I', ∀ᵐ x ∂volume.restrict I, R (x, y) := fun h =>
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  obtain ⟨⟨c, -, hc⟩, -⟩ := H1Slices.proof z 1 one_pos u p hu
  have hslicev : ∀ᵐ y ∂volume.restrict I', ∀ᵐ x ∂volume.restrict I,
      u (pt (x, y)) = c y + ∫ t in α..x, p (pt (t, y)) 0 := by
    have h1 := hmp.quasiMeasurePreserving.ae hc
    rw [hbox] at h1
    refine (hsw h1).mono fun y hy => hy.mono fun x hx => ?_
    simp only [pt_eq_vec] at hx ⊢
    exact hx
  have hpslice : ∀ᵐ y ∂volume.restrict I', ∀ᵐ x ∂volume.restrict I,
      p (pt (x, y)) = p' (pt (x, y)) := by
    have h1 := hmp.quasiMeasurePreserving.ae hpe
    rw [hbox] at h1
    exact hsw h1
  have hPslice : ∀ᵐ y ∂volume.restrict I', Integrable (fun x => P (x, y)) (volume.restrict I) :=
    hPi.prod_left_ae
  set w : ℝ → ℝ → ℝ := fun y x => c y + ∫ t in α..x, P (t, y) with hw
  set S : ℝ → ℝ≥0∞ := fun y => lineSeminormSq s I fun x => v (pt (x, y)) with hS
  have hSm : Measurable S := measurable_slices (hvm.comp hptm) s I
  set κ : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (C₁ * l ^ (2 * s - 1)) with hκ
  -- on a good line
  have hgood : ∀ᵐ y ∂volume.restrict I', y ∈ I' →
      (∀ x ∈ I, v (pt (x, y)) = w y x) ∧
      w y (α + 1) - w y α = ∫ x in I, P (x, y) ∧
      ∀ c₀ d₀ : ℝ, α ≤ c₀ → c₀ < d₀ → d₀ ≤ α + 1 → ∀ x ∈ Icc c₀ d₀, ∀ x' ∈ Icc c₀ d₀,
        ‖w y x - w y x'‖ₑ ≤ κ (d₀ - c₀) ^ (1 / 2 : ℝ) * S y ^ (1 / 2 : ℝ) := by
    filter_upwards [hslicev, hpslice, hPslice] with y h1 h2 h3 hy
    have hint : IntervalIntegrable (fun t => P (t, y)) volume α (α + 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      exact h3
    have hwc : ContinuousOn (w y) (Icc α (α + 1)) := by
      have h4 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rw [uIcc_of_le (by linarith : α ≤ α + 1)] at h4
      exact continuousOn_const.add h4
    have hae : (fun x => u (pt (x, y))) =ᵐ[volume.restrict I] w y := by
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, hw]
      simp only
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have h5 := (ae_restrict_iff' measurableSet_Ioo).1 h2
      filter_upwards [h5] with t ht htx
      rw [uIoc_of_le hxI.1.le] at htx
      rw [ht ⟨htx.1, htx.2.trans_lt hxI.2⟩]
    have huy : ContinuousOn (fun x => u (pt (x, y))) I := by
      refine huc.comp (Continuous.continuousOn ?_) fun x hx => hmem x hx y hy
      have e : (fun x => pt (x, y)) = fun x => !₂[x, y] := funext fun x => pt_eq_vec x y
      rw [e]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    have heq : EqOn (fun x => u (pt (x, y))) (w y) I :=
      Measure.eqOn_open_of_ae_eq hae isOpen_Ioo huy (hwc.mono Ioo_subset_Icc_self)
    have hvw : ∀ x ∈ I, v (pt (x, y)) = w y x := fun x hx => by
      rw [hvu _ (hmem x hx y hy)]; exact heq hx
    refine ⟨hvw, ?_, fun c₀ d₀ hc hcd hd x hx x' hx' => ?_⟩
    · have e : w y α = c y := by simp [hw]
      rw [e, hw]
      simp only [add_sub_cancel_left]
      rw [intervalIntegral.integral_of_le (by linarith : α ≤ α + 1), integral_Ioc_eq_integral_Ioo]
    refine enorm_le_of_sq ?_
    have hsub : Ioo c₀ d₀ ⊆ I := Ioo_subset_Ioo hc hd
    refine (hosc c₀ d₀ (w y) hcd (hwc.mono (Icc_subset_Icc hc hd)) x hx x' hx').trans
      (mul_le_mul_right ?_ _)
    unfold lineSeminormSq at hS ⊢
    rw [← setLIntegral_congr Ioo_ae_eq_Icc]
    refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans
      (lintegral_mono fun _ => lintegral_mono_set hsub))
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [← setLIntegral_congr Ioo_ae_eq_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x' hx' => ?_
    rw [← hvw x (hsub hx), ← hvw x' (hsub hx')]
  -- the two integrals
  set J := Ioo (β + 2 * a) (β + 1 - 2 * a) with hJ
  have hJI : J ⊆ I' := Ioo_subset_Ioo (by linarith) (by linarith)
  set g : ℝ → ℝ := fun y => ∫ x in I, P (x, y) with hg
  have hgi : Integrable g (volume.restrict I') := hPi.integral_prod_right
  set h : ℝ → ℝ := fun y => v (pt (α + 1 - 2 * a, y)) - v (pt (α + 2 * a, y)) with hh
  have hhm : Measurable h :=
    (hvm.comp (hptm.comp (measurable_const.prodMk measurable_id))).sub
      (hvm.comp (hptm.comp (measurable_const.prodMk measurable_id)))
  have hxR : α + 1 - 2 * a ∈ I := ⟨by linarith, by linarith⟩
  have hxL : α + 2 * a ∈ I := ⟨by linarith, by linarith⟩
  have hgh : ∀ᵐ y ∂volume.restrict J,
      ‖g y - h y‖ₑ ≤ 2 * κ (2 * a) ^ (1 / 2 : ℝ) * S y ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI hgood,
      ae_restrict_mem measurableSet_Ioo] with y hy hyJ
    obtain ⟨h1, h2, h3⟩ := hy (hJI hyJ)
    have hR := h3 (α + 1 - 2 * a) (α + 1) (by linarith) (by linarith) le_rfl (α + 1)
      (right_mem_Icc.2 (by linarith)) (α + 1 - 2 * a) (left_mem_Icc.2 (by linarith))
    have hL := h3 α (α + 2 * a) le_rfl (by linarith) (by linarith) (α + 2 * a)
      (right_mem_Icc.2 (by linarith)) α (left_mem_Icc.2 (by linarith))
    have eR : α + 1 - (α + 1 - 2 * a) = 2 * a := by ring
    have eL : α + 2 * a - α = 2 * a := by ring
    rw [eR] at hR
    rw [eL] at hL
    have e : g y - h y = (w y (α + 1) - w y (α + 1 - 2 * a)) + (w y (α + 2 * a) - w y α) := by
      simp only [hg, hh]
      rw [← h2, h1 _ hxR, h1 _ hxL]
      ring
    rw [e, two_mul (κ (2 * a) ^ (1 / 2 : ℝ)), add_mul]
    exact (enorm_add_le _ _).trans (add_le_add hR hL)
  have hg1 : ∀ᵐ y ∂volume.restrict I', ‖g y‖ₑ ≤ κ 1 ^ (1 / 2 : ℝ) * S y ^ (1 / 2 : ℝ) := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    obtain ⟨-, h2, h3⟩ := hy hyI
    have h4 := h3 α (α + 1) le_rfl (by linarith) le_rfl (α + 1) (right_mem_Icc.2 (by linarith))
      α (left_mem_Icc.2 (by linarith))
    rwa [h2, add_sub_cancel_left] at h4
  set H := ∫⁻ y in I', S y with hH
  -- the energy
  set lo : Plane := WithLp.toLp 2 fun i => z i - 1 / 2 with hlo
  set hi : Plane := WithLp.toLp 2 fun i => z i + 1 / 2 with hhi
  have hrect : closedRect lo hi = closedSquare z 1 := by
    ext x
    simp only [closedRect, closedSquare, mem_ofPred_eq, hlo, hhi, abs_le]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hlohi : ∀ i, lo i < hi i := fun i => by
    change z i - 1 / 2 < z i + 1 / 2
    linarith
  have hsemi : hsSeminormSq s (closedRect lo hi) v = hsSeminormSq s Q u := by
    rw [hrect]
    unfold hsSeminormSq
    rw [setLIntegral_congr (closedSquare_ae_eq z)]
    refine setLIntegral_congr_fun hQo.measurableSet fun x hx => ?_
    rw [setLIntegral_congr (closedSquare_ae_eq z)]
    refine setLIntegral_congr_fun hQo.measurableSet fun y hy => ?_
    rw [hvu x hx, hvu y hy]
  have hside : ∀ i, hi i - lo i = 1 := fun i => by
    change z i + 1 / 2 - (z i - 1 / 2) = 1
    ring
  have hHle : H ≤ ENNReal.ofReal C₂ * hsSeminormSq s Q u := by
    have h1 := hslice lo hi hlohi (by rw [hside, hside, one_mul]) (by rw [hside, hside, one_mul])
      v hvm.aestronglyMeasurable
    rw [hsemi] at h1
    refine le_trans (le_of_eq ?_) (le_self_add.trans h1)
    have e0 : Ioo (lo 0) (hi 0) = I := by
      change Ioo (z 0 - 1 / 2) (z 0 + 1 / 2) = Ioo α (α + 1)
      congr 1; rw [hα]; ring
    have e1 : Ioo (lo 1) (hi 1) = I' := by
      change Ioo (z 1 - 1 / 2) (z 1 + 1 / 2) = Ioo β (β + 1)
      congr 1; rw [hβ]; ring
    rw [e0, e1, hH]
    unfold horizontalEnergy
    refine lintegral_congr fun y => ?_
    simp only [hS, pt_eq_vec]
  -- the bound of the difference
  set N := hsSize s z u with hN
  have hHN : H ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√C₂) * N := by
    refine (ENNReal.rpow_le_rpow hHle (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hC₂.le (by norm_num), ← Real.sqrt_eq_rpow]
    rfl
  have hCS : ∀ (A : Set ℝ), A ⊆ I' → ∫⁻ y in A, S y ^ (1 / 2 : ℝ) ≤
      H ^ (1 / 2 : ℝ) * volume A ^ (1 / 2 : ℝ) := by
    intro A hA
    refine (lintegral_sqrt_le hSm).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono_set hA) (by norm_num)) _
  have hκtop : ∀ l, κ l ^ (1 / 2 : ℝ) ≠ ∞ := fun l =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hJvol : volume J ^ (1 / 2 : ℝ) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    rw [hJ, Real.volume_Ioo, ENNReal.ofReal_le_one]
    linarith
  have hdvol : volume (I' \ J) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * √a) := by
    have h1 : volume (I' \ J) ≤ ENNReal.ofReal (4 * a) := by
      have h2 : I' \ J ⊆ Ioc β (β + 2 * a) ∪ Ico (β + 1 - 2 * a) (β + 1) := by
        rintro y ⟨hy, hyJ⟩
        by_cases h3 : y ≤ β + 2 * a
        · exact Or.inl ⟨hy.1, h3⟩
        · refine Or.inr ⟨le_of_not_gt fun h4 => hyJ ⟨not_le.1 h3, h4⟩, hy.2⟩
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_Ioc, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hNtop : ENNReal.ofReal (√C₂) * N ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hHtop : H ^ (1 / 2 : ℝ) ≠ ∞ := ne_top_of_le_ne_top hNtop hHN
  have hint1 : ∫⁻ y in J, ‖g y - h y‖ₑ ≤ 2 * κ (2 * a) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
    refine (lintegral_mono_ae hgh).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hκtop _))]
    refine mul_le_mul_right ((hCS J hJI).trans ?_) _
    exact (mul_le_mul_right hJvol _).trans (mul_one _).le
  have hint2 : ∫⁻ y in I' \ J, ‖g y‖ₑ ≤
      κ 1 ^ (1 / 2 : ℝ) * (H ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * √a)) := by
    refine (lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset sdiff_subset hg1)).trans ?_
    rw [lintegral_const_mul' _ _ (hκtop _)]
    exact mul_le_mul_right ((hCS _ sdiff_subset).trans (mul_le_mul_right hdvol _)) _
  have hdiffi : Integrable (fun y => g y - h y) (volume.restrict J) := by
    refine ⟨((hgi.mono_measure (Measure.restrict_mono hJI le_rfl)).aestronglyMeasurable.sub
      hhm.aestronglyMeasurable), ?_⟩
    refine hint1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      (hκtop _).lt_top) hHtop.lt_top)
  have hhi' : Integrable h (volume.restrict J) := by
    have h1 := (hgi.mono_measure (Measure.restrict_mono hJI le_rfl)).sub hdiffi
    refine h1.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, sub_sub_cancel]
  -- the two sides of the statement
  have hfirst : ∫ x in Q, p x 0 = ∫ y in I', g y := by
    have h1 : ∫ x in Q, p x 0 = ∫ x in Q, p' x 0 :=
      integral_congr_ae (hpe.mono fun x hx => by simp only [hx])
    rw [h1, ← hmp.integral_comp measurableEmbedding_pt, hbox]
    exact integral_prod_symm _ hPi
  have hsecond : (∫ y in (z 1 - 1 / 2 + 2 * a)..(z 1 + 1 / 2 - 2 * a),
      (u !₂[z 0 + 1 / 2 - 2 * a, y] - u !₂[z 0 - 1 / 2 + 2 * a, y])) = ∫ y in J, h y := by
    have e1 : z 1 - 1 / 2 + 2 * a = β + 2 * a := rfl
    have e2 : z 1 + 1 / 2 - 2 * a = β + 1 - 2 * a := by rw [hβ]; ring
    have e3 : z 0 + 1 / 2 - 2 * a = α + 1 - 2 * a := by rw [hα]; ring
    have e4 : z 0 - 1 / 2 + 2 * a = α + 2 * a := rfl
    rw [e1, e2, e3, e4, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    simp only [hh]
    rw [hvu _ (hmem _ hxR y (hJI hy)), hvu _ (hmem _ hxL y (hJI hy)), pt_eq_vec, pt_eq_vec]
  have hsplit : (∫ y in I', g y) - ∫ y in J, h y =
      (∫ y in J, (g y - h y)) + ∫ y in I' \ J, g y := by
    have h1 : ∫ y in I', g y = (∫ y in J, g y) + ∫ y in I' \ J, g y := by
      have h2 := integral_inter_add_sdiff (μ := volume) (s := I') (t := J) (f := g)
        measurableSet_Ioo hgi
      rw [inter_eq_right.2 hJI] at h2
      exact h2.symm
    rw [h1, integral_sub (hgi.mono_measure (Measure.restrict_mono hJI le_rfl)) hhi']
    ring
  rw [hfirst, hsecond, hsplit]
  have hmain : ‖(∫ y in J, (g y - h y)) + ∫ y in I' \ J, g y‖ₑ ≤
      (2 * κ (2 * a) ^ (1 / 2 : ℝ) + κ 1 ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * √a)) *
        (ENNReal.ofReal (√C₂) * N) := by
    refine (enorm_add_le _ _).trans ((add_le_add
      ((enorm_integral_le_lintegral_enorm _).trans hint1)
      ((enorm_integral_le_lintegral_enorm _).trans hint2)).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hHN _)
    ring
  have hκv : ∀ l : ℝ, 0 ≤ l → κ l ^ (1 / 2 : ℝ) = ENNReal.ofReal (√C₁ * √(l ^ (2 * s - 1))) := by
    intro l hl
    rw [hκ]
    simp only
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hl _)) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hC₁.le]
  have hroot : ∀ l : ℝ, 0 ≤ l → √(l ^ (2 * s - 1)) = l ^ (s - 1 / 2) := fun l hl => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl]
    congr 1; ring
  have hfinal : 2 * κ (2 * a) ^ (1 / 2 : ℝ) + κ 1 ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * √a) ≤
      ENNReal.ofReal (4 * √C₁ * (a ^ (s - 1 / 2) + a ^ (1 / 2 : ℝ))) := by
    have h1 := Real.sqrt_nonneg C₁
    have h2 := Real.rpow_nonneg ha0.le (s - 1 / 2)
    have h3 := Real.sqrt_nonneg a
    rw [hκv _ (by positivity), hκv _ zero_le_one, hroot _ (by positivity), Real.one_rpow,
      Real.sqrt_one, mul_one, ← Real.sqrt_eq_rpow,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_add (by have := Real.rpow_nonneg (by positivity : 0 ≤ 2 * a) (s - 1 / 2)
                               positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (2 * a) ^ (s - 1 / 2) ≤ 2 * a ^ (s - 1 / 2) := by
      rw [Real.mul_rpow (by norm_num) ha0.le]
      refine mul_le_mul_of_nonneg_right ?_ h2
      calc (2 : ℝ) ^ (s - 1 / 2) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
        _ = 2 := Real.rpow_one _
    nlinarith [mul_le_mul_of_nonneg_left h4 h1, mul_nonneg h1 h3, mul_nonneg h1 h2]
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine hmain.trans ((mul_le_mul_left hfinal _).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by
    have h1 := Real.sqrt_nonneg C₁
    have h2 := Real.rpow_nonneg ha0.le (s - 1 / 2)
    have h3 := Real.rpow_nonneg ha0.le (1 / 2 : ℝ)
    positivity), hrhs]
  congr 2
  ring

end PlanarASD
