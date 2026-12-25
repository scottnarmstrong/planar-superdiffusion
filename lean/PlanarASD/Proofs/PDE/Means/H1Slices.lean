module

public import PlanarASD.Proofs.PDE.Means.Slices
public import PlanarASD.Statements.Background.PDE.Means

/-! Proof of `H1Slices.Stmt` (used in the proofs of Propositions 8.1, 9.2 and 3.4 and in §11.1): a
function of `H¹` of a square is absolutely continuous on almost every horizontal and on almost every
vertical line, up to the ends. -/

public section

open MeasureTheory Set Filter

namespace PlanarASD.Means

/-- The data of `H¹` of a square, in coordinates, with the representation on lines. -/
structure SqH1 (α β l : ℝ) (u p₁ p₂ : ℝ × ℝ → ℝ) : Prop where
  memLp : MemLp u 2 (volume.restrict (box α β l))
  memLp₁ : MemLp p₁ 2 (volume.restrict (box α β l))
  memLp₂ : MemLp p₂ 2 (volume.restrict (box α β l))
  hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + l)),
    LineAC α (α + l) (fun x => u (x, y)) (fun x => p₁ (x, y))
  ver : ∀ᵐ x ∂volume.restrict (Ioo α (α + l)),
    LineAC β (β + l) (fun y => u (x, y)) (fun y => p₂ (x, y))

lemma restrict_box (α β l : ℝ) :
    volume.restrict (box α β l) =
      (volume.restrict (Ioo α (α + l))).prod (volume.restrict (Ioo β (β + l))) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_restrict]

/-- The representation on lines in one direction, for data that is only a.e. measurable. -/
theorem line_rep_of_weak {a b d e : ℝ} (hab : a < b) {u p : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))))
    (hp : MemLp p 2 ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))))
    (h : ∀ η ζ, IsTest1 a b η → IsTest1 d e ζ →
      ∫ q, u q * (deriv η q.1 * ζ q.2)
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))) =
        -∫ q, p q * (η q.1 * ζ q.2)
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e)))) :
    (∃ c : ℝ → ℝ, Measurable c ∧
      ∀ᵐ y ∂volume.restrict (Ioo d e), ∀ᵐ x ∂volume.restrict (Ioo a b),
        u (x, y) = c y + ∫ t in a..x, p (t, y)) ∧
    ∀ᵐ y ∂volume.restrict (Ioo d e),
      LineAC a b (fun x => u (x, y)) (fun x => p (x, y)) := by
  set μ := volume.restrict (Ioo a b) with hμ
  set ν := volume.restrict (Ioo d e) with hν
  set u' := hu.aestronglyMeasurable.mk u with hu'
  set p' := hp.aestronglyMeasurable.mk p with hp'
  have hue : u =ᵐ[μ.prod ν] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hpe : p =ᵐ[μ.prod ν] p' := hp.aestronglyMeasurable.ae_eq_mk
  have hui : Integrable u (μ.prod ν) := hu.integrable (by norm_num)
  have hpi : Integrable p (μ.prod ν) := hp.integrable (by norm_num)
  obtain ⟨c, hcm, hc⟩ := exists_line_rep (d := d) (e := e) hab
    hu.aestronglyMeasurable.stronglyMeasurable_mk hp.aestronglyMeasurable.stronglyMeasurable_mk
    (hui.congr hue) (hpi.congr hpe) (fun η ζ hη hζ => by
      have e1 : ∫ q, u' q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) =
          ∫ q, u q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) :=
        integral_congr_ae (hue.mono fun q hq => by dsimp only; rw [hq])
      have e2 : ∫ q, p' q * (η q.1 * ζ q.2) ∂(μ.prod ν) =
          ∫ q, p q * (η q.1 * ζ q.2) ∂(μ.prod ν) :=
        integral_congr_ae (hpe.mono fun q hq => by dsimp only; rw [hq])
      rw [e1, e2]
      exact h η ζ hη hζ)
  have hsw : ∀ {f g : ℝ × ℝ → ℝ}, f =ᵐ[μ.prod ν] g →
      ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = g (x, y) := by
    intro f g hfg
    have : ∀ᵐ z ∂(ν.prod μ), f z.swap = g z.swap :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
    exact Measure.ae_ae_of_ae_prod this
  have hrep : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, u (x, y) = c y + ∫ t in a..x, p (t, y) := by
    filter_upwards [hc, hsw hue, hsw hpe] with y h1 h2 h3
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with x hx hux hxm
    have hint : ∫ t in a..x, p (t, y) = ∫ t in a..x, p' (t, y) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hxm.1.le]
      refine ae_restrict_of_ae_restrict_of_subset (t := Ioo a b)
        (fun t ht => ⟨ht.1, ht.2.trans_lt hxm.2⟩) h3
    rw [hint]
    exact hux.trans hx
  refine ⟨⟨c, hcm, hrep⟩, ?_⟩
  filter_upwards [hrep, hpi.prod_left_ae] with y h1 h2
  exact ⟨h2, c y, h1⟩

/-- The test function `η(x₀) ζ(x₁)` and its derivatives. -/
lemma tensor_isTest {z : Plane} {l : ℝ} {η ζ : ℝ → ℝ}
    (hη : IsTest1 (z 0 - l / 2) (z 0 - l / 2 + l) η)
    (hζ : IsTest1 (z 1 - l / 2) (z 1 - l / 2 + l) ζ) :
    IsTest (openSquare z l) (fun x => η (x 0) * ζ (x 1)) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  set K : Set Plane := pt '' (tsupport η ×ˢ tsupport ζ) with hK
  have hpt : Continuous pt := by
    have : pt = fun q : ℝ × ℝ => q.1 • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        q.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext q
      ext i
      fin_cases i <;> simp [pt_apply_zero, pt_apply_one]
    rw [this]
    fun_prop
  have hKc : IsCompact K := (hη.compact.prod hζ.compact).image hpt
  have hsub : tsupport (fun x : Plane => η (x 0) * ζ (x 1)) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hKc.isClosed
    rw [Function.mem_support] at hx
    refine ⟨(x 0, x 1), ⟨subset_tsupport _ (left_ne_zero_of_mul hx),
      subset_tsupport _ (right_ne_zero_of_mul hx)⟩, pt_coords x⟩
  refine ⟨(hη.contDiff.comp (hp 0)).mul (hζ.contDiff.comp (hp 1)),
    hKc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
  have : q ∈ pt ⁻¹' openSquare z l := by
    rw [preimage_openSquare]
    exact ⟨hη.support h1, hζ.support h2⟩
  exact this

lemma tensor_fderiv {η ζ : ℝ → ℝ} (hη : Differentiable ℝ η) (hζ : Differentiable ℝ ζ)
    (x : Plane) :
    fderiv ℝ (fun x : Plane => η (x 0) * ζ (x 1)) x (EuclideanSpace.single 0 1) =
        deriv η (x 0) * ζ (x 1) ∧
      fderiv ℝ (fun x : Plane => η (x 0) * ζ (x 1)) x (EuclideanSpace.single 1 1) =
        η (x 0) * deriv ζ (x 1) := by
  have h0 : HasFDerivAt (fun x : Plane => η (x 0))
      (deriv η (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    (hη (x 0)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Plane => ζ (x 1))
      (deriv ζ (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    (hζ (x 1)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [(h0.fun_mul h1).fderiv]
  constructor <;> simp [mul_comm]

/-- A function of `H¹` of a square has the representation on lines, in coordinates. -/
theorem sqH1_of_isH1 {z : Plane} {l : ℝ} (hl : 0 < l) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) u p) :
    SqH1 (z 0 - l / 2) (z 1 - l / 2) l (fun q => u (pt q)) (fun q => p (pt q) 0)
        (fun q => p (pt q) 1) ∧
      (∃ c : ℝ → ℝ, Measurable c ∧
        ∀ᵐ y ∂volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l)),
          ∀ᵐ x ∂volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l)),
            u (pt (x, y)) = c y + ∫ t in (z 0 - l / 2)..x, p (pt (t, y)) 0) ∧
      ∃ c : ℝ → ℝ, Measurable c ∧
        ∀ᵐ x ∂volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l)),
          ∀ᵐ y ∂volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l)),
            u (pt (x, y)) = c x + ∫ t in (z 1 - l / 2)..y, p (pt (x, t)) 1 := by
  set α := z 0 - l / 2 with hα
  set β := z 1 - l / 2 with hβ
  have hmp := measurePreserving_pt_box z l
  rw [← hα, ← hβ] at hmp
  have hu : MemLp (fun q => u (pt q)) 2 (volume.restrict (box α β l)) :=
    h.memLp.comp_measurePreserving hmp
  have hpc : ∀ i : Fin 2, MemLp (fun q => p (pt q) i) 2 (volume.restrict (box α β l)) :=
    fun i => (h.gradMemLp.comp_measurePreserving hmp).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have htest : ∀ η ζ, IsTest1 α (α + l) η → IsTest1 β (β + l) ζ → ∀ i : Fin 2,
      ∫ q, u (pt q) * fderiv ℝ (fun x : Plane => η (x 0) * ζ (x 1)) (pt q)
          (EuclideanSpace.single i 1) ∂volume.restrict (box α β l) =
        -∫ q, p (pt q) i * (η q.1 * ζ q.2) ∂volume.restrict (box α β l) := by
    intro η ζ hη hζ i
    have := h.weakGrad _ (tensor_isTest hη hζ) i
    rw [setIntegral_openSquare, setIntegral_openSquare] at this
    exact this
  have hrbox := restrict_box α β l
  have hor : (∃ c : ℝ → ℝ, Measurable c ∧ ∀ᵐ y ∂volume.restrict (Ioo β (β + l)),
        ∀ᵐ x ∂volume.restrict (Ioo α (α + l)),
          u (pt (x, y)) = c y + ∫ t in α..x, p (pt (t, y)) 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioo β (β + l)),
        LineAC α (α + l) (fun x => u (pt (x, y))) (fun x => p (pt (x, y)) 0) := by
    refine line_rep_of_weak (u := fun q => u (pt q)) (p := fun q => p (pt q) 0)
      (lt_add_of_pos_right α hl) (hrbox ▸ hu) (hrbox ▸ hpc 0) (fun η ζ hη hζ => ?_)
    rw [← hrbox]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)) (htest η ζ hη hζ 0)
    dsimp only
    rw [(tensor_fderiv (hη.contDiff.differentiable (by simp))
      (hζ.contDiff.differentiable (by simp)) (pt q)).1]
    rfl
  have ver : (∃ c : ℝ → ℝ, Measurable c ∧ ∀ᵐ x ∂volume.restrict (Ioo α (α + l)),
        ∀ᵐ y ∂volume.restrict (Ioo β (β + l)),
          u (pt (x, y)) = c x + ∫ t in β..y, p (pt (x, t)) 1) ∧
      ∀ᵐ x ∂volume.restrict (Ioo α (α + l)),
        LineAC β (β + l) (fun y => u (pt (x, y))) (fun y => p (pt (x, y)) 1) := by
    have hsw : MeasurePreserving Prod.swap
        ((volume.restrict (Ioo β (β + l))).prod (volume.restrict (Ioo α (α + l))))
        (volume.restrict (box α β l)) := by
      rw [hrbox]
      exact Measure.measurePreserving_swap
    refine line_rep_of_weak (u := fun q => u (pt q.swap)) (p := fun q => p (pt q.swap) 1)
      (lt_add_of_pos_right β hl) (hu.comp_measurePreserving hsw)
      ((hpc 1).comp_measurePreserving hsw) (fun η ζ hη hζ => ?_)
    have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    have e1 := hsw.integral_comp hemb (fun q => u (pt q) *
      fderiv ℝ (fun x : Plane => ζ (x 0) * η (x 1)) (pt q) (EuclideanSpace.single 1 1))
    have e2 := hsw.integral_comp hemb (fun q => p (pt q) 1 * (ζ q.1 * η q.2))
    have key := htest ζ η hζ hη 1
    rw [← e1, ← e2] at key
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
      (key.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun q => ?_))))
    · dsimp only
      rw [(tensor_fderiv (hζ.contDiff.differentiable (by simp))
        (hη.contDiff.differentiable (by simp)) (pt q.swap)).2, pt_apply_zero, pt_apply_one,
        Prod.fst_swap, Prod.snd_swap, mul_comm (deriv η q.1)]
    · dsimp only
      rw [Prod.fst_swap, Prod.snd_swap, mul_comm (ζ q.2)]
  exact ⟨⟨hu, hpc 0, hpc 1, hor.2, ver.2⟩, hor.1, ver.1⟩

end PlanarASD.Means

namespace PlanarASD

open Means

/-- A function in `H¹` of a square is absolutely continuous on almost every line. -/
theorem H1Slices.proof : H1Slices.Stmt := by
  intro z l hl u p h
  obtain ⟨-, ⟨c, hcm, hc⟩, ⟨d, hdm, hd⟩⟩ := sqH1_of_isH1 hl h
  have hmp := measurePreserving_pt_box z l
  have hae : ∀ {P : Plane → Prop},
      (∀ᵐ q ∂volume.restrict (box (z 0 - l / 2) (z 1 - l / 2) l), P (pt q)) →
      ∀ᵐ x ∂volume.restrict (openSquare z l), P x := by
    intro P hP
    rw [← hmp.map_eq]
    exact (MeasurableEmbedding.ae_map_iff measurableEmbedding_pt).2 hP
  have hbox := restrict_box (z 0 - l / 2) (z 1 - l / 2) l
  -- measurability of the two sides on the square, to use Fubini
  set u' := h.memLp.aestronglyMeasurable.mk u
  set p' := h.gradMemLp.aestronglyMeasurable.mk p
  have hue : u =ᵐ[volume.restrict (openSquare z l)] u' :=
    h.memLp.aestronglyMeasurable.ae_eq_mk
  have hpe : p =ᵐ[volume.restrict (openSquare z l)] p' :=
    h.gradMemLp.aestronglyMeasurable.ae_eq_mk
  have hu'm : Measurable u' := h.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp'm : Measurable p' := h.gradMemLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hptm : Measurable pt := measurableEmbedding_pt.measurable
  have huq : ∀ᵐ q ∂volume.restrict (box (z 0 - l / 2) (z 1 - l / 2) l),
      u (pt q) = u' (pt q) := hmp.quasiMeasurePreserving.ae hue
  have hpq : ∀ᵐ q ∂volume.restrict (box (z 0 - l / 2) (z 1 - l / 2) l),
      p (pt q) = p' (pt q) := hmp.quasiMeasurePreserving.ae hpe
  rw [hbox] at huq hpq
  have hsw : ∀ {P : ℝ × ℝ → Prop},
      (∀ᵐ q ∂(volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))).prod
        (volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))), P q) →
      ∀ᵐ y ∂volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l)),
        ∀ᵐ x ∂volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l)), P (x, y) := by
    intro P hP
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP)
  -- the integrals along lines of `p` and of its measurable version agree
  have hint₀ : ∀ᵐ q ∂(volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))).prod
      (volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))),
      ∫ t in (z 0 - l / 2)..q.1, p (pt (t, q.2)) 0 =
        ∫ t in (z 0 - l / 2)..q.1, p' (pt (t, q.2)) 0 := by
    have : ∀ᵐ y ∂volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l)),
        ∀ x ∈ Ioo (z 0 - l / 2) (z 0 - l / 2 + l),
          ∫ t in (z 0 - l / 2)..x, p (pt (t, y)) 0 =
            ∫ t in (z 0 - l / 2)..x, p' (pt (t, y)) 0 := by
      filter_upwards [hsw hpq] with y hy x hx
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hx.1.le]
      exact ae_restrict_of_ae_restrict_of_subset (t := Ioo (z 0 - l / 2) (z 0 - l / 2 + l))
        (fun t ht => ⟨ht.1, ht.2.trans_lt hx.2⟩)
        (hy.mono fun t ht => congrArg (fun v : Plane => v 0) ht)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae this,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioo
          (a := z 0 - l / 2) (b := z 0 - l / 2 + l)))] with q h1 h2
    exact h1 q.1 h2
  have hint₁ : ∀ᵐ q ∂(volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))).prod
      (volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))),
      ∫ t in (z 1 - l / 2)..q.2, p (pt (q.1, t)) 1 =
        ∫ t in (z 1 - l / 2)..q.2, p' (pt (q.1, t)) 1 := by
    have : ∀ᵐ x ∂volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l)),
        ∀ y ∈ Ioo (z 1 - l / 2) (z 1 - l / 2 + l),
          ∫ t in (z 1 - l / 2)..y, p (pt (x, t)) 1 =
            ∫ t in (z 1 - l / 2)..y, p' (pt (x, t)) 1 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hpq] with x hx y hy
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hy.1.le]
      exact ae_restrict_of_ae_restrict_of_subset (t := Ioo (z 1 - l / 2) (z 1 - l / 2 + l))
        (fun t ht => ⟨ht.1, ht.2.trans_lt hy.2⟩)
        (hx.mono fun t ht => congrArg (fun v : Plane => v 1) ht)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae this,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioo
          (a := z 1 - l / 2) (b := z 1 - l / 2 + l)))] with q h1 h2
    exact h1 q.2 h2
  constructor
  · refine ⟨c, hcm, hae ?_⟩
    have hm : MeasurableSet {q : ℝ × ℝ | u' (pt q) =
        c q.2 + ∫ t in (z 0 - l / 2)..q.1, p' (pt (t, q.2)) 0} := by
      refine measurableSet_eq_fun (hu'm.comp hptm) ((hcm.comp measurable_snd).add ?_)
      have hf : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) =>
          p' (pt (t, q.2)) 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
          (hp'm.comp (hptm.comp (measurable_snd.prodMk
            (measurable_snd.comp measurable_fst))))).stronglyMeasurable
      have h1 : Measurable fun q : ℝ × ℝ =>
          ∫ t in Ioc (z 0 - l / 2) q.1, p' (pt (t, q.2)) 0 := by
        have : StronglyMeasurable fun q : ℝ × ℝ =>
            ∫ t, {w : (ℝ × ℝ) × ℝ | z 0 - l / 2 < w.2 ∧ w.2 ≤ w.1.1}.indicator
              (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) => p' (pt (t, q.2)) 0) (q, t) :=
          (hf.indicator ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_fst.comp measurable_fst)))).integral_prod_right'
        refine (congrArg Measurable (funext fun q => ?_)).mpr this.measurable
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      have h2 : Measurable fun q : ℝ × ℝ =>
          ∫ t in Ioc q.1 (z 0 - l / 2), p' (pt (t, q.2)) 0 := by
        have : StronglyMeasurable fun q : ℝ × ℝ =>
            ∫ t, {w : (ℝ × ℝ) × ℝ | w.1.1 < w.2 ∧ w.2 ≤ z 0 - l / 2}.indicator
              (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) => p' (pt (t, q.2)) 0) (q, t) :=
          (hf.indicator ((measurableSet_lt (measurable_fst.comp measurable_fst)
            measurable_snd).inter
              (measurableSet_le measurable_snd measurable_const))).integral_prod_right'
        refine (congrArg Measurable (funext fun q => ?_)).mpr this.measurable
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      exact h1.sub h2
    have h' : ∀ᵐ q ∂(volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))).prod
        (volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))),
        u' (pt q) = c q.2 + ∫ t in (z 0 - l / 2)..q.1, p' (pt (t, q.2)) 0 := by
      have hsm : ∀ᵐ w ∂(volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))).prod
          (volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))),
          u' (pt w.swap) = c w.swap.2 +
            ∫ t in (z 0 - l / 2)..w.swap.1, p' (pt (t, w.swap.2)) 0 := by
        refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
        · exact measurable_swap hm
        filter_upwards [hc, hsw huq, hsw hint₀] with y h1 h2 h3
        filter_upwards [h1, h2, h3] with x hx hux hix
        dsimp only [Prod.swap_prod_mk] at hix ⊢
        rw [← hux, hx, hix]
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsm
    rw [hbox]
    filter_upwards [h', huq, hint₀] with q h1 h2 h3
    simp only [← pt_eq_vec, pt_apply_zero, pt_apply_one]
    rw [h2, h1, h3]
  · refine ⟨d, hdm, hae ?_⟩
    have hm : MeasurableSet {q : ℝ × ℝ | u' (pt q) =
        d q.1 + ∫ t in (z 1 - l / 2)..q.2, p' (pt (q.1, t)) 1} := by
      refine measurableSet_eq_fun (hu'm.comp hptm) ((hdm.comp measurable_fst).add ?_)
      have hf : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) =>
          p' (pt (q.1, t)) 1) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp
          (hp'm.comp (hptm.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd)))).stronglyMeasurable
      have h1 : Measurable fun q : ℝ × ℝ =>
          ∫ t in Ioc (z 1 - l / 2) q.2, p' (pt (q.1, t)) 1 := by
        have : StronglyMeasurable fun q : ℝ × ℝ =>
            ∫ t, {w : (ℝ × ℝ) × ℝ | z 1 - l / 2 < w.2 ∧ w.2 ≤ w.1.2}.indicator
              (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) => p' (pt (q.1, t)) 1) (q, t) :=
          (hf.indicator ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_snd.comp measurable_fst)))).integral_prod_right'
        refine (congrArg Measurable (funext fun q => ?_)).mpr this.measurable
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      have h2 : Measurable fun q : ℝ × ℝ =>
          ∫ t in Ioc q.2 (z 1 - l / 2), p' (pt (q.1, t)) 1 := by
        have : StronglyMeasurable fun q : ℝ × ℝ =>
            ∫ t, {w : (ℝ × ℝ) × ℝ | w.1.2 < w.2 ∧ w.2 ≤ z 1 - l / 2}.indicator
              (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) => p' (pt (q.1, t)) 1) (q, t) :=
          (hf.indicator ((measurableSet_lt (measurable_snd.comp measurable_fst)
            measurable_snd).inter
              (measurableSet_le measurable_snd measurable_const))).integral_prod_right'
        refine (congrArg Measurable (funext fun q => ?_)).mpr this.measurable
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      exact h1.sub h2
    have h' : ∀ᵐ q ∂(volume.restrict (Ioo (z 0 - l / 2) (z 0 - l / 2 + l))).prod
        (volume.restrict (Ioo (z 1 - l / 2) (z 1 - l / 2 + l))),
        u' (pt q) = d q.1 + ∫ t in (z 1 - l / 2)..q.2, p' (pt (q.1, t)) 1 := by
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [hd, Measure.ae_ae_of_ae_prod huq,
        Measure.ae_ae_of_ae_prod hint₁] with x h1 h2 h3
      filter_upwards [h1, h2, h3] with y hy huy hiy
      rw [← huy, hy, hiy]
    rw [hbox]
    filter_upwards [h', huq, hint₁] with q h1 h2 h3
    simp only [← pt_eq_vec, pt_apply_zero, pt_apply_one]
    rw [h2, h1, h3]

end PlanarASD

end
