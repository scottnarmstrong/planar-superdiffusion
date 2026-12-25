module

public import PlanarASD.Proofs.PDE.Means.Coords
public import PlanarASD.Proofs.PDE.Means.Tensor
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Tool for `H1Slices.Stmt` (used in the proof of Proposition 3.4): a function of `H¹` of a square
is, on almost every horizontal and on almost every vertical line, the integral of its
derivative, up to the ends of the line. -/

@[expose] public section

open MeasureTheory Set Filter

namespace PlanarASD.Means

/-- `f` is on `(a, b)` almost everywhere a primitive of the integrable function `g`. -/
def LineAC (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  IntegrableOn g (Ioo a b) ∧
    ∃ c, ∀ᵐ x ∂volume.restrict (Ioo a b), f x = c + ∫ t in a..x, g t

lemma LineAC.intervalIntegrable {a b : ℝ} {f g : ℝ → ℝ} (h : LineAC a b f g) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : IntervalIntegrable g volume x y := by
  have hab : a ≤ b := hx.1.trans hx.2
  have h1 : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact h.1
  exact h1.mono_set (by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hx hy)

/-- A line representation restricts to subintervals. -/
lemma LineAC.mono {a b a' b' : ℝ} {f g : ℝ → ℝ} (h : LineAC a b f g) (ha : a ≤ a')
    (hab : a' ≤ b') (hb : b' ≤ b) : LineAC a' b' f g := by
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  refine ⟨h.1.mono_set hsub, ?_⟩
  obtain ⟨c, hc⟩ := h.2
  refine ⟨c + ∫ t in a..a', g t, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hc,
    ae_restrict_mem measurableSet_Ioo] with x hx hxm
  have ha'b : a' ∈ Icc a b := ⟨ha, hab.trans hb⟩
  have hx' : x ∈ Icc a b := Ioo_subset_Icc_self (hsub hxm)
  have haa : a ∈ Icc a b := ⟨le_rfl, (ha.trans hab).trans hb⟩
  rw [hx, add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable haa ha'b) (h.intervalIntegrable ha'b hx')]

/-- Integration by parts on a line against a weight whose integral vanishes. -/
theorem LineAC.integral_mul {a b : ℝ} (hab : a ≤ b) {f g w : ℝ → ℝ} (h : LineAC a b f g)
    (hw : IntegrableOn w (Ioo a b)) (hw0 : ∫ x in Ioo a b, w x = 0) :
    ∫ x in Ioo a b, w x * f x = -∫ t in Ioo a b, (∫ s in a..t, w s) * g t := by
  obtain ⟨c, hc⟩ := h.2
  set μ := volume.restrict (Ioo a b) with hμ
  have hwg : Integrable (fun q : ℝ × ℝ => w q.1 * g q.2) (μ.prod μ) :=
    Integrable.mul_prod hw h.1
  set F : ℝ × ℝ → ℝ := {q | q.2 < q.1}.indicator (fun q => w q.1 * g q.2) with hF
  have hFi : Integrable F (μ.prod μ) :=
    hwg.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hleft : ∀ x ∈ Ioo a b, ∫ t, F (x, t) ∂μ = w x * ∫ t in a..x, g t := by
    intro x hx
    have hfun : (fun t => F (x, t)) = (Iio x).indicator (fun t => w x * g t) := by
      funext t
      simp [hF, indicator_apply]
    rw [hfun, integral_indicator measurableSet_Iio, hμ,
      Measure.restrict_restrict measurableSet_Iio, integral_const_mul,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    congr 2
    rw [inter_comm, Ioo_inter_Iio, min_eq_right hx.2.le]
  have hright : ∀ t ∈ Ioo a b, ∫ x, F (x, t) ∂μ = -((∫ s in a..t, w s) * g t) := by
    intro t ht
    have hfun : (fun x => F (x, t)) = (Ioi t).indicator (fun x => w x * g t) := by
      funext x
      simp [hF, indicator_apply]
    have hIab : IntervalIntegrable w volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hw
    have h1 : IntervalIntegrable w volume a t := hIab.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_right ht.2.le)
    have h2 : IntervalIntegrable w volume t b := hIab.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.2.le]
      exact Icc_subset_Icc_left ht.1.le)
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, hw0] at hsum
    have htb : ∫ x in Ioo t b, w x = -∫ s in a..t, w s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
      linarith
    rw [hfun, integral_indicator measurableSet_Ioi, hμ,
      Measure.restrict_restrict measurableSet_Ioi, integral_mul_const]
    rw [show Ioi t ∩ Ioo a b = Ioo t b by
      rw [inter_comm, Ioo_inter_Ioi, max_eq_right ht.1.le]]
    rw [htb, neg_mul]
  have hswap : ∫ x, ∫ t, F (x, t) ∂μ ∂μ = ∫ t, ∫ x, F (x, t) ∂μ ∂μ :=
    integral_integral_swap (f := fun x t => F (x, t)) hFi
  have hL : ∫ x, ∫ t, F (x, t) ∂μ ∂μ = ∫ x, w x * (∫ t in a..x, g t) ∂μ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hleft)
  have hR : ∫ t, ∫ x, F (x, t) ∂μ ∂μ = -∫ t, (∫ s in a..t, w s) * g t ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hright)
  rw [← hR, ← hswap, hL]
  have hint : Integrable (fun x => w x * ∫ t in a..x, g t) μ :=
    hFi.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono hleft)
  have h1 : ∫ x, w x * f x ∂μ = ∫ x, (w x * c + w x * ∫ t in a..x, g t) ∂μ :=
    integral_congr_ae (hc.mono fun x hx => by dsimp only; rw [hx, mul_add])
  rw [h1, integral_add (Integrable.mul_const hw c) hint, integral_mul_const, hw0, zero_mul,
    zero_add]

/-- The line representation from the weak derivative on a rectangle, for measurable data. -/
theorem exists_line_rep {a b d e : ℝ} (hab : a < b) {u p : ℝ × ℝ → ℝ}
    (hum : StronglyMeasurable u) (hpm : StronglyMeasurable p)
    (hu : Integrable u ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))))
    (hp : Integrable p ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))))
    (h : ∀ η ζ, IsTest1 a b η → IsTest1 d e ζ →
      ∫ q, u q * (deriv η q.1 * ζ q.2)
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))) =
        -∫ q, p q * (η q.1 * ζ q.2)
          ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e)))) :
    ∃ c : ℝ → ℝ, Measurable c ∧
      ∀ᵐ y ∂volume.restrict (Ioo d e), ∀ᵐ x ∂volume.restrict (Ioo a b),
        u (x, y) = c y + ∫ t in a..x, p (t, y) := by
  set μ := volume.restrict (Ioo a b) with hμ
  set ν := volume.restrict (Ioo d e) with hν
  set v : ℝ × ℝ → ℝ := fun q => ∫ t, (Iic q.1).indicator (fun t => p (t, q.2)) t ∂μ with hv
  have hvm : StronglyMeasurable v := by
    have hm : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
        {z : (ℝ × ℝ) × ℝ | z.2 ≤ z.1.1}.indicator (fun z => p (z.2, z.1.2)) z) :=
      (hpm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact hm.integral_prod_right' (ν := μ)
  have hvrep : ∀ x ∈ Ioo a b, ∀ y, v (x, y) = ∫ t in a..x, p (t, y) := by
    intro x hx y
    rw [hv]
    dsimp only
    rw [integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic,
      intervalIntegral.integral_of_le hx.1.le]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt hx.2⟩⟩
  have hpa : Integrable (fun y => ∫ t, ‖p (t, y)‖ ∂μ) ν := hp.norm.integral_prod_right
  have hvi : Integrable v (μ.prod ν) := by
    have hdom : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * ∫ t, ‖p (t, q.2)‖ ∂μ) (μ.prod ν) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) hpa
    have hsec : ∀ᵐ q ∂(μ.prod ν), Integrable (fun t => p (t, q.2)) μ :=
      Measure.quasiMeasurePreserving_snd.ae hp.prod_left_ae
    refine hdom.mono' hvm.aestronglyMeasurable (hsec.mono fun q hq => ?_)
    rw [one_mul, hv]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hq.norm
      (Eventually.of_forall fun t => norm_indicator_le_norm_self _ _)
  set w : ℝ × ℝ → ℝ := fun q => u q - v q with hw
  have hwi : Integrable w (μ.prod ν) := hu.sub hvi
  have hwm : StronglyMeasurable w := hum.sub hvm
  have hbdd : ∀ {φ ψ : ℝ → ℝ}, Continuous φ → Continuous ψ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
      (∃ D, ∀ x, ‖ψ x‖ ≤ D) → ∀ {f : ℝ × ℝ → ℝ}, Integrable f (μ.prod ν) →
      Integrable (fun q => f q * (φ q.1 * ψ q.2)) (μ.prod ν) := by
    rintro φ ψ hφ hψ ⟨C, hC⟩ ⟨D, hD⟩ f hf
    refine integrable_mul_bdd hf ((hφ.comp continuous_fst).mul
      (hψ.comp continuous_snd)).aestronglyMeasurable (C := C * D) fun q => ?_
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC q.1))
  have hzero : ∀ η ζ, IsTest1 a b η → IsTest1 d e ζ →
      ∫ q, w q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) = 0 := by
    intro η ζ hη hζ
    have hη' : Continuous (deriv η) := hη.contDiff.continuous_deriv (by simp)
    have hη'b : ∃ C, ∀ x, ‖deriv η x‖ ≤ C := hη.compact.deriv.exists_bound_of_continuous hη'
    have i1 := hbdd hη' hζ.continuous hη'b hζ.bounded hu
    have i2 := hbdd hη' hζ.continuous hη'b hζ.bounded hvi
    have i3 := hbdd hη.continuous hζ.continuous hη.bounded hζ.bounded hp
    have hsplit : ∫ q, w q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) =
        ∫ q, u q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) -
          ∫ q, v q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun q => by simp only [hw]; ring)
    have hvint : ∫ q, v q * (deriv η q.1 * ζ q.2) ∂(μ.prod ν) =
        -∫ q, p q * (η q.1 * ζ q.2) ∂(μ.prod ν) := by
      rw [integral_prod_symm _ i2, integral_prod_symm _ i3, ← integral_neg]
      refine integral_congr_ae (hp.prod_left_ae.mono fun y hy => ?_)
      have hAC : LineAC a b (fun x => v (x, y)) (fun t => p (t, y)) :=
        ⟨hy, 0, (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
          rw [zero_add]; exact hvrep x hx y⟩
      have hdi : IntegrableOn (deriv η) (Ioo a b) :=
        (hη'.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
      have hprim : ∀ t, ∫ s in a..t, deriv η s = η t := by
        intro t
        rw [intervalIntegral.integral_deriv_eq_sub
          (fun s _ => (hη.contDiff.differentiable (by simp)).differentiableAt)
          (hη'.intervalIntegrable _ _),
          hη.eq_zero_of_notMem (x := a) (fun h => lt_irrefl a h.1), sub_zero]
      have hd0 : ∫ x in Ioo a b, deriv η x = 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, hprim,
          hη.eq_zero_of_notMem (x := b) (fun h => lt_irrefl b h.2)]
      have ibp := hAC.integral_mul hab.le hdi hd0
      simp only [hprim] at ibp
      have e1 : ∫ x, v (x, y) * (deriv η x * ζ y) ∂μ =
          (∫ x, deriv η x * v (x, y) ∂μ) * ζ y := by
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have e2 : ∫ x, p (x, y) * (η x * ζ y) ∂μ = (∫ x, η x * p (x, y) ∂μ) * ζ y := by
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      dsimp only
      rw [e1, e2, hμ, ibp, neg_mul]
    rw [hsplit, hvint, h η ζ hη hζ, sub_self]
  obtain ⟨ρ, hρ, hρ1⟩ := exists_isTest1_integral_eq_one hab
  set c : ℝ → ℝ := fun y => ∫ x, w (x, y) * ρ x ∂μ with hc
  have hcm : StronglyMeasurable c := by
    have hm : StronglyMeasurable (fun z : ℝ × ℝ => w (z.2, z.1) * ρ z.2) :=
      (hwm.comp_measurable (measurable_snd.prodMk measurable_fst)).mul
        (hρ.continuous.comp continuous_snd).stronglyMeasurable
    exact hm.integral_prod_right' (ν := μ)
  have hwρ : Integrable (fun q => w q * ρ q.1) (μ.prod ν) := by
    have := hbdd hρ.continuous (continuous_const (y := (1 : ℝ))) hρ.bounded
      ⟨1, fun _ => by simp⟩ hwi
    simpa using this
  have hci : Integrable c ν := hwρ.integral_prod_right
  have hcq : Integrable (fun q : ℝ × ℝ => c q.2) (μ.prod ν) := by
    have := Integrable.mul_prod (integrable_const (μ := μ) (1 : ℝ)) hci
    simpa using this
  have hg : (fun q => w q - c q.2) =ᵐ[μ.prod ν] 0 := by
    refine ae_eq_zero_of_tensor (hwi.sub hcq) fun ψ ζ hψ hζ => ?_
    set m : ℝ := ∫ x, ψ x with hm
    set χ : ℝ → ℝ := fun x => ψ x - m * ρ x with hχ
    have hχt : IsTest1 a b χ := by
      refine ⟨hψ.contDiff.sub (contDiff_const.mul hρ.contDiff),
        hψ.compact.sub (hρ.compact.mul_left), ?_⟩
      refine (tsupport_sub ψ (fun x => m * ρ x)).trans (union_subset hψ.support ?_)
      exact (tsupport_mul_subset_right (f := fun _ => m) (g := ρ)).trans hρ.support
    have hχ0 : ∫ x, χ x = 0 := by
      have i1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψ.compact
      have i2 : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρ.compact
      rw [hχ, integral_sub i1 (i2.const_mul m), integral_const_mul, hρ1, ← hm, mul_one, sub_self]
    obtain ⟨hηt, hηd⟩ := hχt.primitive hab hχ0
    have h0 := hzero _ ζ hηt hζ
    rw [hηd] at h0
    have j1 := hbdd hψ.continuous hζ.continuous hψ.bounded hζ.bounded hwi
    have j2 := hbdd hρ.continuous hζ.continuous hρ.bounded hζ.bounded hwi
    have j3 := hbdd hψ.continuous hζ.continuous hψ.bounded hζ.bounded hcq
    have hA : ∫ q, w q * (ψ q.1 * ζ q.2) ∂(μ.prod ν) =
        m * ∫ q, w q * (ρ q.1 * ζ q.2) ∂(μ.prod ν) := by
      rw [← sub_eq_zero, ← integral_const_mul, ← integral_sub j1 (j2.const_mul m), ← h0]
      exact integral_congr_ae (Eventually.of_forall fun q => by simp only [hχ]; ring)
    have hB : ∫ q, c q.2 * (ψ q.1 * ζ q.2) ∂(μ.prod ν) =
        m * ∫ q, w q * (ρ q.1 * ζ q.2) ∂(μ.prod ν) := by
      have e1 : ∫ q, c q.2 * (ψ q.1 * ζ q.2) ∂(μ.prod ν) =
          (∫ x, ψ x ∂μ) * ∫ y, c y * ζ y ∂ν := by
        rw [← integral_prod_mul]
        exact integral_congr_ae (Eventually.of_forall fun q => by ring)
      have e2 : ∫ x, ψ x ∂μ = m := by
        rw [hm, hμ, setIntegral_eq_integral_of_forall_compl_eq_zero]
        exact fun x hx => hψ.eq_zero_of_notMem hx
      have e3 : ∫ y, c y * ζ y ∂ν = ∫ q, w q * (ρ q.1 * ζ q.2) ∂(μ.prod ν) := by
        rw [integral_prod_symm _ j2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hc]
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [e1, e2, e3]
    have : ∫ q, (w q - c q.2) * (ψ q.1 * ζ q.2) ∂(μ.prod ν) =
        ∫ q, w q * (ψ q.1 * ζ q.2) ∂(μ.prod ν) -
          ∫ q, c q.2 * (ψ q.1 * ζ q.2) ∂(μ.prod ν) := by
      rw [← integral_sub j1 j3]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [this, hA, hB, sub_self]
  refine ⟨c, hcm.measurable, ?_⟩
  have hswap : ∀ᵐ z ∂(ν.prod μ), w z.swap - c z.swap.2 = 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  filter_upwards [hy, ae_restrict_mem measurableSet_Ioo] with x hx hxm
  have : u (x, y) - v (x, y) - c y = 0 := hx
  rw [hvrep x hxm y] at this
  linarith

end PlanarASD.Means

end
