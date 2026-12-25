module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-! # The symmetries of the stream

Tool for §1.1: stationary increments with triadic scaling,
reflection and rotations. Each of them is an equality of covariance integrals, by a change of
variables in the noise, and then `FieldLaw.Stmt` gives the equality of the laws. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarASD.Invariance

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- A multiple of a difference of two vectors of the noise space. -/
theorem isonormal_smul_sub (hW : IsIsonormal W P) (c : ℝ) (a b : NoiseSpace μ) :
    W (c • (a - b)) =ᵐ[P] fun ω => c * (W a ω - W b ω) := by
  have h := Comparison.linear_ae hW ![c, -c] ![a, b]
  have e : c • (a - b) = ∑ i, (![c, -c] : Fin 2 → ℝ) i • (![a, b] : Fin 2 → NoiseSpace μ) i := by
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  rw [e]
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp [Fin.sum_univ_two]
  ring

omit [IsFiniteMeasure μ] in
/-- The density of `μ` is concentrated at positive scales. -/
theorem ae_pos_scale [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) :
    ∀ᵐ p ∂noiseMeasure μ, 0 < p.2.1 := by
  have h : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := mem_ae_iff.2 hμ.concentrated
  have h1 : ∀ᵐ q ∂μ.prod (volume : Measure Plane), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (h.mono fun u hu => lt_of_lt_of_le (by norm_num) hu.1)
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- Two fields of the same noise with the same covariance integrals have the same law. -/
private theorem map_eq_of_cov (hFL : FieldLaw.Stmt) [IsProbabilityMeasure P]
    (hW : IsIsonormal W P) {k k' : Plane → NoisePoint → ℝ} {ψ ψ' : Ω → C(Plane, ℝ)}
    (hψ : IsFieldOf k W P ψ) (hψ' : IsFieldOf k' W P ψ')
    (hcov : ∀ x y, ∫ p, k' x p * k' y p ∂noiseMeasure μ =
      ∫ p, k x p * k y p ∂noiseMeasure μ) :
    P.map ψ' = P.map ψ :=
  hFL μ Ω Ω P P W W hW hW k' k ψ' ψ hψ' hψ hcov

omit [IsFiniteMeasure μ] in
/-- A measure preserving change of variables of the noise does not change the covariance. -/
private theorem cov_comp {k k' : Plane → NoisePoint → ℝ} {T : NoisePoint → NoisePoint}
    (hT : MeasurePreserving T (noiseMeasure μ) (noiseMeasure μ))
    (hm : ∀ x, AEStronglyMeasurable (k' x) (noiseMeasure μ))
    (h : ∀ x, ∀ᵐ p ∂noiseMeasure μ, k' x (T p) = k x p) (x y : Plane) :
    ∫ p, k' x p * k' y p ∂noiseMeasure μ = ∫ p, k x p * k y p ∂noiseMeasure μ := by
  have h1 : ∫ p, k' x p * k' y p ∂noiseMeasure μ =
      ∫ p, k' x (T p) * k' y (T p) ∂noiseMeasure μ := by
    conv_lhs => rw [← hT.map_eq]
    refine integral_map (f := fun p => k' x p * k' y p) hT.aemeasurable ?_
    rw [hT.map_eq]
    exact (hm x).mul (hm y)
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [h x, h y] with p hx hy
  rw [hx, hy]

private theorem measurable_shift (z : Plane) (n : ℤ) :
    Measurable fun q : ℤ × ℝ × Plane =>
      (q.2.1, q.2.2 + ((3 : ℝ) ^ (q.1 + n) * q.2.1)⁻¹ • z) := by
  have h3 : Measurable fun q : ℤ × ℝ × Plane => (3 : ℝ) ^ (q.1 + n) :=
    (measurable_from_top (f := fun k : ℤ => (3 : ℝ) ^ (k + n))).comp measurable_fst
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add
      ((h3.mul (measurable_fst.comp measurable_snd)).inv.smul_const z))

/-- The change of variables for a translation by `z` and a scaling by `3 ^ n`. -/
private theorem measurePreserving_shift (z : Plane) (n : ℤ) :
    MeasurePreserving (fun p : NoisePoint =>
      (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ (p.1 + n) * p.2.1)⁻¹ • z))
      (noiseMeasure μ) (noiseMeasure μ) := by
  refine MeasurePreserving.skew_product (measurePreserving_add_right Measure.count n)
    (g := fun k (q : ℝ × Plane) => (q.1, q.2 + ((3 : ℝ) ^ (k + n) * q.1)⁻¹ • z))
    (measurable_shift z n) (Filter.Eventually.of_forall fun k => ?_)
  refine (MeasurePreserving.skew_product (MeasurePreserving.id μ)
    (g := fun u (y : Plane) => y + ((3 : ℝ) ^ (k + n) * u)⁻¹ • z) ?_
    (Filter.Eventually.of_forall fun u => map_add_right_eq_self volume _)).map_eq
  exact measurable_snd.add ((measurable_const.mul measurable_fst).inv.smul_const z)

/-- Stationary increments and triadic scaling. -/
theorem map_rebase (hFL : FieldLaw.Stmt) [IsProbabilityMeasure P] (hW : IsIsonormal W P)
    {φ : Plane → ℝ} (hμ : IsScaleMeasure μ) {γ : ℝ}
    {ψ : Ω → C(Plane, ℝ)} (hψ : IsFieldOf (streamKernel γ φ) W P ψ) (z : Plane) (n : ℤ) :
    P.map (fun ω => rebase γ z ((3 : ℝ) ^ n) (ψ ω)) = P.map ψ := by
  set r : ℝ := (3 : ℝ) ^ n with hr
  have hr0 : 0 < r := zpow_pos (by norm_num) n
  set k' : Plane → NoisePoint → ℝ := fun x p =>
    r ^ (-γ) * (streamKernel γ φ (z + r • x) p - streamKernel γ φ z p) with hk'
  have hev : ∀ x, ∃ g : NoiseSpace μ, g =ᵐ[noiseMeasure μ] k' x ∧
      (fun ω => rebase γ z r (ψ ω) x) =ᵐ[P] W g := by
    intro x
    obtain ⟨g1, h1, h1'⟩ := hψ.eval (z + r • x)
    obtain ⟨g2, h2, h2'⟩ := hψ.eval z
    refine ⟨r ^ (-γ) • (g1 - g2), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul (r ^ (-γ)) (g1 - g2), Lp.coeFn_sub g1 g2, h1, h2]
        with p a b c d
      rw [a, Pi.smul_apply, b, Pi.sub_apply, c, d, smul_eq_mul]
    · filter_upwards [isonormal_smul_sub hW (r ^ (-γ)) g1 g2, h1', h2'] with ω a b c
      rw [a, ← b, ← c]
      rfl
  have hψ' : IsFieldOf k' W P fun ω => rebase γ z r (ψ ω) := by
    refine ⟨?_, hev⟩
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (((continuous_eval_const (z + r • x)).measurable.comp hψ.measurable).sub
      ((continuous_eval_const z).measurable.comp hψ.measurable)).const_mul _
  refine map_eq_of_cov hFL hW hψ hψ' (cov_comp (measurePreserving_shift z n)
    (fun x => ?_) fun x => ?_)
  · obtain ⟨g, hg, -⟩ := hev x
    exact (Lp.aestronglyMeasurable g).congr hg
  filter_upwards [ae_pos_scale hμ] with p hp
  have h0 : 0 ≤ scale p := mul_nonneg (zpow_nonneg (by norm_num) _) hp.le
  set q : NoisePoint := (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ (p.1 + n) * p.2.1)⁻¹ • z) with hq
  have hs : scale q = r * scale p := by
    rw [hq, hr]
    simp only [scale]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  have hy : q.2.2 = p.2.2 + (r * scale p)⁻¹ • z := by
    rw [← hs]
    rfl
  have hsh : ∀ w : Plane, shellKernel γ φ (z + r • w) q = r ^ γ * shellKernel γ φ w p := by
    intro w
    have e : (r * scale p)⁻¹ • (z + r • w) - (p.2.2 + (r * scale p)⁻¹ • z) =
        (scale p)⁻¹ • w - p.2.2 := by
      rw [smul_add, smul_smul, show (r * scale p)⁻¹ * r = (scale p)⁻¹ by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr0.ne', mul_one]]
      abel
    simp only [shellKernel]
    rw [hs, hy, e, Real.mul_rpow hr0.le h0, mul_assoc]
  have h1 := hsh x
  have h2 := hsh 0
  rw [smul_zero, add_zero] at h2
  have h3 : r ^ (-γ) * r ^ γ = 1 := by
    rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  simp only [hk', streamKernel]
  rw [h1, h2]
  linear_combination (shellKernel γ φ x p - shellKernel γ φ 0 p) * h3

/-- The reflection `ψ ↦ -ψ`. -/
theorem map_neg (hFL : FieldLaw.Stmt) [IsProbabilityMeasure P] (hW : IsIsonormal W P)
    {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)} (hψ : IsFieldOf k W P ψ) :
    P.map (fun ω => -ψ ω) = P.map ψ := by
  have hψ' : IsFieldOf (fun x p => -k x p) W P fun ω => -ψ ω := by
    refine ⟨?_, fun x => ?_⟩
    · refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      exact ((continuous_eval_const x).measurable.comp hψ.measurable).neg
    obtain ⟨g, h1, h2⟩ := hψ.eval x
    refine ⟨-g, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_neg g, h1] with p a b
      rw [a, Pi.neg_apply, b]
    · filter_upwards [hW.neg_ae g, h2] with ω a b
      rw [a, ← b]
      rfl
  refine map_eq_of_cov hFL hW hψ hψ' fun x y => ?_
  simp only [neg_mul_neg]

/-- The rotations and reflections of the plane. -/
theorem map_isometry (hFL : FieldLaw.Stmt) [IsProbabilityMeasure P] (hW : IsIsonormal W P)
    {φ : Plane → ℝ} (hφ : IsKernel φ) {γ : ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsFieldOf (streamKernel γ φ) W P ψ) (U : Plane ≃ₗᵢ[ℝ] Plane) :
    P.map (fun ω => (ψ ω).comp (U.toContinuousLinearEquiv : C(Plane, Plane))) = P.map ψ := by
  set k' : Plane → NoisePoint → ℝ := fun x => streamKernel γ φ (U x) with hk'
  have hψ' : IsFieldOf k' W P fun ω =>
      (ψ ω).comp (U.toContinuousLinearEquiv : C(Plane, Plane)) := by
    refine ⟨?_, fun x => hψ.eval (U x)⟩
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (continuous_eval_const (U x)).measurable.comp hψ.measurable
  have hT : MeasurePreserving (fun p : NoisePoint => (p.1, p.2.1, U p.2.2))
      (noiseMeasure μ) (noiseMeasure μ) :=
    (MeasurePreserving.id Measure.count).prod
      ((MeasurePreserving.id μ).prod U.measurePreserving)
  refine map_eq_of_cov hFL hW hψ hψ' (cov_comp hT (fun x => ?_) fun x => ?_)
  · obtain ⟨g, hg, -⟩ := hψ.eval (U x)
    exact (Lp.aestronglyMeasurable g).congr hg
  refine Filter.Eventually.of_forall fun p => ?_
  have hr : ∀ v : Plane, φ (U v) = φ v := fun v => hφ.radial _ _ (U.norm_map v)
  have hsh : ∀ w : Plane, shellKernel γ φ (U w) (p.1, p.2.1, U p.2.2) =
      shellKernel γ φ w p := by
    intro w
    have e : (scale p)⁻¹ • U w - U p.2.2 = U ((scale p)⁻¹ • w - p.2.2) := by
      rw [map_sub, map_smul]
    change scale p ^ γ * φ ((scale p)⁻¹ • U w - U p.2.2) = _
    rw [e, hr]
    rfl
  have h0 := hsh 0
  rw [map_zero] at h0
  simp only [hk', streamKernel, hsh, h0]

end PlanarASD.Invariance
