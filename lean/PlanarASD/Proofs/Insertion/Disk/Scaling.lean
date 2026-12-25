module

public import PlanarASD.Defs.Sites
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyStream
import PlanarASD.Proofs.Gauss.Kernels.FieldLaw

/-! # The law of the part of the field that is replaced

For `OneDisk` (§10.5): "its law does not depend on `y` and `R`", and the same computation for the
shells near the centre, proof of Lemma 10.7. The change of the noise point is that of `ShellsLaw`
(Lemma 4.1), here for a part of the noise that need not consist of whole shells. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD.OneDisk

/-- The change of the noise point that belongs to `x ↦ z + 3 ^ n x`. -/
@[expose] noncomputable def move (n : ℤ) (z : Plane) (p : NoisePoint) : NoisePoint :=
  (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ n * scale p)⁻¹ • z)

private theorem measurePreserving_move (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ)
    (z : Plane) : MeasurePreserving (move n z) (noiseMeasure μ) (noiseMeasure μ) := by
  have h1 : MeasurePreserving (fun j : ℤ => j + n) Measure.count Measure.count :=
    measurePreserving_add_right _ n
  have hs : ∀ j : ℤ, Measurable fun u : ℝ => ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z := fun j => by
    fun_prop
  refine h1.skew_product (g := fun (j : ℤ) (q : ℝ × Plane) =>
    (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) ?_
    (Filter.Eventually.of_forall fun j => ?_)
  · refine measurable_from_prod_countable_right fun j => ?_
    exact measurable_fst.prodMk (measurable_snd.add ((hs j).comp measurable_fst))
  · have h2 : MeasurePreserving (fun q : ℝ × Plane =>
        (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) (μ.prod volume)
        (μ.prod volume) :=
      (MeasurePreserving.id μ).skew_product
        (g := fun u y => y + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z)
        (measurable_snd.add ((hs j).comp measurable_fst))
        (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
    exact h2.map_eq

theorem scale_move (n : ℤ) (z : Plane) (p : NoisePoint) :
    scale (move n z p) = 3 ^ n * scale p := by
  simp only [scale, move]
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring

/-- The law of a part of the shells after a dilation by `3 ^ n` and a translation. -/
theorem map_zoom {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ)
    {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NoiseSpace μ → Ω → ℝ} (hW : IsIsonormal W P) (n : ℤ) (z : Plane) {S S' : Set NoisePoint}
    (hS : ∀ p : NoisePoint, 0 < scale p → (move n z p ∈ S ↔ p ∈ S')) {Y Y' : Ω → C(Plane, ℝ)}
    (hY : IsFieldOf (partKernel S (shellKernel γ φ)) W P Y)
    (hY' : IsFieldOf (partKernel S' (shellKernel γ φ)) W P Y') :
    P.map (fun ω => zoom γ z ((3 : ℝ) ^ n) (Y ω)) = P.map Y' := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hF := hY.affine hW (((3 : ℝ) ^ n) ^ (-γ)) ⟨fun x : Plane => z + (3 : ℝ) ^ n • x, by fun_prop⟩
  refine FieldLaw.proof μ Ω Ω P P W W hW hW _ _ _ Y' hF hY' fun x y => ?_
  have hT := measurePreserving_move μ n z
  have hker : ∀ x : Plane, ∀ᵐ p ∂noiseMeasure μ,
      ((3 : ℝ) ^ n) ^ (-γ) * partKernel S (shellKernel γ φ) (z + (3 : ℝ) ^ n • x)
        (move n z p) = partKernel S' (shellKernel γ φ) x p := by
    intro x
    filter_upwards [hμ.ae_mem] with p hp
    have hs : 0 < scale p := mul_pos (by positivity) (by linarith [hp.1])
    have hk : ((3 : ℝ) ^ n) ^ (-γ) * shellKernel γ φ (z + (3 : ℝ) ^ n • x) (move n z p) =
        shellKernel γ φ x p := by
      have e1 : (3 ^ n * scale p)⁻¹ • (z + (3 : ℝ) ^ n • x) - (move n z p).2.2 =
          (scale p)⁻¹ • x - p.2.2 := by
        simp only [move, smul_add, smul_smul]
        rw [show (3 ^ n * scale p)⁻¹ * (3 : ℝ) ^ n = (scale p)⁻¹ by field_simp]
        abel
      rw [shellKernel, scale_move, e1, Real.mul_rpow h3.le hs.le, shellKernel, ← mul_assoc,
        ← mul_assoc, ← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero, one_mul]
    by_cases hJ : p ∈ S'
    · rw [partKernel, partKernel, indicator_of_mem ((hS p hs).2 hJ), indicator_of_mem hJ, hk]
    · rw [partKernel, partKernel, indicator_of_notMem fun h => hJ ((hS p hs).1 h),
        indicator_of_notMem hJ, mul_zero]
  have hm := ((hF.memLp x).integrable_mul (hF.memLp y)).aestronglyMeasurable
  nth_rw 1 [← hT.map_eq]
  rw [integral_map hT.aemeasurable (by rw [hT.map_eq]; exact hm)]
  refine integral_congr_ae ?_
  filter_upwards [hker x, hker y] with p hx hy
  exact congrArg₂ (· * ·) hx hy

/-- **§10.5**: the law of `Y_{y,R}` does not depend on `y` and `R`. -/
theorem map_replaced {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ)
    {γ lam ρ₀ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NoiseSpace μ → Ω → ℝ} {ψ : Ω → C(Plane, ℝ)} {Y : Plane → ℝ → Ω → C(Plane, ℝ)}
    (h : IsSiteModel φ μ γ lam ρ₀ P W ψ Y) (y : Plane) {R : ℝ} (hR : IsTriadic R) :
    P.map (fun ω => zoom γ y R (Y y R ω)) = P.map (Y 0 1) := by
  obtain ⟨n, rfl⟩ := hR
  refine map_zoom hμ h.isonormal n y (fun p _ => ?_) (h.part y _) (h.part 0 1)
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hs : 0 < 3 ^ n * scale p := by positivity
  have e : physicalPoint (move n y p) = y + (3 : ℝ) ^ n • physicalPoint p := by
    rw [physicalPoint, scale_move, move, physicalPoint, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, add_comm]
  simp only [replacedNoise, mem_ofPred_eq, Metric.mem_ball]
  rw [e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h3.le,
    dist_zero_right, mul_comm ((3 : ℝ) ^ n), mul_lt_mul_iff_left₀ h3, move,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_le_mul_iff_left₀ h3, mul_one, mul_one]

end PlanarASD.OneDisk
