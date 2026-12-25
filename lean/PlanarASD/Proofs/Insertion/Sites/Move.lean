module

public import PlanarASD.Defs.Field
import PlanarASD.Proofs.Field.AssemblyBasic

/-! # Moving the noise and centring a field

Two tools: the change of the noise point that belongs to `x ↦ z + 3 ^ n x` preserves the noise
measure and scales the shells (proof of Lemma 4.1); and `ψ - ψ z` is a field. -/

public section

open MeasureTheory Set

namespace PlanarASD.Sites

/-- The change of the noise point that belongs to `x ↦ z + 3 ^ n x`. -/
@[expose] noncomputable def noiseMove (n : ℤ) (z : Plane) (p : NoisePoint) : NoisePoint :=
  (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ n * scale p)⁻¹ • z)

theorem measurePreserving_noiseMove (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ)
    (z : Plane) : MeasurePreserving (noiseMove n z) (noiseMeasure μ) (noiseMeasure μ) := by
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

theorem shellKernel_noiseMove {γ : ℝ} {φ : Plane → ℝ} (n : ℤ) (z x : Plane) {p : NoisePoint}
    (hs : 0 < scale p) :
    ((3 : ℝ) ^ n) ^ (-γ) * shellKernel γ φ (z + (3 : ℝ) ^ n • x) (noiseMove n z p) =
      shellKernel γ φ x p := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hsc : scale (noiseMove n z p) = 3 ^ n * scale p := by
    simp only [scale, noiseMove]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
  have e1 : (3 ^ n * scale p)⁻¹ • (z + (3 : ℝ) ^ n • x) - (noiseMove n z p).2.2 =
      (scale p)⁻¹ • x - p.2.2 := by
    simp only [noiseMove, smul_add, smul_smul]
    rw [show (3 ^ n * scale p)⁻¹ * (3 : ℝ) ^ n = (scale p)⁻¹ by field_simp]
    abel
  rw [shellKernel, hsc, e1, shellKernel, Real.mul_rpow h3.le hs.le, Real.rpow_neg h3.le]
  have : ((3 : ℝ) ^ n) ^ γ ≠ 0 := (Real.rpow_pos_of_pos h3 _).ne'
  field_simp

/-- `ψ - ψ z` is a field of `k x - k z`. -/
theorem isFieldOf_sub_const {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : NoiseSpace μ → Ω → ℝ} (hW : IsIsonormal W P) {k : Plane → NoisePoint → ℝ}
    {ψ : Ω → C(Plane, ℝ)} (h : IsFieldOf k W P ψ) (z : Plane) :
    IsFieldOf (fun x p => k x p - k z p) W P fun ω => ψ ω - ContinuousMap.const Plane (ψ ω z) := by
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun x => ?_, fun x => ?_⟩
  · exact (ContinuousMap.measurable_iff_eval.1 h.measurable x).sub
      (ContinuousMap.measurable_iff_eval.1 h.measurable z)
  · obtain ⟨g, hg, hx⟩ := h.eval x
    obtain ⟨g', hg', hz⟩ := h.eval z
    refine ⟨g - g', ?_, ?_⟩
    · filter_upwards [Lp.coeFn_sub g g', hg, hg'] with p a b c
      rw [a, Pi.sub_apply, b, c]
    · filter_upwards [hx, hz, hW.sub_ae g g'] with ω a b c
      rw [c, ← a, ← b]; rfl

end PlanarASD.Sites
