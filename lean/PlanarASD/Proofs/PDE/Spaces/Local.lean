module

public import PlanarASD.Proofs.PDE.Spaces.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The weak gradient is unique, `H¹` restricts to open subsets, and `H¹₀` extends by zero. This is
used for §5.1, Lemma 5.2 and its proof and the proof of Lemma 11.3. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

open Spaces

/-- The weak gradient is unique. -/
theorem IsH1.grad_unique {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p q : Plane → Plane}
    (hp : IsH1 U u p) (hq : IsH1 U u q) : p =ᵐ[volume.restrict U] q := by
  have H : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict U, p x i = q x i := by
    intro i
    have hpi := memLp_apply hp.gradMemLp i
    have hqi := memLp_apply hq.gradMemLp i
    have hloc : LocallyIntegrableOn (fun x => p x i - q x i) U volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hpi.sub hqi).locallyIntegrable one_le_two)
    have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs => by
      have hgt : IsTest U g := ⟨hg, hgc, hgs⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
        rw [hgt.eq_zero_of_notMem hx, zero_smul]]
      have a : Integrable (fun x => p x i * g x) (volume.restrict U) :=
        hpi.integrable_mul (hgt.memLp 2 _)
      have b : Integrable (fun x => q x i * g x) (volume.restrict U) :=
        hqi.integrable_mul (hgt.memLp 2 _)
      have e : ∫ x in U, p x i * g x = ∫ x in U, q x i * g x :=
        neg_injective ((hp.weakGrad g hgt i).symm.trans (hq.weakGrad g hgt i))
      calc ∫ x in U, g x • (p x i - q x i)
          = ∫ x in U, (p x i * g x - q x i * g x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [smul_eq_mul]; ring
        _ = 0 := by rw [integral_sub a b, e, sub_self]
    filter_upwards [(ae_restrict_iff' hU.measurableSet).2 h0] with x hx
    exact sub_eq_zero.1 hx
  filter_upwards [H 0, H 1] with x h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Restriction of an `H¹` function to an open subset. -/
theorem IsH1.mono {U V : Set Plane} (_hV : IsOpen V) (hVU : V ⊆ U) {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U u p) : IsH1 V u p where
  memLp := h.memLp.mono_measure (Measure.restrict_mono hVU le_rfl)
  gradMemLp := h.gradMemLp.mono_measure (Measure.restrict_mono hVU le_rfl)
  weakGrad φ hφ i := by
    have hφU : IsTest U φ := hφ.mono hVU
    have key : ∀ f : Plane → ℝ, (∀ x ∉ V, f x = 0) → ∫ x in V, f x = ∫ x in U, f x :=
      fun f hf => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun h => hx (hVU h)]
    rw [key _ fun x hx => by rw [hφ.fderiv_eq_zero_of_notMem hx]; simp,
      key (fun x => p x i * φ x) fun x hx => by rw [hφ.eq_zero_of_notMem hx, mul_zero]]
    exact h.weakGrad φ hφU i

namespace Spaces

/-- The `L²` norm on a larger set of a function that vanishes outside the smaller one. -/
theorem eLpNorm_restrict_of_eq_indicator {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {U V : Set α} (hU : MeasurableSet U) (hUV : U ⊆ V) {f g : α → E}
    (h : ∀ x, g x = U.indicator f x) :
    eLpNorm g 2 (μ.restrict V) = eLpNorm f 2 (μ.restrict U) := by
  rw [funext h, eLpNorm_indicator_eq_eLpNorm_restrict hU, Measure.restrict_restrict_of_subset hUV]

/-- The zero extension of an `L²` function is in `L²`. -/
theorem memLp_indicator_of_subset {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {U V : Set α} (hU : MeasurableSet U) (hUV : U ⊆ V) {f : α → E}
    (hf : MemLp f 2 (μ.restrict U)) : MemLp (U.indicator f) 2 (μ.restrict V) := by
  refine (memLp_indicator_iff_restrict hU).2 ?_
  rwa [Measure.restrict_restrict_of_subset hUV]

end Spaces

/-- The zero extension of an `H¹₀` function to a larger open set. -/
theorem IsH10.extend {U V : Set Plane} (hU : IsOpen U) (_hV : IsOpen V) (hUV : U ⊆ V)
    {w : Plane → ℝ} {r : Plane → Plane} (h : IsH10 U w r) :
    IsH10 V (U.indicator w) (U.indicator r) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  have hUm := hU.measurableSet
  refine IsH10.of_tendsto_test (φ := φ) (fun n => (hφ n).mono hUV)
    (memLp_indicator_of_subset hUm hUV h.memLp)
    (memLp_indicator_of_subset hUm hUV h.gradMemLp) ?_ ?_
  · refine h1.congr fun n => (eLpNorm_restrict_of_eq_indicator hUm hUV fun x => ?_).symm
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, (hφ n).eq_zero_of_notMem hx]
  · refine h2.congr fun n => (eLpNorm_restrict_of_eq_indicator hUm hUV fun x => ?_).symm
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, (hφ n).gradient_eq_zero_of_notMem hx]

end PlanarASD
