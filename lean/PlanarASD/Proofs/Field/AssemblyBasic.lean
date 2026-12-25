module

public import PlanarASD.Defs.Shells
public import PlanarASD.Statements.Field.Shells
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Topology.MetricSpace.Polish

/-! # Elementary facts about fields

Used by the assembly of §4 (§4.1, the proof of Lemma 4.1, §4.3): linearity of an isonormal family,
uniqueness of the field of a kernel on a set, the relation between `ψ̃` and `ψ`, the locality of the
shells, and the factorization of Borel functions on `C(ℝ², ℝ)` through countably many values. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- Two events that are almost surely the same have the same probability. -/
theorem measure_setOf_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : Ω → Prop}
    (h : ∀ᵐ ω ∂P, p ω ↔ q ω) : P {ω | p ω} = P {ω | q ω} :=
  measure_congr (Filter.eventuallyEqSet_iff.2 h)

section Isonormal

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- An isonormal family is almost surely linear, for each linear combination separately. -/
theorem IsIsonormal.sub_ae (hW : IsIsonormal W P) (g h : H) :
    W (g - h) =ᵐ[P] fun ω => W g ω - W h ω := by
  have i : ∀ a b : H, Integrable (fun ω => W a ω * W b ω) P := fun a b =>
    (hW.memLp a).integrable_mul (hW.memLp b)
  have m : MemLp (fun ω => W (g - h) ω - (W g ω - W h ω)) 2 P :=
    (hW.memLp _).sub ((hW.memLp g).sub (hW.memLp h))
  have hz : ∫ ω, (W (g - h) ω - (W g ω - W h ω)) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (W (g - h) ω - (W g ω - W h ω)) ^ 2 =
        W (g - h) ω * W (g - h) ω - 2 * (W (g - h) ω * W g ω) + 2 * (W (g - h) ω * W h ω) +
          W g ω * W g ω - 2 * (W g ω * W h ω) + W h ω * W h ω := fun ω => by ring
    simp_rw [e]
    have i1 := i (g - h) (g - h)
    have i2 := (i (g - h) g).const_mul 2
    have i3 := (i (g - h) h).const_mul 2
    have i4 := i g g
    have i5 := (i g h).const_mul 2
    have s2 := i1.sub i2
    have s3 := s2.add i3
    have s4 := s3.add i4
    have s5 := s4.sub i5
    rw [integral_add (by exact s5) (i h h), integral_sub (by exact s4) i5,
      integral_add (by exact s3) i4, integral_add (by exact s2) i3, integral_sub i1 i2]
    simp only [integral_const_mul, hW.integral_mul, inner_sub_left, inner_sub_right,
      real_inner_comm h g]
    ring
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) m.integrable_sq).1 hz
  filter_upwards [this] with ω hω
  have := pow_eq_zero_iff (two_ne_zero) |>.1 hω
  linarith

end Isonormal

variable {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ} {k k' : Plane → NoisePoint → ℝ} {ψ ψ' : Ω → C(Plane, ℝ)}

/-- The integrands of a field are square integrable. -/
theorem IsFieldOf.memLp (h : IsFieldOf k W P ψ) (x : Plane) : MemLp (k x) 2 (noiseMeasure μ) := by
  obtain ⟨g, hg, -⟩ := h.eval x
  exact (memLp_congr_ae hg).1 (Lp.memLp g)

/-- The value of a field in terms of any representative of its kernel. -/
theorem IsFieldOf.eval_eq (h : IsFieldOf k W P ψ) {x : Plane} {g : NoiseSpace μ}
    (hg : g =ᵐ[noiseMeasure μ] k x) : (fun ω => ψ ω x) =ᵐ[P] W g := by
  obtain ⟨g', hg', hψ⟩ := h.eval x
  rwa [Lp.ext (hg.trans hg'.symm)]

/-- Two fields of one noise whose kernels agree at the points of `K` agree on `K` almost surely. -/
theorem IsFieldOf.ae_eqOn (h : IsFieldOf k W P ψ) (h' : IsFieldOf k' W P ψ') {K : Set Plane}
    (hK : ∀ x ∈ K, k x =ᵐ[noiseMeasure μ] k' x) : ∀ᵐ ω ∂P, ∀ x ∈ K, ψ ω x = ψ' ω x := by
  obtain ⟨D, hDc, hDK, hD⟩ := TopologicalSpace.exists_countable_dense_subset K
  have : ∀ᵐ ω ∂P, ∀ x ∈ D, ψ ω x = ψ' ω x := by
    refine (ae_ball_iff hDc).2 fun x hx => ?_
    obtain ⟨g, hg, hψ⟩ := h.eval x
    filter_upwards [hψ, h'.eval_eq (hg.trans (hK x (hDK hx)))] with ω h1 h2
    exact h1.trans h2.symm
  filter_upwards [this] with ω hω x hx
  exact closure_minimal (t := {x | ψ ω x = ψ' ω x}) hω
    (isClosed_eq (ψ ω).continuous (ψ' ω).continuous) (hD hx)

/-- The field of the difference of the values at `x` and at a point `z`. -/
theorem IsFieldOf.sub_value (hW : IsIsonormal W P) (h : IsFieldOf k W P ψ) (z : Plane) :
    IsFieldOf (fun x p => k x p - k z p) W P (fun ω => ψ ω - .const _ (ψ ω z)) := by
  refine ⟨?_, fun x => ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (ContinuousMap.measurable_iff_eval.1 h.measurable x).sub
      (ContinuousMap.measurable_iff_eval.1 h.measurable z)
  · obtain ⟨g, hg, hx⟩ := h.eval x
    obtain ⟨g', hg', hz⟩ := h.eval z
    refine ⟨g - g', (Lp.coeFn_sub g g').trans (hg.sub hg'), ?_⟩
    filter_upwards [hx, hz, hW.sub_ae g g'] with ω h1 h2 h3
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at *
    rw [h3, h1, h2]

/-- The two kernels of §4.1 have the same increments. -/
theorem tildeKernel_sub (γ : ℝ) (φ : Plane → ℝ) (x z : Plane) (p : NoisePoint) :
    tildeKernel γ φ x p - tildeKernel γ φ z p = streamKernel γ φ x p - streamKernel γ φ z p := by
  simp only [tildeKernel, streamKernel]; ring

/-- `ψ = ψ̃ - ψ̃ 0`, §4.1. -/
theorem IsFieldOf.stream_of_tilde {γ : ℝ} {φ : Plane → ℝ} (hW : IsIsonormal W P)
    (h : IsFieldOf (tildeKernel γ φ) W P ψ) :
    IsFieldOf (streamKernel γ φ) W P (fun ω => ψ ω - .const _ (ψ ω 0)) := by
  have e : (fun x p => tildeKernel γ φ x p - tildeKernel γ φ 0 p) = streamKernel γ φ := by
    funext x p
    rw [tildeKernel_sub]
    simp [streamKernel]
  exact e ▸ h.sub_value hW 0

/-- The shell `3 ^ n` uses the noise near its point only: Lemma 4.1. -/
theorem ShellLocality.proof : ShellLocality.Stmt := by
  intro φ γ A₀ hφ x p hp hx
  have h3 : (0 : ℝ) < 3 ^ p.1 := by positivity
  have hs : 0 < scale p := mul_pos h3 (by linarith [hp.1])
  have hlt : ‖(scale p)⁻¹ • x - p.2.2‖ < A₀ := by
    by_contra hc
    exact hx (by simp [shellKernel, hφ _ (not_lt.1 hc)])
  have e : x - physicalPoint p = scale p • ((scale p)⁻¹ • x - p.2.2) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne', physicalPoint]
  rw [e, norm_smul, Real.norm_of_nonneg hs.le]
  have hA : 0 < A₀ := (norm_nonneg _).trans_lt hlt
  calc scale p * ‖(scale p)⁻¹ • x - p.2.2‖ < scale p * A₀ := by gcongr
    _ ≤ 3 ^ p.1 * A₀ := by
        gcongr
        exact mul_le_of_le_one_right h3.le hp.2
    _ = A₀ * 3 ^ p.1 := mul_comm _ _

/-- Lusin and Doob: on a standard Borel space a measurable function that is determined by the
measurable map `T` is a measurable function of `T`. -/
theorem exists_measurable_comp_of_determined {X Z β : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {T : X → Z} (hT : Measurable T)
    {F : X → β} (hF : Measurable F) (h : ∀ x y, T x = T y → F x = F y) :
    ∃ G : Z → β, Measurable G ∧ F = G ∘ T := by
  have : MeasurableSpace.CountablySeparated (range T) :=
    MeasurableSpace.Subtype.countablySeparated
  have hc : Measurable[MeasurableSpace.comap T inferInstance] F := by
    intro s hs
    have hsat : F ⁻¹' s = T ⁻¹' (T '' (F ⁻¹' s)) := by
      refine (subset_preimage_image _ _).antisymm ?_
      rintro x ⟨y, hy, hyx⟩
      rw [mem_preimage, ← h y x hyx]
      exact hy
    obtain ⟨t, ht, hts⟩ := hT.measurableSet_preimage_iff_preimage_val.1 (hsat ▸ hF hs)
    refine ⟨t, ht, ?_⟩
    rw [hsat]
    ext x
    exact Set.ext_iff.1 hts ⟨T x, mem_range_self x⟩
  exact hc.exists_eq_measurable_comp

end PlanarASD
