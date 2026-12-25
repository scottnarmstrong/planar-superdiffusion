module

public import PlanarASD.Statements.Borderline.Solution
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import PlanarASD.Proofs.Borderline.AssemblyLittle
import PlanarASD.Proofs.Borderline.AssemblyRetained
import PlanarASD.Proofs.Borderline.AssemblySolution
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.PDE.Spaces.Equations

/-! # The energies are measurable functions of the stream

Proof of `RingMassMeasurable` (§11.1). The gradient of `u[f]` in `L²(Λ)` is a continuous function of
`f`, and the pairs `(f, x)` for which `x` is separated form an open set. The energy
`‖u[f]‖²` in `E ∩ T_n[g]` is continuous in `f` and measurable in `g`, hence measurable in the pair,
and one takes `g = f`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

namespace BCells

/-- The pairs `(f, x)` for which `x` is not separated at depth `j` form a closed set, §11.1. -/
theorem isClosed_not_separated_pair (j : ℕ) :
    IsClosed {q : C(Plane, ℝ) × Plane | ¬ IsSeparatedAt q.1 j q.2} := by
  let S := Metric.sphere (0 : Plane) 1
  have hl := depthLen_pos j
  let F : Set ((S × S) × (C(Plane, ℝ) × Plane)) :=
    {q | q.2.1 (q.2.2 + (2 * depthLen j) • (q.1.1 : Plane)) =
      q.2.1 (q.2.2 + (4 * depthLen j) • (q.1.2 : Plane))}
  have hF : IsClosed F := isClosed_eq
    (Continuous.eval (by fun_prop) (by fun_prop)) (Continuous.eval (by fun_prop) (by fun_prop))
  have hs : ∀ (x y : Plane) (a : ℝ), 0 < a → y ∈ Metric.sphere x a →
      ∃ s : S, x + a • (s : Plane) = y := fun x y a ha hy => by
    refine ⟨⟨a⁻¹ • (y - x), ?_⟩, ?_⟩
    · rw [mem_sphere_iff_norm] at hy
      rw [mem_sphere_zero_iff_norm, norm_smul, hy, norm_inv, Real.norm_of_nonneg ha.le,
        inv_mul_cancel₀ ha.ne']
    · simp [smul_smul, ha.ne']
  have hs' : ∀ (x : Plane) (a : ℝ) (s : S), 0 < a → x + a • (s : Plane) ∈ Metric.sphere x a :=
    fun x a s ha => by
      have := mem_sphere_zero_iff_norm.1 s.2
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, this, mul_one,
        Real.norm_of_nonneg ha.le]
  convert (isClosedMap_snd_of_compactSpace (X := S × S)) F hF using 1
  ext ⟨f, x⟩
  simp only [mem_ofPred_eq, IsSeparatedAt, Set.not_disjoint_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, z, hz, h⟩
    obtain ⟨s, rfl⟩ := hs x y _ (by positivity) hy
    obtain ⟨t, rfl⟩ := hs x z _ (by positivity) hz
    exact ⟨((s, t), (f, x)), h.symm, rfl⟩
  · rintro ⟨⟨⟨s, t⟩, x'⟩, h, rfl⟩
    exact ⟨_, ⟨_, hs' _ _ s (by positivity), rfl⟩, _, hs' _ _ t (by positivity), h.symm⟩

theorem measurableSet_unseparated_pair (n : ℕ) :
    MeasurableSet {q : C(Plane, ℝ) × Plane | q.2 ∈ unseparated q.1 n} := by
  have h : {q : C(Plane, ℝ) × Plane | q.2 ∈ unseparated q.1 n} =
      {q | q.2 ∈ ringCore} ∩ ⋂ j, ⋂ (_ : 5 ≤ j), ⋂ (_ : j < n),
        {q | ¬ IsSeparatedAt q.1 j q.2} := by
    ext x; simp [unseparated]
  rw [h]
  refine IsClosed.measurableSet (IsClosed.inter ?_ ?_)
  · exact (isClosed_le continuous_const (continuous_norm.comp continuous_snd)).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_not_separated_pair j

/-- `u[f]` depends continuously on the stream, §11.1. -/
theorem continuous_ring_gradient {ν : ℝ} (hν : 0 < ν) {u : C(Plane, ℝ) → Plane → ℝ}
    {p : C(Plane, ℝ) → Plane → Plane} (hu : ∀ f : C(Plane, ℝ), IsRingSolution ν f (u f) (p f)) :
    Continuous fun f : C(Plane, ℝ) => (hu f).isWeakSolution.gradMemLp.toLp (p f) := by
  let K := closedSquare (0 : Plane) 3
  have hK : CompactSpace K := isCompact_iff_compactSpace.1 (InverseAsm.isCompact_closedSquare _ _)
  rw [continuous_iff_continuousAt]
  intro f
  have hd : Tendsto (fun g : C(Plane, ℝ) => ‖g.restrict K - f.restrict K‖) (𝓝 f) (𝓝 0) := by
    have h := ((ContinuousMap.continuous_restrict K).sub continuous_const).norm.tendsto
      (f := fun g : C(Plane, ℝ) => ‖g.restrict K - f.restrict K‖) f
    simpa using h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hd2 := hd.mul_const (‖(hu f).isWeakSolution.gradMemLp.toLp (p f)‖ / ν)
  rw [zero_mul] at hd2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) hd2
  set ε := ‖g.restrict K - f.restrict K‖ with hε
  have h1 : ∀ᵐ x ∂volume.restrict ringDomain, |(-g x) - (-f x)| ≤ ε := by
    filter_upwards [ae_restrict_mem isOpen_ringDomain.measurableSet] with x hx
    have h2 := (g.restrict K - f.restrict K).norm_coe_le_norm
      ⟨x, InverseAsm.openSquare_subset_closed _ _ hx.1⟩
    have h3 : (-g x) - (-f x) = -(g x - f x) := by ring
    rw [h3, abs_neg]
    exact h2
  obtain ⟨V, hV, hV1⟩ := exists_ringCutoff
  have h10 : IsH10 ringDomain (u g - u f) (p g - p f) := by
    have h := ((hu g).isH10_sub hV hV1).sub ((hu f).isH10_sub hV hV1)
    simpa only [sub_sub_sub_cancel_right] using h
  have h4 := SolutionStability.proof ringDomain isOpen_ringDomain isBounded_ringDomain ν ε hν _ _
    (memLp_top_ring_neg f) (memLp_top_ring_neg g) h1 _ _ _ _ (hu f).isWeakSolution
    (hu g).isWeakSolution h10
  have h5 := norm_toLp_ring_sq (hu f).isWeakSolution.gradMemLp
  have h6 := norm_toLp_ring_sq ((hu g).isWeakSolution.gradMemLp.sub
    (hu f).isWeakSolution.gradMemLp)
  simp only [Pi.sub_apply] at h6
  rw [← h5, ← h6, MemLp.toLp_sub, ← mul_pow, ← mul_pow] at h4
  have h7 := le_of_sq_le_sq h4 (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hν, mul_comm]
  exact h7

/-- For a fixed set the energy is a continuous function of the stream. -/
theorem continuous_ringEnergy {ν : ℝ} (hν : 0 < ν) {S : Set Plane} (hS : MeasurableSet S) :
    Continuous fun f : C(Plane, ℝ) => ringEnergy ν f S := by
  have hR := RingSolution.proof
  choose u p hu using fun f : C(Plane, ℝ) => (hR ν hν f).1
  have hP := continuous_ring_gradient hν hu
  have h1 : ∀ f : C(Plane, ℝ), ringEnergy ν f S = ENNReal.ofReal (ν *
      ‖ringRestrict hS ((hu f).isWeakSolution.gradMemLp.toLp (p f))‖ ^ 2) := fun f => by
    rw [ringEnergy_eq hR hν (hu f), energyOn_eq hν.le ((hu f).isWeakSolution.gradMemLp.mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)), norm_ringRestrict_toLp_sq]
  have h2 : Continuous (ringRestrict hS) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun y z => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← ringRestrict_sub, NNReal.coe_one, one_mul]
    exact norm_ringRestrict_le hS _
  simp only [h1]
  exact ENNReal.continuous_ofReal.comp (((h2.comp hP).norm.pow 2).const_mul ν)

/-- For a fixed solution the energy in `E ∩ T_n[g]` is a measurable function of `g`. -/
theorem measurable_ringEnergy_set {ν : ℝ} (hν : 0 < ν) {E : Set Plane} (hE : MeasurableSet E)
    (n : ℕ) (f : C(Plane, ℝ)) :
    Measurable fun g : C(Plane, ℝ) => ringEnergy ν f (E ∩ unseparated g n) := by
  have hR := RingSolution.proof
  obtain ⟨u, p, hu⟩ := (hR ν hν f).1
  have hq := hu.isWeakSolution.gradMemLp.aestronglyMeasurable
  let q := hq.mk p
  let D : Set (C(Plane, ℝ) × Plane) := {y | y.2 ∈ E} ∩ {y | y.2 ∈ unseparated y.1 n}
  have hD : MeasurableSet D := (measurable_snd hE).inter (measurableSet_unseparated_pair n)
  have h1 : (fun g : C(Plane, ℝ) => ringEnergy ν f (E ∩ unseparated g n)) =
      fun g => ENNReal.ofReal ν *
        ∫⁻ x in ringDomain, D.indicator (fun y => ‖q y.2‖ₑ ^ 2) (g, x) := by
    funext g
    have hT : MeasurableSet (E ∩ unseparated g n) := hE.inter (measurableSet_unseparated g n)
    rw [ringEnergy_eq hR hν hu, energyOn, ← Measure.restrict_restrict hT,
      ← lintegral_indicator hT]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hq.ae_eq_mk] with x hx
    by_cases h : x ∈ E ∩ unseparated g n
    · rw [indicator_of_mem h, indicator_of_mem (show (g, x) ∈ D from h), hx]
    · rw [indicator_of_notMem h, indicator_of_notMem (show (g, x) ∉ D from h)]
  rw [h1]
  refine Measurable.const_mul (Measurable.lintegral_prod_right' (Measurable.indicator ?_ hD)) _
  exact ((hq.stronglyMeasurable_mk.measurable.comp measurable_snd).enorm).pow_const 2

theorem measurable_diagonal {F : C(Plane, ℝ) → C(Plane, ℝ) → ℝ≥0∞}
    (h1 : ∀ g, Continuous fun f => F f g) (h2 : ∀ f, Measurable (F f)) :
    Measurable fun f => F f f := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := F) h1 h2
  have h3 : Measurable fun f : C(Plane, ℝ) => (f, f) := measurable_id.prodMk measurable_id
  exact h.comp h3

end BCells

open BCells

/-- **§11.1**: the energies are Borel functions of the stream. -/
theorem RingMassMeasurable.proof : RingMassMeasurable.Stmt := by
  intro ν hν E hE
  refine ⟨(continuous_ringEnergy hν hE).measurable, fun n => ?_⟩
  exact measurable_diagonal
    (F := fun f g : C(Plane, ℝ) => ringEnergy ν f (E ∩ unseparated g n))
    (fun g => continuous_ringEnergy hν (hE.inter (measurableSet_unseparated g n)))
    (measurable_ringEnergy_set hν hE n)

end PlanarASD
