module

public import PlanarASD.Statements.Background.Topology.Contours
public import PlanarASD.Statements.Crossings.Depth
public import PlanarASD.Statements.Insertion.Shores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assembly of the remark §10.2 (`FiniteComponents.Stmt`) from Proposition 6.2 and the count of
large components with a deep point. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

/-- One region and one `d`: almost surely there is `δ > 0` such that all large components have
points deeper than `δ`, §10.2. -/
theorem ae_exists_deepComponents (hD : LongExcursions.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {B : Set Plane} (hB : IsRegion B) {d : ℝ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) :
    ∀ᵐ ω ∂P, ∃ δ : ℝ, 0 < δ ∧ HasDeepComponents (fun x : B => ψ ω x.1) d δ := by
  obtain ⟨C, hC, h⟩ := hD φ μ hφ hμ γ γ hγ.1 hγ.2 B hB d 1 hd
  have hle : ∀ δ ∈ Ioo (0 : ℝ) 1,
      P {ω | ¬ ∃ δ : ℝ, 0 < δ ∧ HasDeepComponents (fun x : B => ψ ω x.1) d δ} ≤
        ENNReal.ofReal (C * δ) := fun δ hδ => by
    obtain ⟨T, -, -, hT, hPT⟩ := h γ ⟨le_rfl, le_rfl⟩ δ hδ
    have := hPT Ω P ψ hψ
    rw [pow_one] at this
    refine (measure_mono fun ω hω => ?_).trans this
    by_contra hωT
    exact hω ⟨δ, hδ.1, hT _ hωT⟩
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun δ : ℝ => ENNReal.ofReal (C * δ) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    have h2 := h1.tendsto 0
    simp only [mul_zero, ENNReal.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  exact le_antisymm (ge_of_tendsto hlim (hev.mono hle)) (zero_le)

/-- **Assembly of §10.2.** -/
theorem FiniteComponents.proof_of (hD : LongExcursions.Stmt) (hF : FinitelyManyComponents.Stmt) :
    FiniteComponents.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ
  let pt : (Fin 2 → ℚ) → Plane := fun a => WithLp.toLp 2 fun i => (a i : ℝ)
  have main : ∀ᵐ ω ∂P, ∀ (a b : Fin 2 → ℚ) (m : ℕ), (∀ i, a i < b i) →
      ∃ n : ℕ, ∀ h : ℝ, (largeComponents (fun x : closedRect (pt a) (pt b) => ψ ω x.1) h
        (1 / ((m : ℝ) + 1))).encard ≤ n := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    rw [ae_all_iff]
    intro m
    by_cases hab : ∀ i, a i < b i
    swap
    · exact Eventually.of_forall fun ω h => absurd h hab
    have hB : IsRegion (closedRect (pt a) (pt b)) :=
      Or.inl ⟨pt a, pt b, fun i => Rat.cast_lt.2 (hab i), rfl⟩
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    filter_upwards [ae_exists_deepComponents hD hφ hμ hγ hB hm hψ] with ω ⟨δ, hδ, hω⟩ _
    exact hF _ hB _ _ δ ((ψ ω).continuous.comp continuous_subtype_val) hm hδ hω
  filter_upwards [main] with ω hω a b hab d hd
  choose ha hb hlt using hab
  choose a' ha' using ha
  choose b' hb' using hb
  obtain rfl : a = pt a' := by
    ext i
    exact ha' i
  obtain rfl : b = pt b' := by
    ext i
    exact hb' i
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  obtain ⟨n, hn⟩ := hω a' b' m fun i => (Rat.cast_lt (K := ℝ)).1 (hlt i)
  refine ⟨n, fun h => (encard_le_encard ?_).trans (hn h)⟩
  exact fun C hC => ⟨hC.1, hm.le.trans hC.2⟩

end PlanarASD
