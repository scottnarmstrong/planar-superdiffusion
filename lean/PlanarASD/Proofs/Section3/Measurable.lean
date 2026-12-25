module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Cost
public import PlanarASD.Defs.Annulus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Why the events and functions of Section 3 are measurable: "paths are compact" (§6.1, §7.1),
and the oscillation on a compact set is continuous in the stream. -/

public section

open Set Topology

namespace PlanarASD

/-- The basic open condition: `f > a` on a compact set, jointly in `(f, a)`. -/
theorem isOpen_lt_on {K : Set Plane} (hK : IsCompact K) :
    IsOpen {p : C(Plane, ℝ) × ℝ | ∀ x ∈ K, p.2 < p.1 x} := by
  have h : {p : C(Plane, ℝ) × ℝ | ∀ x ∈ K, p.2 < p.1 x} =
      (fun p : C(Plane, ℝ) × ℝ => p.1 - ContinuousMap.const Plane p.2) ⁻¹'
        {g : C(Plane, ℝ) | MapsTo g K (Ioi 0)} := by
    ext p; simp [MapsTo]
  rw [h]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Ioi).preimage
    (show Continuous fun p : C(Plane, ℝ) × ℝ => p.1 - ContinuousMap.const Plane p.2 by fun_prop)

theorem isOpen_escapes (z : Plane) (s ρ : ℝ) :
    IsOpen {p : C(Plane, ℝ) × ℝ | Escapes {x | p.2 < p.1 x} z s ρ} := by
  have h : {p : C(Plane, ℝ) × ℝ | Escapes {x | p.2 < p.1 x} z s ρ} =
      ⋃ c ∈ {c : C(unitInterval, Plane) | c 0 ∈ Metric.closedBall z s ∧ c 1 ∈ Metric.sphere z ρ},
        {p : C(Plane, ℝ) × ℝ | ∀ x ∈ range c, p.2 < p.1 x} := by
    ext p
    simp only [Escapes, forall_mem_range, mem_iUnion, mem_ofPred_eq, exists_prop, and_assoc]
  rw [h]
  exact isOpen_biUnion fun c _ => isOpen_lt_on (isCompact_range c.continuous)

/-- `HasArms` is an open condition on `(f, a, b)`, §7.1. So `I_Q(h)`, `I*_Q(h)` are measurable in
`(ψ, h)`. -/
theorem isOpen_hasArms (r ρ : ℝ) (k : Fin 2 → ℤ) :
    IsOpen {p : C(Plane, ℝ) × ℝ × ℝ | HasArms p.1 r ρ k p.2.1 p.2.2} := by
  have h1 := (isOpen_escapes (meshCentre r k) (2 * r) ρ).preimage
    (show Continuous fun p : C(Plane, ℝ) × ℝ × ℝ => (p.1, p.2.1) by fun_prop)
  have h2 := (isOpen_escapes (meshCentre r k) (2 * r) ρ).preimage
    (show Continuous fun p : C(Plane, ℝ) × ℝ × ℝ => (-p.1, -p.2.2) by fun_prop)
  convert h1.inter h2 using 1
  ext p
  simp [HasArms]

/-- The crossing events `𝒜_z(r,R;b)` of §6.1 are open. -/
theorem isOpen_crossingAt (z : Plane) (r R b : ℝ) : IsOpen (crossingAt z r R b) := by
  have hc : Continuous fun f : C(Plane, ℝ) =>
      f.comp ⟨fun x => z + x, by fun_prop⟩ - ContinuousMap.const Plane (f z) := by fun_prop
  exact ((isOpen_crossesAnnulus (isOpen_Ioi (a := b)) r R).preimage hc).inter
    ((isOpen_crossesAnnulus (isOpen_Iio (a := -b)) r R).preimage hc)

/-- `f ↦ osc_K f` is continuous for compact `K`. -/
theorem continuous_osc {K : Set Plane} (hK : IsCompact K) :
    Continuous fun f : C(Plane, ℝ) => osc f K := by
  refine Metric.continuous_iff'.2 fun f ε hε => ?_
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (Filter.tendsto_id (x := 𝓝 f))) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 4) (by positivity)] with g hg
  have key : ∀ f g : C(Plane, ℝ), (∀ x ∈ K, dist (f x) (g x) < ε / 4) →
      osc f K ≤ osc g K + ε / 2 := by
    intro f g h
    refine Metric.diam_le_of_forall_dist_le (by unfold osc; positivity) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h3 : dist (g x) (g y) ≤ osc g K := Metric.dist_le_diam_of_mem
      (hK.image g.continuous).isBounded (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have h1 := h x hx
    have h2 := h y hy
    have := dist_triangle4 (f x) (g x) (g y) (f y)
    rw [dist_comm (g y)] at this
    linarith
  have h1 := key f g hg
  have h2 := key g f fun x hx => by rw [dist_comm]; exact hg x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The ring event is closed, proof of Proposition 3.3. -/
theorem isClosed_ringEvent : IsClosed ringEvent := by
  simp only [ringEvent, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

end PlanarASD
