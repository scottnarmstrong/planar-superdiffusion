module

public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Proofs.Topology.Visits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proofs of `LongContour` (Lemma 7.2) and `ArmsPin` (step `u.pin`, §7.1).
Both are deterministic. -/

public section

open Set
open scoped ENNReal

namespace PlanarASD

namespace OneSquare

/-- A path in `U` from the disk of radius `s` to a point outside the disk of radius `ρ` contains a
path that ends on the circle of radius `ρ`. -/
theorem escapes_of_joinedIn {U : Set Plane} {z x y : Plane} {s ρ : ℝ} (hx : dist x z ≤ s)
    (hsρ : s ≤ ρ) (hy : ρ ≤ dist y z) (h : JoinedIn U x y) : Escapes U z s ρ := by
  obtain ⟨g, hg⟩ := h
  have hc : Continuous fun t : unitInterval => dist (g t) z := g.continuous.dist continuous_const
  have h01 : ρ ∈ Icc (dist (g 0) z) (dist (g 1) z) := by
    rw [g.source, g.target]
    exact ⟨hx.trans hsρ, hy⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc h01
  have hm : Continuous fun u : unitInterval => (⟨t * u, unitInterval.mul_mem t.2 u.2⟩ :
      unitInterval) := by fun_prop
  refine ⟨⟨fun u => g ⟨t * u, unitInterval.mul_mem t.2 u.2⟩, g.continuous.comp hm⟩, ?_, ?_,
    fun u => hg _⟩
  · have : (⟨(t : ℝ) * (0 : unitInterval), unitInterval.mul_mem t.2 (0 : unitInterval).2⟩ :
        unitInterval) = 0 := Subtype.ext (mul_zero _)
    rw [Metric.mem_closedBall]
    change dist (g _) z ≤ s
    rw [this, g.source]
    exact hx
  · have : (⟨(t : ℝ) * (1 : unitInterval), unitInterval.mul_mem t.2 (1 : unitInterval).2⟩ :
        unitInterval) = t := Subtype.ext (mul_one _)
    rw [Metric.mem_sphere]
    change dist (g _) z = ρ
    rw [this]
    exact ht

/-- A point of a mesh square is within the distance `r` of its centre. -/
theorem dist_meshCentre_le {r : ℝ} (hr : 0 ≤ r) {k : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ meshSquare r k) : dist x (meshCentre r k) ≤ r := by
  have h0 := hx 0
  have h1 := hx 1
  have a0 := mul_self_le_mul_self (abs_nonneg _) h0
  have a1 := mul_self_le_mul_self (abs_nonneg _) h1
  rw [abs_mul_abs_self] at a0 a1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨hr, ?_⟩
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  nlinarith

end OneSquare

open OneSquare

/-- **Lemma 7.2**. -/
theorem LongContour.proof : LongContour.Stmt := by
  intro f r ρ t h k E hr hrρ ht hE hdiam hflat ⟨x, hxQ, hxE⟩ h' hh'
  have hρ : 0 < ρ := by linarith
  have hxz := dist_meshCentre_le hr.le hxQ
  obtain ⟨y, hyE, hxy⟩ : ∃ y ∈ E, 4 * ρ / 3 < dist x y := by
    by_contra! hcon
    have h1 : Metric.ediam E ≤ ENNReal.ofReal (8 * ρ / 3) := by
      refine Metric.ediam_le fun a ha b hb => ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := hcon a ha
      have h3 := hcon b hb
      have h4 := dist_triangle_left a b x
      linarith
    have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hdiam.trans h1)
    linarith
  have hyz : ρ < dist y (meshCentre r k) := by
    have h1 := dist_triangle x (meshCentre r k) y
    rw [dist_comm (meshCentre r k) y] at h1
    linarith
  set V : Set Plane := {w | |f w - h| < 2 * t} with hV
  have hVo : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hEV : E ⊆ V := fun w hw => lt_of_le_of_lt (hflat w hw) (by linarith)
  have hyC : y ∈ connectedComponentIn V x :=
      hE.isPreconnected.subset_connectedComponentIn hxE hEV hyE
  have hxV : x ∈ V := hEV hxE
  have hC : IsPathConnected (connectedComponentIn V x) :=
    hVo.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hxV)
  have hjoin : JoinedIn V x y :=
    (hC.joinedIn x (mem_connectedComponentIn hxV) y hyC).mono (connectedComponentIn_subset _ _)
  have hh := abs_le.1 hh'
  have h2r : 2 * r ≤ ρ := by linarith
  refine ⟨?_, ?_⟩
  · refine escapes_of_joinedIn (hxz.trans (by linarith)) h2r hyz.le (hjoin.mono fun w hw => ?_)
    have := abs_lt.1 (show |f w - h| < 2 * t from hw)
    change h' - 3 * t < f w
    linarith [hh.2]
  · refine escapes_of_joinedIn (hxz.trans (by linarith)) h2r hyz.le (hjoin.mono fun w hw => ?_)
    have := abs_lt.1 (show |f w - h| < 2 * t from hw)
    change f w < h' + 3 * t
    linarith [hh.1]

namespace OneSquare

/-- A path from `B̄_{2r}(z)` to `∂B_ρ(z)` in `U` contains a crossing of every annulus between
`2r` and `ρ`; the crossing is shifted to the origin. -/
theorem crossesAnnulus_of_escapes {U V : Set Plane} {z : Plane} {r ρ s t : ℝ}
    (h : Escapes U z r ρ) (hrs : r ≤ s) (hst : s ≤ t) (htρ : t ≤ ρ)
    (hUV : ∀ w, z + w ∈ U → w ∈ V) : CrossesAnnulus V s t := by
  obtain ⟨c, hc0, hc1, hcU⟩ := h
  rw [Metric.mem_closedBall] at hc0
  rw [Metric.mem_sphere] at hc1
  have hj : JoinedIn U (c 0) (c 1) := ⟨⟨c, rfl, rfl⟩, hcU⟩
  obtain ⟨x, y, hx, hy, -, hxy, -⟩ :=
    CrossingPart.proof U z (c 0) (c 1) s t hst (hc0.trans hrs) (htρ.trans hc1.ge) hj
  obtain ⟨g, hg⟩ := hxy
  refine ⟨⟨fun u => g u - z, g.continuous.sub continuous_const⟩, ?_, ?_, fun u => ?_⟩
  · change ‖g 0 - z‖ = s
    rw [g.source, ← dist_eq_norm]
    exact hx
  · change ‖g 1 - z‖ = t
    rw [g.target, ← dist_eq_norm]
    exact hy
  · change s ≤ ‖g u - z‖ ∧ ‖g u - z‖ ≤ t ∧ g u - z ∈ V
    rw [← dist_eq_norm]
    exact ⟨(hg u).2.1, (hg u).2.2, hUV _ (by rw [add_sub_cancel]; exact (hg u).1)⟩

end OneSquare

/-- (7.2), §7.1: if a square has arms at the height `h`, then the value at its centre is close to
`h`, and every annulus around it is crossed. -/
theorem ArmsPin.proof : ArmsPin.Stmt := by
  intro f γ r ρ h k hr harms
  set z := meshCentre r k with hz
  set ω := roughness γ f r k with hω
  have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr _
  have hosc : 0 ≤ osc f (Metric.closedBall z (2 * r)) := Metric.diam_nonneg
  have hω1 : 1 ≤ ω := by
    have : 0 ≤ r ^ (-γ) * osc f (Metric.closedBall z (2 * r)) :=
      mul_nonneg (Real.rpow_nonneg hr.le _) hosc
    rw [hω, roughness, ← hz]
    linarith
  have hoscω : osc f (Metric.closedBall z (2 * r)) = (ω - 1) * r ^ γ := by
    rw [hω, roughness, ← hz, Real.rpow_neg hr.le]
    field_simp
    ring
  have hb : ∀ a ∈ Metric.closedBall z (2 * r), |f a - f z| ≤ (ω - 1) * r ^ γ := by
    intro a ha
    rw [← hoscω, ← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem ((isCompact_closedBall z (2 * r)).image f.continuous).isBounded
      (mem_image_of_mem _ ha) (mem_image_of_mem _ (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨⟨c, hc0, hc1, hcU⟩, ⟨d, hd0, hd1, hdU⟩⟩ := harms
  have hfz1 : h - (ω + 2) * r ^ γ < f z := by
    have h1 := (abs_le.1 (hb _ hc0)).2
    have h2 : h - 3 * r ^ γ < f (c 0) := hcU 0
    linarith
  have hfz2 : f z < h + (ω + 2) * r ^ γ := by
    have h1 := (abs_le.1 (hb _ hd0)).1
    have h2 : f (d 0) < h + 3 * r ^ γ := hdU 0
    linarith
  have h3ω : (ω + 2) * r ^ γ ≤ 3 * ω * r ^ γ :=
    mul_le_mul_of_nonneg_right (by linarith) hrγ.le
  have h6ω : (ω + 5) * r ^ γ ≤ 6 * ω * r ^ γ :=
    mul_le_mul_of_nonneg_right (by linarith) hrγ.le
  refine ⟨?_, fun s t hs hst htρ => ⟨?_, ?_⟩⟩
  · rw [abs_le]
    constructor <;> linarith
  · refine crossesAnnulus_of_escapes (z := z) (r := 2 * r) (ρ := ρ)
      (U := {x | h - 3 * r ^ γ < f x}) ⟨c, hc0, hc1, hcU⟩ hs hst htρ fun w hw => ?_
    change -(6 * ω * r ^ γ) < f (z + w) - f z
    have : h - 3 * r ^ γ < f (z + w) := hw
    linarith
  · refine crossesAnnulus_of_escapes (z := z) (r := 2 * r) (ρ := ρ)
      (U := {x | f x < h + 3 * r ^ γ}) ⟨d, hd0, hd1, hdU⟩ hs hst htρ fun w hw => ?_
    change f (z + w) - f z < - -(6 * ω * r ^ γ)
    have : f (z + w) < h + 3 * r ^ γ := hw
    linarith

end PlanarASD
