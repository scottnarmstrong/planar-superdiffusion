module

public import PlanarASD.Statements.Crossings.Depth
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Crossings.Depth.TwoPoints
import PlanarASD.Proofs.Topology.ShortPaths
import PlanarASD.Proofs.Topology.Thresholds

/-! # A finite list of pairs of points

Proof of `ShallowList.Stmt`, proof of Proposition 6.2. The net at the depth `θ` is the net of
`PathNets` at the distance `θ ^ q`, with `q β₀ ≥ 4`. -/

public section

open Set

namespace PlanarASD

/-- Along a path of diameter `θ ^ q` a function with the Hölder constant `δ⁻¹` stays above `b`, and
so the path does not leave the component, proof of Proposition 6.2. -/
private theorem mem_component_of_path {B : Set Plane} {f : B → ℝ} {δ θ β b : ℝ} {q : ℕ}
    (hθ : 0 < θ) (hθδ : θ ≤ δ) (hδ : δ < 1) (hβ : 0 < β) (hq : 4 ≤ q * β)
    (hf : ∀ x y, |f x - f y| ≤ δ⁻¹ * dist x y ^ β) {u u' : B} (hu : b + θ ^ 2 < f u)
    (h : JoinedIn (B ∩ Metric.closedBall u.1 (θ ^ q)) u.1 u'.1) :
    u' ∈ connectedComponentIn {y | b < f y} u := by
  obtain ⟨c, hc⟩ := h
  let c' : unitInterval → B := fun t => ⟨c t, (hc t).1⟩
  have hc' : Continuous c' := c.continuous.subtype_mk _
  have hin : ∀ t, b < f (c' t) := fun t => by
    have h1 : dist u (c' t) ^ β ≤ θ ^ 4 := by
      have hd : dist u (c' t) ≤ θ ^ q := by
        rw [dist_comm]
        exact (hc t).2
      calc dist u (c' t) ^ β ≤ (θ ^ q) ^ β := Real.rpow_le_rpow dist_nonneg hd hβ.le
        _ = θ ^ (q * β) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
        _ ≤ θ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hθ (hθδ.trans hδ.le) hq
        _ = θ ^ 4 := by norm_cast
    have h2 : δ⁻¹ * dist u (c' t) ^ β ≤ θ ^ 3 := by
      calc δ⁻¹ * dist u (c' t) ^ β ≤ θ⁻¹ * θ ^ 4 :=
            mul_le_mul (inv_anti₀ hθ hθδ) h1 (by positivity) (by positivity)
        _ = θ ^ 3 := by field_simp
    have h3 : θ ^ 3 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ.le (hθδ.trans hδ.le) (by norm_num)
    linarith [(abs_le.1 (hf u (c' t))).2]
  have h := (isPreconnected_range hc').subset_connectedComponentIn (F := {y | b < f y})
    (x := u) ⟨0, Subtype.ext c.source⟩ (range_subset_iff.2 hin)
  exact h ⟨1, Subtype.ext c.target⟩

/-- **A finite list**, proof of Proposition 6.2. -/
theorem ShallowList.proof : ShallowList.Stmt := by
  intro B hB d β₀ hd hβ₀
  obtain ⟨δ₁, ⟨hδ₁, hδ₁1⟩, htwo⟩ := TwoPoints.proof d hd
  obtain ⟨C, hC, hnet⟩ := PathNets.proof B hB
  obtain ⟨q, hq⟩ := exists_nat_ge (4 / β₀)
  have hqβ : 4 ≤ q * β₀ := (div_le_iff₀ hβ₀).1 hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hqβ
  have hN : ∀ θ : ℝ, ∃ N : Finset B, θ ∈ Ioc (0 : ℝ) 1 → (N.card : ℝ) ≤ C * θ⁻¹ ^ (2 * q) ∧
      ∀ x : B, ∃ y ∈ N, JoinedIn (B ∩ Metric.closedBall x.1 (θ ^ q)) x.1 y.1 := by
    classical
    intro θ
    by_cases hθ : θ ∈ Ioc (0 : ℝ) 1
    swap
    · exact ⟨∅, fun h => absurd h hθ⟩
    obtain ⟨N, hNB, hcard, hN⟩ := hnet (θ ^ q) ⟨pow_pos hθ.1 q, pow_le_one₀ hθ.1.le hθ.2⟩
    refine ⟨N.subtype (· ∈ B), fun _ => ⟨?_, fun x => ?_⟩⟩
    · have h1 : (N.subtype (· ∈ B)).card ≤ N.card := by
        rw [Finset.card_subtype]
        exact Finset.card_filter_le _ _
      refine (Nat.cast_le.2 h1).trans (hcard.trans_eq ?_)
      rw [mul_comm 2 q, pow_mul, inv_pow θ q]
    · obtain ⟨y, hy, hj⟩ := hN x.1 x.2
      exact ⟨⟨y, hNB hy⟩, Finset.mem_subtype.2 hy, hj⟩
  choose N hN using hN
  refine ⟨min δ₁ ((1 / 2) ^ 16), ⟨by positivity, (min_le_left _ _).trans_lt hδ₁1⟩, C, 2 * q, N,
    hC, fun θ hθ => (hN θ hθ).1, ?_⟩
  intro δ hδ β hβ f hf b x hdiam hup
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := (hδ.2.trans (min_le_left _ _)).trans_lt hδ₁1
  set G := connectedComponentIn {y | b < f y} x with hG
  let F : Plane → ℝ := Function.extend Subtype.val f 0
  have hF : ∀ y : B, F y.1 = f y := fun y => Subtype.val_injective.extend_apply f 0 y
  have hGF : ∀ y ∈ Subtype.val '' G, b < F y ∧ F y ≤ b + δ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hF]
    exact ⟨(connectedComponentIn_subset _ _ hy : y ∈ {y | b < f y}), hup y hy⟩
  obtain ⟨k, s, hs⟩ := ProjectionInterval.proof (Subtype.val '' G) d
    (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn) hd
    (by rwa [isometry_subtype_coe.diam_image])
  obtain ⟨j, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, hfu, hfv, hmid⟩ :=
    htwo δ ⟨hδ0, hδ.2.trans (min_le_left _ _)⟩ _ F b k s hGF hs
  rw [hF] at hfu hfv
  set θ := δ ^ 2 ^ j with hθdef
  have hθ0 : 0 < θ := pow_pos hδ0 _
  have hθδ : θ ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (pow_ne_zero _ two_ne_zero)
  have hθ1 : θ ≤ 1 := hθδ.trans hδ1.le
  set η := θ ^ (1 / 16 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hθ0 _
  have hρ : θ ^ q ≤ η / 2 := by
    have h1 : θ = η ^ 16 := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
      norm_num
    have h2 : η ≤ 1 / 2 := by
      calc η ≤ ((1 / 2 : ℝ) ^ 16) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow hθ0.le (hθδ.trans (hδ.2.trans (min_le_right _ _))) (by norm_num)
        _ = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    calc θ ^ q ≤ θ := pow_le_of_le_one hθ0.le hθ1 hq0
      _ = η ^ 16 := h1
      _ ≤ η ^ 2 := pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num)
      _ ≤ η / 2 := by nlinarith
  have hβ0 : 0 < β := hβ₀.trans_le hβ.1
  have hqβ' : 4 ≤ q * β := hqβ.trans (mul_le_mul_of_nonneg_left hβ.1 (Nat.cast_nonneg q))
  obtain ⟨u', hu', hju⟩ := (hN θ ⟨hθ0, hθ1⟩).2 u
  obtain ⟨v', hv', hjv⟩ := (hN θ ⟨hθ0, hθ1⟩).2 v
  have hmem : ∀ {y y' : B}, y ∈ G → b + θ ^ 2 < f y →
      JoinedIn (B ∩ Metric.closedBall y.1 (θ ^ q)) y.1 y'.1 → y' ∈ G := by
    intro y y' hy h1 h2
    rw [hG, connectedComponentIn_eq hy]
    exact mem_component_of_path hθ0 hθδ hδ1 hβ0 hqβ' hf h1 h2
  have hu'G := hmem hu hfu hju
  have hv'G := hmem hv hfv hjv
  have hco : ∀ {y y' : B}, JoinedIn (B ∩ Metric.closedBall y.1 (θ ^ q)) y.1 y'.1 →
      |y'.1 k - y.1 k| ≤ η / 2 := by
    intro y y' h
    have h1 := PiLp.norm_apply_le (y'.1 - y.1) k
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
    exact h1.trans ((Metric.mem_closedBall.1 h.target_mem.2).trans hρ)
  have hu1 := abs_le.1 (hco hju)
  have hv1 := abs_le.1 (hco hjv)
  have hcomp : connectedComponentIn {y | b < f y} u' = G := (connectedComponentIn_eq hu'G).symm
  refine ⟨j, k, u', hu', v', hv', by linarith [hu1.2, hv1.1], b, ?_, ?_⟩
  · rwa [hcomp]
  · rintro y ⟨hy, hyV⟩
    rw [hcomp] at hy
    have h1 := abs_lt.1 (show |y.1 k - (u'.1 k + v'.1 k) / 2| < η / 2 from hyV)
    have h2 := hmid y.1 ⟨y, hy, rfl⟩ (by linarith [hu1.1, hu1.2, hv1.1]) (by
      linarith [hu1.2, hv1.1, hv1.2])
    rwa [hF] at h2

end PlanarASD
