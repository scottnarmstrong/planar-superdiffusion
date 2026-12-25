module

public import PlanarASD.Defs.Groups
public import PlanarASD.Defs.Shells
public import PlanarASD.Defs.Square
public import PlanarASD.Defs.Noise
public import PlanarASD.Proofs.Counting.Several.Tools

/-! The regions of the groups and their correlations, proof of Lemma 7.4: for disjoint groups, for
nested groups, and for a group and the disk around a centre. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Several

variable {m : ℕ}

/-- The centre `z_U` of a group: that of its smallest index. -/
noncomputable def centre (r : ℝ) (k : Fin m → Fin 2 → ℤ) (U : Finset (Fin m)) : Plane :=
  if h : U.Nonempty then meshCentre r (k (U.min' h)) else 0

/-- The groups with their radii, and the size of `K` that the geometry uses. -/
structure Geometry (γ ρ K b r : ℝ) (k : Fin m → Fin 2 → ℤ) (𝒰 : Finset (Finset (Fin m)))
    (d D : Finset (Fin m) → ℝ) (L R : Finset (Fin m) → Finset (Fin m))
    (s t : Finset (Fin m) → ℝ) : Prop where
  grouping : IsTreeGrouping (fun i => meshCentre r (k i)) r 𝒰 d D L R
  radii : IsGroupRadii γ ρ K b 𝒰 d D s t
  r_pos : 0 < r
  b_one : 1 ≤ b
  gamma_pos : 0 < γ
  big : 20 ≤ K
  big_card : 3 * (m : ℝ) ≤ K
  sep : ∀ i j, i ≠ j → K * r ≤ ‖meshCentre r (k i) - meshCentre r (k j)‖

variable {γ ρ K b r : ℝ} {k : Fin m → Fin 2 → ℤ} {𝒰 : Finset (Finset (Fin m))}
  {d D : Finset (Fin m) → ℝ} {L R : Finset (Fin m) → Finset (Fin m)}
  {s t : Finset (Fin m) → ℝ} {U U' : Finset (Fin m)}

namespace Geometry

variable (h : Geometry γ ρ K b r k 𝒰 d D L R s t)
include h

theorem centre_eq (hU : U ∈ 𝒰) :
    ∃ i ∈ U, (∀ j ∈ U, i ≤ j) ∧ centre r k U = meshCentre r (k i) := by
  have ne := h.grouping.nonempty U hU
  exact ⟨U.min' ne, U.min'_mem ne, fun j hj => U.min'_le j hj, dite_eq_left ne⟩

theorem le_d (hU : U ∈ 𝒰) : r ≤ d U := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact le_inner h.grouping h.r_pos (le_trans (by linarith) h.big_card) h.sep hU

theorem d_pos (hU : U ∈ 𝒰) : 0 < d U := h.r_pos.trans_le (h.le_d hU)

theorem D_pos (hU : U ∈ 𝒰) : 0 < D U :=
  outer_pos h.grouping h.r_pos (fun _ hV => h.le_d hV) hU

theorem K_pos : 0 < K := lt_of_lt_of_le (by norm_num) h.big

theorem K_one : 1 ≤ K := le_trans (by norm_num) h.big

theorem one_le_root : 1 ≤ b ^ (1 / γ) :=
  Real.one_le_rpow h.b_one (div_nonneg zero_le_one h.gamma_pos.le)

theorem K_d_le_s (hU : U ∈ 𝒰) : K * d U ≤ s U := by
  refine le_trans ?_ (h.radii.inner U hU).2.1
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h.K_pos.le h.one_le_root)
    (h.d_pos hU).le

theorem s_pos (hU : U ∈ 𝒰) : 0 < s U := by
  obtain ⟨n, hn⟩ := (h.radii.inner U hU).1
  rw [hn]
  positivity

theorem t_le (hU : U ∈ 𝒰) (hne : U ≠ Finset.univ) : t U ≤ D U / K := by
  rw [div_eq_inv_mul]
  exact (h.radii.outer U hU hne).2.1

/-- Disjoint groups. -/
theorem separated (hU : U ∈ 𝒰) (hU' : U' ∈ 𝒰) (hd : Disjoint U U') :
    U ≠ Finset.univ ∧ U' ≠ Finset.univ ∧ D U ≤ ‖centre r k U - centre r k U'‖ ∧
      D U' ≤ ‖centre r k U - centre r k U'‖ := by
  obtain ⟨p, hp, -, ep⟩ := h.centre_eq hU
  obtain ⟨q, hq, -, eq'⟩ := h.centre_eq hU'
  have pU' : p ∉ U' := Finset.disjoint_left.1 hd hp
  have qU : q ∉ U := Finset.disjoint_right.1 hd hq
  refine ⟨fun e => qU (e ▸ Finset.mem_univ _), fun e => pU' (e ▸ Finset.mem_univ _), ?_, ?_⟩
  · rw [ep, eq']
    exact h.grouping.outer_le_dist U hU p hp q qU
  · rw [norm_sub_rev, ep, eq']
    exact h.grouping.outer_le_dist U' hU' q hq p pU'

/-- Nested groups. -/
theorem inside (hU : U ∈ 𝒰) (hU' : U' ∈ 𝒰) (hsub : U' ⊂ U) :
    t U' ≤ d U / K ∧ ‖centre r k U' - centre r k U‖ ≤ (m - 1) * d U := by
  obtain ⟨p, hp, -, ep⟩ := h.centre_eq hU
  obtain ⟨q, hq, -, eq'⟩ := h.centre_eq hU'
  have ne' : U' ≠ Finset.univ := fun e => hsub.not_subset (e ▸ Finset.subset_univ _)
  refine ⟨(h.t_le hU' ne').trans
    (div_le_div_of_nonneg_right (outer_le_inner h.grouping hU hU' hsub) h.K_pos.le), ?_⟩
  rw [eq', ep]
  exact h.grouping.dist_le_inner U hU q (hsub.subset hq) p hp

/-- A centre that belongs to the group. -/
theorem near_centre (hU : U ∈ 𝒰) {a : Fin m} (ha : a ∈ U) :
    ‖meshCentre r (k a) - centre r k U‖ ≤ (m - 1) * d U := by
  obtain ⟨p, hp, -, ep⟩ := h.centre_eq hU
  rw [ep]
  exact h.grouping.dist_le_inner U hU a ha p hp

/-- A centre that does not belong to the group. -/
theorem far_centre (hU : U ∈ 𝒰) {a : Fin m} (ha : a ∉ U) :
    U ≠ Finset.univ ∧ K * r ≤ ‖meshCentre r (k a) - centre r k U‖ ∧
      D U ≤ ‖meshCentre r (k a) - centre r k U‖ := by
  obtain ⟨p, hp, -, ep⟩ := h.centre_eq hU
  refine ⟨fun e => ha (e ▸ Finset.mem_univ _), ?_, ?_⟩
  · rw [ep]
    exact h.sep a p fun e => ha (e ▸ hp)
  · rw [norm_sub_rev, ep]
    exact h.grouping.outer_le_dist U hU p hp a ha

end Geometry

/-- The decay of the correlations, `DecayOfCorrelations` for one `γ`. -/
@[expose] def Decay (μ : Measure ℝ) (γ : ℝ) (φ : Plane → ℝ) (Cd ξ : ℝ) : Prop :=
  ∀ (z y : Plane) (r R : ℝ), 0 < r → 10 * r ≤ R →
    (‖z - y‖ ≤ R / 3 → HSLe (incSpace μ γ φ z (Metric.closedBall z r))
      (incSpace μ γ φ y (Metric.ball y R)ᶜ) (Cd * (r / R) ^ ξ)) ∧
    ∀ s : ℝ, 0 < s → 10 * s ≤ R → ‖z - y‖ = R →
      HSLe (incSpace μ γ φ z (Metric.closedBall z r)) (incSpace μ γ φ y (Metric.closedBall y s))
        (Cd * (r * s / R ^ 2) ^ ξ)

/-- The decay in powers of `3`. -/
private theorem decay_le {Cd ξ q : ℝ} (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) (hq : 0 ≤ q) (n : ℕ)
    (h : q ≤ ((3 : ℝ) ^ n)⁻¹) : Cd * q ^ ξ ≤ Cd * (3 : ℝ) ^ (-(ξ * n)) := by
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hq h hξ).trans_eq ?_) hCd
  rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast,
    Real.inv_rpow (by positivity)]

variable {μ : Measure ℝ} {φ : Plane → ℝ} {Cd ξ : ℝ} {g : ℕ}

/-- The bound for two balls at the distance of their centres. -/
private theorem two_balls (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) {z y : Plane}
    {X r1 r2 : ℝ} (e : ‖z - y‖ = X) (r10 : 0 < r1) (r20 : 0 < r2) (h1 : 10 * r1 ≤ X)
    (h2 : 10 * r2 ≤ X) (n : ℕ) (hq : r1 * r2 * 3 ^ n ≤ X ^ 2) :
    HSLe (incSpace μ γ φ z (Metric.closedBall z r1)) (incSpace μ γ φ y (Metric.closedBall y r2))
      (Cd * (3 : ℝ) ^ (-(ξ * n))) := by
  have X0 : 0 < X := by linarith
  have H := (dec z y r1 X r10 h1).2 r2 r20 h2 e
  have q0 : 0 ≤ r1 * r2 / X ^ 2 := div_nonneg (mul_nonneg r10.le r20.le) (sq_nonneg _)
  refine H.mono le_rfl le_rfl (mul_nonneg hCd (Real.rpow_nonneg q0 _))
    (decay_le hCd hξ q0 n ?_)
  rw [div_le_iff₀ (pow_pos X0 2), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hq

/-- The bound for a small ball and the exterior of a large one. -/
private theorem ball_exterior (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) {z y : Plane}
    {X r1 : ℝ} (e : ‖z - y‖ ≤ X / 3) (r10 : 0 < r1) (h1 : 10 * r1 ≤ X) (n : ℕ)
    (hq : r1 * 3 ^ n ≤ X) :
    HSLe (incSpace μ γ φ z (Metric.closedBall z r1)) (incSpace μ γ φ y (Metric.ball y X)ᶜ)
      (Cd * (3 : ℝ) ^ (-(ξ * n))) := by
  have X0 : 0 < X := by linarith
  have H := (dec z y r1 X r10 h1).1 e
  have q0 : 0 ≤ r1 / X := div_nonneg r10.le X0.le
  refine H.mono le_rfl le_rfl (mul_nonneg hCd (Real.rpow_nonneg q0 _))
    (decay_le hCd hξ q0 n ?_)
  rw [div_le_iff₀ X0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hq

namespace Geometry

variable (h : Geometry γ ρ K b r k 𝒰 d D L R s t)
include h

theorem hs_disjoint (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) (Kg : 2 * 3 ^ g ≤ K)
    (hU : U ∈ 𝒰) (hU' : U' ∈ 𝒰) (hd : Disjoint U U') (tU : 0 < t U) (tU' : 0 < t U')
    (i j : ℕ) :
    HSLe (incSpace μ γ φ (centre r k U) (Metric.closedBall (centre r k U) (t U / 3 ^ i)))
      (incSpace μ γ φ (centre r k U') (Metric.closedBall (centre r k U') (t U' / 3 ^ j)))
      (Cd * (3 : ℝ) ^ (-(ξ * ((g + i + j : ℕ) : ℝ)))) := by
  obtain ⟨ne, ne', X1, X2⟩ := h.separated hU hU' hd
  have K0 := h.K_pos
  have K20 := h.big
  have X0 : 0 < ‖centre r k U - centre r k U'‖ := (h.D_pos hU).trans_le X1
  generalize eX : ‖centre r k U - centre r k U'‖ = X at X0 X1 X2
  have small : ∀ V ∈ 𝒰, V ≠ Finset.univ → 0 < t V → D V ≤ X → ∀ i : ℕ,
      0 < t V / 3 ^ i ∧ t V / 3 ^ i * 3 ^ i ≤ X / K ∧ 10 * (t V / 3 ^ i) ≤ X := by
    intro V hV hne tV hX i
    have h1 : t V ≤ X / K := (h.t_le hV hne).trans (div_le_div_of_nonneg_right hX K0.le)
    have h3 : t V / 3 ^ i ≤ t V := div_le_self tV.le (one_le_pow₀ (by norm_num))
    have h4 : X / K ≤ X / 10 := div_le_div_of_nonneg_left X0.le (by norm_num) (by linarith)
    exact ⟨div_pos tV (by positivity),
      (div_mul_cancel₀ (t V) (by positivity)).le.trans h1, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := small U hU ne tU X1 i
  obtain ⟨b1, b2, b3⟩ := small U' hU' ne' tU' X2 j
  refine two_balls dec hCd hξ eX a1 b1 a3 b3 _ ?_
  generalize t U / 3 ^ i = r1 at a1 a2 ⊢
  generalize t U' / 3 ^ j = r2 at b1 b2 ⊢
  have h1 : (r1 * 3 ^ i) * (r2 * 3 ^ j) ≤ (X / K) * (X / K) :=
    mul_le_mul a2 b2 (by positivity) (div_nonneg X0.le K0.le)
  have h2 : (3 : ℝ) ^ g ≤ K ^ 2 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) g]
  calc r1 * r2 * 3 ^ (g + i + j) = 3 ^ g * ((r1 * 3 ^ i) * (r2 * 3 ^ j)) := by
        rw [pow_add, pow_add]
        ring
    _ ≤ K ^ 2 * ((X / K) * (X / K)) := mul_le_mul h2 h1 (by positivity) (sq_nonneg _)
    _ = X ^ 2 := by
        field_simp

theorem hs_nested (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) (Kg : 2 * 3 ^ g ≤ K)
    (hU : U ∈ 𝒰) (hU' : U' ∈ 𝒰) (hsub : U' ⊂ U) (tU' : 0 < t U') (i j : ℕ) :
    HSLe (incSpace μ γ φ (centre r k U') (Metric.closedBall (centre r k U') (t U' / 3 ^ i)))
      (incSpace μ γ φ (centre r k U) (Metric.ball (centre r k U) (3 ^ j * s U))ᶜ)
      (Cd * (3 : ℝ) ^ (-(ξ * ((g + i + j : ℕ) : ℝ)))) := by
  obtain ⟨t1, dist⟩ := h.inside hU hU' hsub
  have K0 := h.K_pos
  have K20 := h.big
  have dU := h.d_pos hU
  have r10 : 0 < t U' / 3 ^ i := div_pos tU' (by positivity)
  have X1 : 3 ^ j * (K * d U) ≤ 3 ^ j * s U :=
    mul_le_mul_of_nonneg_left (h.K_d_le_s hU) (by positivity)
  have X2 : K * d U ≤ 3 ^ j * s U :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans X1
  have r12 : t U' / 3 ^ i * 3 ^ i ≤ d U / K :=
    (div_mul_cancel₀ (t U') (by positivity)).le.trans t1
  have r13 : t U' / 3 ^ i ≤ d U := (div_le_self tU'.le (one_le_pow₀ (by norm_num))).trans
    (t1.trans (div_le_self dU.le h.K_one))
  have h10 : 10 * d U ≤ K * d U := mul_le_mul_of_nonneg_right (by linarith) dU.le
  have h3m : 3 * ((m : ℝ) - 1) * d U ≤ K * d U :=
    mul_le_mul_of_nonneg_right (by linarith [h.big_card]) dU.le
  refine ball_exterior dec hCd hξ (by linarith) r10 (by linarith) _ ?_
  generalize t U' / 3 ^ i = r1 at r10 r12 ⊢
  have h2 : (3 : ℝ) ^ g ≤ K ^ 2 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) g]
  calc r1 * 3 ^ (g + i + j) = 3 ^ j * (3 ^ g * (r1 * 3 ^ i)) := by
        rw [pow_add, pow_add]
        ring
    _ ≤ 3 ^ j * (K ^ 2 * (d U / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 r12 (by positivity) (sq_nonneg _))
          (by positivity)
    _ = 3 ^ j * (K * d U) := by
        field_simp
    _ ≤ 3 ^ j * s U := X1

theorem hs_disk (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ) (Kg : 2 * 3 ^ g ≤ K)
    (hU : U ∈ 𝒰) (tU : 0 < t U) (a : Fin m) (j : ℕ) {S : Set Plane}
    (hout : S ⊆ (Metric.ball (centre r k U) (3 ^ j * s U))ᶜ)
    (hin : S ⊆ Metric.closedBall (centre r k U) (t U / 3 ^ j)) :
    HSLe (incSpace μ γ φ (meshCentre r (k a)) (Metric.closedBall (meshCentre r (k a)) (2 * r)))
      (incSpace μ γ φ (centre r k U) S) (Cd * (3 : ℝ) ^ (-(ξ * ((g + j : ℕ) : ℝ)))) := by
  have K0 := h.K_pos
  have K20 := h.big
  have dU := h.d_pos hU
  have r0 := h.r_pos
  have r2 : (0 : ℝ) < 2 * r := by positivity
  have rd := h.le_d hU
  have p0 : 0 ≤ Cd * (3 : ℝ) ^ (-(ξ * ((g + j : ℕ) : ℝ))) :=
    mul_nonneg hCd (Real.rpow_nonneg (by norm_num) _)
  by_cases ha : a ∈ U
  · have X1 : 3 ^ j * (K * d U) ≤ 3 ^ j * s U :=
      mul_le_mul_of_nonneg_left (h.K_d_le_s hU) (by positivity)
    have X2 : K * d U ≤ 3 ^ j * s U :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans X1
    have h20 : 20 * r ≤ K * d U := mul_le_mul K20 rd r0.le K0.le
    have h3m : 3 * ((m : ℝ) - 1) * d U ≤ K * d U :=
      mul_le_mul_of_nonneg_right (by linarith [h.big_card]) dU.le
    have dist := h.near_centre hU ha
    refine (ball_exterior dec hCd hξ (z := meshCentre r (k a)) (y := centre r k U)
      (X := 3 ^ j * s U) (r1 := 2 * r) (by linarith) r2 (by linarith) (g + j) ?_).mono le_rfl
      (incSpace_mono hout) p0 le_rfl
    calc 2 * r * 3 ^ (g + j) = 3 ^ j * ((2 * 3 ^ g) * r) := by
          rw [pow_add]
          ring
      _ ≤ 3 ^ j * (K * d U) :=
          mul_le_mul_of_nonneg_left (mul_le_mul Kg rd r0.le K0.le) (by positivity)
      _ ≤ 3 ^ j * s U := X1
  · obtain ⟨ne, X1, X2⟩ := h.far_centre hU ha
    have X0 : 0 < ‖meshCentre r (k a) - centre r k U‖ := lt_of_lt_of_le (by positivity) X1
    generalize eX : ‖meshCentre r (k a) - centre r k U‖ = X at X0 X1 X2
    have r10 : 0 < t U / 3 ^ j := div_pos tU (by positivity)
    have t1 : t U ≤ X / K := (h.t_le hU ne).trans (div_le_div_of_nonneg_right X2 K0.le)
    have r12 : t U / 3 ^ j * 3 ^ j ≤ X / K :=
      (div_mul_cancel₀ (t U) (by positivity)).le.trans t1
    have r13 : t U / 3 ^ j ≤ X / K := (div_le_self tU.le (one_le_pow₀ (by norm_num))).trans t1
    have h4 : X / K ≤ X / 10 := div_le_div_of_nonneg_left X0.le (by norm_num) (by linarith)
    have h20 : 20 * r ≤ K * r := mul_le_mul_of_nonneg_right K20 r0.le
    refine (two_balls dec hCd hξ eX r2 r10 (by linarith) (by linarith) (g + j) ?_).mono le_rfl
      (incSpace_mono hin) p0 le_rfl
    generalize t U / 3 ^ j = r1 at r10 r12 ⊢
    have h1 : 2 * r ≤ 2 * X / K := by
      rw [le_div_iff₀ K0]
      nlinarith
    have h2 : (2 : ℝ) * 3 ^ g ≤ K := Kg
    calc 2 * r * r1 * 3 ^ (g + j) = (2 * r) * (3 ^ g * (r1 * 3 ^ j)) := by
          rw [pow_add]
          ring
      _ ≤ (2 * X / K) * ((K / 2) * (X / K)) :=
          mul_le_mul h1 (mul_le_mul (by linarith) r12 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = X ^ 2 / K := by
          field_simp
      _ ≤ X ^ 2 := div_le_self (sq_nonneg _) h.K_one

end Geometry

end PlanarASD.Several
