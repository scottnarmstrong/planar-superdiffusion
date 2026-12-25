module

public import PlanarASD.Statements.Counting.Several
public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Proofs.Counting.Several.Regions
public import PlanarASD.Proofs.Counting.Several.Compare
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Closing.Close3

/-! # The probability of all crossings (`GroupsCrossed.Stmt`), (7.10), proof of Lemma 7.4

`FieldComparison` with one region for each group and one for the disk around a centre, with the
correlations bounded by `DecayOfCorrelations`. The crossings and the roughness enter through the
statements `CrossingLayers`, `CrossPower` and `RoughnessTail`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

namespace Several

private theorem hsle_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G G' : Submodule ℝ H} {c : ℝ} (h : HSLe G G' c) : HSLe G' G c := by
  intro m n e e' he he' h1 h2
  refine le_trans (le_of_eq ?_) (h n m e' e he' he h2 h1)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

private theorem hsle_bot_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Submodule ℝ H) (c : ℝ) : HSLe ⊥ G c := by
  intro m n e e' he _ h1 _
  have : IsEmpty (Fin m) := ⟨fun i => by
    have h := he.norm_eq_one i
    rw [(Submodule.mem_bot ℝ).mp (h1 i), norm_zero] at h
    exact zero_ne_one h⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  exact sq_nonneg c

private theorem incSpace_bot (μ : Measure ℝ) (γ : ℝ) (φ : Plane → ℝ) (z : Plane) :
    incSpace μ γ φ z ∅ = ⊥ := by
  simp [incSpace]

/-- A crossing exponent is not negative. -/
theorem exponent_nonneg {φ : Plane → ℝ} {μ : Measure ℝ} {γ α : ℝ}
    (hα : IsCrossingExponent φ μ γ α) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)) (hψ : IsStream φ μ γ P ψ) : 0 ≤ α := by
  obtain ⟨C, hC, h⟩ := hα
  by_contra hneg
  have h1 : (1 : ℝ) < 3 ^ (-α) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
  have h2 := ((h Ω P ψ hψ (n + 1) (by omega)).1).trans prob_le_one
  rw [ENNReal.ofReal_le_one, inv_mul_le_iff₀ hC, mul_one] at h2
  have e : (3 : ℝ) ^ (-(α * ((n + 1 : ℕ) : ℝ))) = (3 ^ (-α)) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
  rw [e] at h2
  have h3 : (3 ^ (-α) : ℝ) ^ n ≤ (3 ^ (-α)) ^ (n + 1) := pow_le_pow_right₀ h1.le (by omega)
  linarith

variable {m : ℕ} {γ ρ K b r α : ℝ} {k : Fin m → Fin 2 → ℤ} {𝒰 : Finset (Finset (Fin m))}
  {d D : Finset (Fin m) → ℝ} {L R : Finset (Fin m) → Finset (Fin m)}
  {s t : Finset (Fin m) → ℝ} {U : Finset (Fin m)}

/-- `s_U / t_U ≤ 9 K² b^{1/γ} d_U / (ρ d_Û)`, whether or not the group has an annulus. -/
theorem radii_ratio (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : U ∈ 𝒰) : 0 < t U ∧ s U / t U ≤ 9 * K ^ 2 / ρ * b ^ (1 / γ) * (d U / D U) := by
  have K0 := h.K_pos
  have K1 := h.K_one
  have dU := h.d_pos hU
  have DU := h.D_pos hU
  have b0 : 0 < b := lt_of_lt_of_le one_pos h.b_one
  have low : (if U = Finset.univ then ρ else D U / K) < 3 * t U ∧ 0 < t U := by
    split_ifs with hu
    · have h1 := h.radii.outer_univ.2.2
      rw [hu]
      exact ⟨h1, by linarith⟩
    · have h1 := (h.radii.outer U hU hu).2.2
      rw [inv_mul_eq_div] at h1
      have : 0 < D U / K := div_pos DU K0
      exact ⟨h1, by linarith⟩
  have tU := low.2
  refine ⟨tU, ?_⟩
  rw [div_le_iff₀ tU]
  have X0 : 0 < b ^ (1 / γ) := Real.rpow_pos_of_pos b0 _
  refine (h.radii.inner U hU).2.2.le.trans ?_
  have lb : D U * ρ / (3 * K) ≤ t U := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := low.1
    split_ifs at h1 with hu
    · have e : D U = 1 := by rw [hu, h.grouping.outer_univ]
      have h2 : ρ * 1 ≤ 3 * t U * K := mul_le_mul h1.le K1 zero_le_one (by linarith)
      rw [e]
      linarith
    · rw [div_lt_iff₀ K0] at h1
      have : D U * ρ ≤ D U * 1 := mul_le_mul_of_nonneg_left hρ1 DU.le
      linarith
  have e1 : 9 * K ^ 2 / ρ * b ^ (1 / γ) * (d U / D U) * (D U * ρ / (3 * K)) =
      3 * (K * b ^ (1 / γ) * d U) := by
    field_simp
    ring
  rw [← e1]
  exact mul_le_mul_of_nonneg_left lb (by positivity)

/-- The product of the bounds for the single groups. -/
theorem prod_bound (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hα : 0 ≤ α)
    (x : Finset (Fin m) → ℝ) (x0 : ∀ U, 0 ≤ x U) {C1 A1 : ℝ} (hC1 : 1 ≤ C1) (hA1 : 1 ≤ A1)
    (each : ∀ U ∈ 𝒰, x U ≤ C1 * (A1 * b ^ (1 / γ) * (d U / D U)) ^ α) :
    ∏ U ∈ 𝒰, x U ≤ (C1 * A1 ^ α) ^ (2 ^ m) * b ^ (α / γ * 2 ^ m) * r ^ ((m : ℝ) * α) *
      ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) := by
  have r0 := h.r_pos
  have b0 : 0 < b := lt_of_lt_of_le one_pos h.b_one
  have A10 : 0 ≤ A1 := zero_le_one.trans hA1
  refine (Finset.prod_le_prod₀ (fun U _ => x0 U) each).trans ?_
  have split : ∀ U ∈ 𝒰, C1 * (A1 * b ^ (1 / γ) * (d U / D U)) ^ α =
      (C1 * A1 ^ α * b ^ (α / γ)) * (d U / D U) ^ α := by
    intro U hU
    have h1 : 0 ≤ d U / D U := div_nonneg (h.d_pos hU).le (h.D_pos hU).le
    rw [Real.mul_rpow (mul_nonneg A10 (Real.rpow_nonneg b0.le _)) h1,
      Real.mul_rpow A10 (Real.rpow_nonneg b0.le _), ← Real.rpow_mul b0.le, one_div_mul_eq_div]
    ring
  rw [Finset.prod_congr rfl split, Finset.prod_mul_distrib, Finset.prod_const,
    Real.finsetProd_rpow _ _ (fun U hU => div_nonneg (h.d_pos hU).le (h.D_pos hU).le),
    Finset.prod_div_distrib, prod_inner h.grouping, prod_outer h.grouping]
  have dN : ∀ U ∈ 𝒰.filter (fun U => 2 ≤ U.card), 0 < d U := fun U hU =>
    h.d_pos (Finset.mem_filter.1 hU).1
  have P0 : 0 < ∏ U ∈ 𝒰 with 2 ≤ U.card, d U := Finset.prod_pos dN
  have frac : r ^ m * (∏ U ∈ 𝒰 with 2 ≤ U.card, d U) / ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ 2 =
      r ^ m * (∏ U ∈ 𝒰 with 2 ≤ U.card, d U)⁻¹ := by
    rw [Finset.prod_pow]
    field_simp
  have pw : (r ^ m * (∏ U ∈ 𝒰 with 2 ≤ U.card, d U)⁻¹) ^ α =
      r ^ ((m : ℝ) * α) * ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) := by
    rw [Real.mul_rpow (pow_nonneg r0.le _) (inv_nonneg.2 P0.le), Real.rpow_mul r0.le,
      Real.rpow_natCast, Real.inv_rpow P0.le, ← Real.rpow_neg P0.le,
      Real.finsetProd_rpow _ _ (fun U hU => (dN U hU).le)]
  rw [frac, pw, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg r0.le _)) (Finset.prod_nonneg fun U hU => Real.rpow_nonneg (dN U hU).le _)
  have card : 𝒰.card ≤ 2 ^ m := by
    have := Finset.card_le_univ 𝒰
    rwa [Fintype.card_finset, Fintype.card_fin] at this
  have h1 : 1 ≤ C1 * A1 ^ α :=
    one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_rpow hA1 hα)
  have h2 : 1 ≤ b ^ (α / γ) := Real.one_le_rpow h.b_one (div_nonneg hα h.gamma_pos.le)
  rw [mul_pow]
  refine mul_le_mul (pow_le_pow_right₀ h1 card) ?_ (pow_nonneg (by linarith) _)
    (pow_nonneg (by linarith) _)
  refine (pow_le_pow_right₀ h2 card).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul b0.le]
  push_cast
  rfl

/-- The group has an annulus. -/
def HasAnnulus (𝒰 : Finset (Finset (Fin m))) (s t : Finset (Fin m) → ℝ) (U : Finset (Fin m)) :
    Prop := U ∈ 𝒰 ∧ s U < t U

open scoped Classical in
/-- The regions of a group: the annulus without `i` layers at both ends. -/
noncomputable def regions (r : ℝ) (k : Fin m → Fin 2 → ℤ) (𝒰 : Finset (Finset (Fin m)))
    (s t : Finset (Fin m) → ℝ) (n : Finset (Fin m) → ℕ) (U : Finset (Fin m)) : ℕ → Set Plane :=
  if HasAnnulus 𝒰 s t U then annulusLayers (centre r k U) (s U) (n U) 1 1 else fun _ => ∅

open scoped Classical in
/-- The event `𝒜_U` of the proof of Lemma 7.4; certain if the group has no annulus. -/
noncomputable def annulusEvent (γ r b : ℝ) (k : Fin m → Fin 2 → ℤ)
    (𝒰 : Finset (Finset (Fin m))) (s t : Finset (Fin m) → ℝ) (U : Finset (Fin m)) :
    Set C(Plane, ℝ) :=
  if HasAnnulus 𝒰 s t U then crossingAt (centre r k U) (s U) (t U) (-(12 * b * r ^ γ))
  else univ

/-- The regions of the disk around a centre. -/
def diskRegions (z : Plane) (r : ℝ) (i : ℕ) : Set Plane :=
  if i = 0 then Metric.closedBall z (2 * r) else ∅

theorem regions_empty {n : Finset (Fin m) → ℕ} (h : ¬HasAnnulus 𝒰 s t U) (i : ℕ) :
    regions r k 𝒰 s t n U i = ∅ := by
  classical
  rw [regions, ite_eq_right h]

theorem annulusEvent_univ (h : ¬HasAnnulus 𝒰 s t U) : annulusEvent γ r b k 𝒰 s t U = univ := by
  classical
  rw [annulusEvent, ite_eq_right h]

theorem regions_eq {n : Finset (Fin m) → ℕ} (h : HasAnnulus 𝒰 s t U) :
    regions r k 𝒰 s t n U = annulusLayers (centre r k U) (s U) (n U) 1 1 := by
  classical
  rw [regions, ite_eq_left h]

theorem annulusEvent_eq (h : HasAnnulus 𝒰 s t U) :
    annulusEvent γ r b k 𝒰 s t U =
      crossingAt (centre r k U) (s U) (t U) (-(12 * b * r ^ γ)) := by
  classical
  rw [annulusEvent, ite_eq_left h]

/-- The number of triadic steps of an annulus. -/
theorem steps (h : Geometry γ ρ K b r k 𝒰 d D L R s t) (hU : HasAnnulus 𝒰 s t U) :
    ∃ n : ℕ, 1 ≤ n ∧ t U = 3 ^ n * s U := by
  obtain ⟨hU, hst⟩ := hU
  obtain ⟨i, hi⟩ := (h.radii.inner U hU).1
  obtain ⟨j, hj⟩ : IsTriadic (t U) := by
    by_cases e : U = Finset.univ
    · rw [e]
      exact h.radii.outer_univ.1
    · exact (h.radii.outer U hU e).1
  rw [hi, hj] at hst ⊢
  have ij : i < j := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hst
  refine ⟨(j - i).toNat, by omega, ?_⟩
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  congr 1
  omega

/-- The height of `𝒜_U` in units of the inner radius. -/
theorem height (h : Geometry γ ρ K b r k 𝒰 d D L R s t) {h' : ℝ} (hh' : 0 < h')
    (Kh : (12 / h') ^ (1 / γ) ≤ K) (hU : U ∈ 𝒰) :
    0 ≤ 12 * b * r ^ γ / s U ^ γ ∧ 12 * b * r ^ γ / s U ^ γ ≤ h' ∧
      s U ^ γ * (12 * b * r ^ γ / s U ^ γ) = 12 * b * r ^ γ := by
  have sU := h.s_pos hU
  have r0 := h.r_pos
  have K0 := h.K_pos
  have b0 : 0 < b := lt_of_lt_of_le one_pos h.b_one
  have γ0 := h.gamma_pos
  have sg : 0 < s U ^ γ := Real.rpow_pos_of_pos sU _
  have rg : 0 < r ^ γ := Real.rpow_pos_of_pos r0 _
  refine ⟨div_nonneg (by positivity) sg.le, ?_, mul_div_cancel₀ _ sg.ne'⟩
  rw [div_le_iff₀ sg]
  have br : 0 < b ^ (1 / γ) := Real.rpow_pos_of_pos b0 _
  have h1 : K * b ^ (1 / γ) * r ≤ s U :=
    (mul_le_mul_of_nonneg_left (h.le_d hU) (mul_nonneg K0.le br.le)).trans
      (h.radii.inner U hU).2.1
  have h2 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg K0.le br.le) r0.le) h1 γ0.le
  rw [Real.mul_rpow (mul_nonneg K0.le br.le) r0.le, Real.mul_rpow K0.le br.le,
    ← Real.rpow_mul b0.le, one_div_mul_cancel γ0.ne', Real.rpow_one] at h2
  have p0 : 0 ≤ (12 / h') ^ (1 / γ) := Real.rpow_nonneg (by positivity) _
  have h3 : 12 / h' ≤ K ^ γ := by
    have := Real.rpow_le_rpow p0 Kh γ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel γ0.ne', Real.rpow_one] at this
  rw [div_le_iff₀ hh'] at h3
  calc 12 * b * r ^ γ ≤ K ^ γ * h' * b * r ^ γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 b0.le) rg.le
    _ = h' * (K ^ γ * b * r ^ γ) := by ring
    _ ≤ h' * s U ^ γ := mul_le_mul_of_nonneg_left h2 hh'.le

/-- The correlations of the regions of all spaces. -/
theorem hs_pairs (h : Geometry γ ρ K b r k 𝒰 d D L R s t) {μ : Measure ℝ} {φ : Plane → ℝ}
    {Cd ξ : ℝ} {g : ℕ} (dec : Decay μ γ φ Cd ξ) (hCd : 0 ≤ Cd) (hξ : 0 ≤ ξ)
    (Kg : 2 * 3 ^ g ≤ K) {n : Finset (Fin m) → ℕ}
    (hn : ∀ U, HasAnnulus 𝒰 s t U → t U = 3 ^ n U * s U) (a : Fin m)
    (x y : Option (Finset (Fin m))) (hxy : x ≠ y) (i j : ℕ) :
    HSLe (incSpace μ γ φ (x.elim (meshCentre r (k a)) (centre r k))
        (x.elim (diskRegions (meshCentre r (k a)) r) (regions r k 𝒰 s t n) i))
      (incSpace μ γ φ (y.elim (meshCentre r (k a)) (centre r k))
        (y.elim (diskRegions (meshCentre r (k a)) r) (regions r k 𝒰 s t n) j))
      (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
  have tpos : ∀ U, HasAnnulus 𝒰 s t U → 0 < t U := fun U hU => (h.s_pos hU.1).trans hU.2
  have empty : ∀ U, ¬HasAnnulus 𝒰 s t U → ∀ i,
      incSpace μ γ φ (centre r k U) (regions r k 𝒰 s t n U i) = ⊥ := fun U hU i => by
    rw [regions_empty hU, incSpace_bot]
  have inball : ∀ U, HasAnnulus 𝒰 s t U → ∀ i,
      regions r k 𝒰 s t n U i ⊆ Metric.closedBall (centre r k U) (t U / 3 ^ i) := by
    intro U hU i x hx
    rw [regions_eq hU] at hx
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ (by positivity), mul_comm, hn U hU]
    have := hx.2.1
    rwa [one_mul] at this
  have outball : ∀ U, HasAnnulus 𝒰 s t U → ∀ j,
      regions r k 𝒰 s t n U j ⊆ (Metric.ball (centre r k U) (3 ^ j * s U))ᶜ := by
    intro U hU j x hx
    rw [regions_eq hU] at hx
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    have := hx.1
    rwa [one_mul] at this
  have mono : ∀ (G G' H H' : Submodule ℝ (NoiseSpace μ)) (q : ℕ),
      HSLe G G' (Cd * (3 : ℝ) ^ (-(ξ * (q : ℝ)))) → H ≤ G → H' ≤ G' →
      HSLe H H' (Cd * (3 : ℝ) ^ (-(ξ * (q : ℝ)))) := fun G G' H H' q hs h1 h2 =>
    hs.mono h1 h2 (mul_nonneg hCd (Real.rpow_nonneg (by norm_num) _)) le_rfl
  have disk : ∀ (U : Finset (Fin m)) (i j : ℕ),
      HSLe (incSpace μ γ φ (meshCentre r (k a)) (diskRegions (meshCentre r (k a)) r i))
        (incSpace μ γ φ (centre r k U) (regions r k 𝒰 s t n U j))
        (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro U i j
    rcases eq_or_ne i 0 with rfl | hi
    swap
    · rw [show diskRegions (meshCentre r (k a)) r i = ∅ from ite_eq_right hi, incSpace_bot]
      exact hsle_bot_left _ _
    by_cases hU : HasAnnulus 𝒰 s t U
    swap
    · rw [empty U hU]
      exact hsle_symm (hsle_bot_left _ _)
    have := h.hs_disk dec hCd hξ Kg hU.1 (tpos U hU) a j (outball U hU j) (inball U hU j)
    rw [show diskRegions (meshCentre r (k a)) r 0 = Metric.closedBall (meshCentre r (k a)) (2 * r)
      from rfl]
    simpa using this
  have swap : ∀ i j : ℕ, (g : ℝ) + i + j = g + j + i := fun i j => by ring
  rcases x with _ | U <;> rcases y with _ | U'
  · exact absurd rfl hxy
  · exact disk U' i j
  · rw [swap]
    exact hsle_symm (disk U j i)
  change HSLe (incSpace μ γ φ (centre r k U) (regions r k 𝒰 s t n U i))
    (incSpace μ γ φ (centre r k U') (regions r k 𝒰 s t n U' j)) _
  by_cases hU : HasAnnulus 𝒰 s t U
  swap
  · rw [empty U hU]
    exact hsle_bot_left _ _
  by_cases hU' : HasAnnulus 𝒰 s t U'
  swap
  · rw [empty U' hU']
    exact hsle_symm (hsle_bot_left _ _)
  have hne : U ≠ U' := fun e => hxy (e ▸ rfl)
  have nested : ∀ V V', HasAnnulus 𝒰 s t V → HasAnnulus 𝒰 s t V' → V' ⊂ V → ∀ i j : ℕ,
      HSLe (incSpace μ γ φ (centre r k V') (regions r k 𝒰 s t n V' i))
        (incSpace μ γ φ (centre r k V) (regions r k 𝒰 s t n V j))
        (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro V V' hV hV' hsub i j
    have := mono _ _ _ _ _ (h.hs_nested dec hCd hξ Kg hV.1 hV'.1 hsub (tpos V' hV') i j)
      (incSpace_mono (inball V' hV' i)) (incSpace_mono (outball V hV j))
    simpa using this
  rcases h.grouping.nested U hU.1 U' hU'.1 with hd | hs | hs
  · have := mono _ _ _ _ _ (h.hs_disjoint dec hCd hξ Kg hU.1 hU'.1 hd (tpos U hU) (tpos U' hU')
      i j) (incSpace_mono (inball U hU i)) (incSpace_mono (inball U' hU' j))
    simpa using this
  · exact nested U' U hU' hU (lt_of_le_of_ne hs hne) i j
  · rw [swap]
    exact hsle_symm (nested U U' hU hU' (lt_of_le_of_ne hs hne.symm) j i)

end Several

open Several

/-- (7.10), proof of Lemma 7.4: the probability of all crossings. -/
theorem GroupsCrossed.proof_of (hL : CrossingLayers.Stmt) (hP : CrossPower.Stmt)
    (hT : RoughnessTail.Stmt) : GroupsCrossed.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ α hα m hm ρ hρ
  -- the constants, in the order of the proof
  set b₀ : ℝ := min γ (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min hγ.1 (sub_pos.2 hγ.2)
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨Cd, hCd, hdec⟩ := DecayOfCorrelations.proof φ μ hφ hμ b₀ hb₀0
  have dec : Decay μ γ φ Cd (b₀ / 2) := by
    intro z y r R hr hrR
    have e : min γ (1 - γ) / 2 = b₀ / 2 := by rw [hb₀]
    rw [← e]
    exact hdec γ hγb z y r R hr hrR
  set ξ : ℝ := b₀ / 2 with hξ
  have hξ0 : 0 < ξ := by positivity
  obtain ⟨c, Cf, hc, hCf, hcomp'⟩ :=
    FieldComparison.proof (Fintype.card (Option (Finset (Fin m)))) Cd ξ hξ0
  have hcomp : Comparable (Fintype.card (Option (Finset (Fin m)))) Cd ξ c Cf := hcomp'
  obtain ⟨h₀, A, hh₀, hA, hlay⟩ := hL φ μ hφ hμ γ γ hγ.1 hγ.2
  obtain ⟨g, hg⟩ : ∃ g : ℕ, A * (3 : ℝ) ^ (-(ξ * g)) ≤ c := by
    have h1 : (3 : ℝ) ^ (-ξ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    obtain ⟨g, hg⟩ := exists_pow_lt_of_lt_one (div_pos hc (lt_of_lt_of_le one_pos hA)) h1
    refine ⟨g, ?_⟩
    have e : (3 : ℝ) ^ (-(ξ * g)) = (3 ^ (-ξ)) ^ g := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
    rw [lt_div_iff₀ (lt_of_lt_of_le one_pos hA)] at hg
    rw [e, mul_comm]
    exact hg.le
  obtain ⟨h₁, Cp, hh₁, hCp, hpow⟩ := hP φ μ hφ hμ γ hγ α hα
  obtain ⟨ct, Ct, hct, hCt, htail⟩ := hT φ μ hφ hμ γ hγ
  set h' : ℝ := min h₀ h₁ with hh'
  have hh'0 : 0 < h' := lt_min hh₀ hh₁
  set K₀ : ℝ := 20 + 3 * m + 2 / ρ + 2 * 3 ^ g + (12 / h') ^ (1 / γ) with hK₀
  have hρ0 := hρ.1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have p1 : (0 : ℝ) ≤ 2 / ρ := by positivity
  have p2 : (0 : ℝ) ≤ 2 * 3 ^ g := by positivity
  have p3 : (0 : ℝ) ≤ (12 / h') ^ (1 / γ) := Real.rpow_nonneg (by positivity) _
  refine ⟨K₀, by rw [hK₀]; linarith, fun K hK => ?_⟩
  have K20 : 20 ≤ K := by rw [hK₀] at hK; linarith
  have K3m : 3 * (m : ℝ) ≤ K := by rw [hK₀] at hK; linarith
  have Kg : 2 * 3 ^ g ≤ K := by rw [hK₀] at hK; linarith
  have Kh : (12 / h') ^ (1 / γ) ≤ K := by rw [hK₀] at hK; linarith
  have K1 : 1 ≤ K := by linarith
  have K0 : 0 < K := by linarith
  set A1 : ℝ := 9 * K ^ 2 / ρ with hA1
  set C1 : ℝ := max Cp 1 with hC1
  have A11 : 1 ≤ A1 := by
    rw [hA1, one_le_div hρ0]
    nlinarith [hρ.2]
  -- the exponent
  by_cases hα0 : ¬0 ≤ α
  · -- there is no stream, or `α ≥ 0`
    refine ⟨1, 1, one_pos, one_pos, fun Ω _ P _ ψ hψ => ?_⟩
    exact absurd (exponent_nonneg hα P ψ hψ) hα0
  rw [not_not] at hα0
  set B0 : ℝ := (C1 * A1 ^ α) ^ (2 ^ m) with hB0
  set E0 : ℝ := α / γ * 2 ^ m with hE0
  set C : ℝ := max (√Cf * √Ct * B0) E0 + 1 with hC
  have E00 : 0 ≤ E0 := mul_nonneg (div_nonneg hα0 hγ.1.le) (by positivity)
  have C0 : 0 < C := by
    have := le_max_right (√Cf * √Ct * B0) E0
    linarith
  refine ⟨ct / 2, C, by positivity, C0, ?_⟩
  intro Ω _ P _ ψ hψ r hr k sep 𝒰 d D L R hG b hb s t hR a
  have r0 : 0 < r := by
    obtain ⟨n, rfl⟩ := hr
    positivity
  have geo : Geometry γ ρ K b r k 𝒰 d D L R s t :=
    ⟨hG, hR, r0, hb, hγ.1, K20, K3m, fun i j hij => (sep i j hij).1⟩
  have b0 : 0 < b := lt_of_lt_of_le one_pos hb
  choose! n hn1 hn using fun U (hU : HasAnnulus 𝒰 s t U) => steps geo hU
  set za : Plane := meshCentre r (k a) with hza
  -- the layers
  have layU : ∀ U, IsLayered P ψ (centre r k U) (regions r k 𝒰 s t n U) A
      (annulusEvent γ r b k 𝒰 s t U) := by
    intro U
    by_cases h : HasAnnulus 𝒰 s t U
    swap
    · rw [show regions r k 𝒰 s t n U = fun _ => ∅ from funext (regions_empty h),
        annulusEvent_univ h]
      exact ⟨fun _ _ _ => le_rfl, ⟨0, rfl⟩, MeasurableSet.univ, fun _ _ _ => rfl,
        fun i hi => absurd hi Set.not_nonempty_empty⟩
    obtain ⟨h0, h1, h2⟩ := height geo hh'0 Kh h.1
    have hb' : |-(12 * b * r ^ γ / s U ^ γ)| ≤ h₀ := by
      rw [abs_neg, abs_of_nonneg h0]
      exact h1.trans (min_le_left _ _)
    have := hlay γ ⟨le_rfl, le_rfl⟩ Ω P ψ hψ (centre r k U) (s U) (n U) 1 1
      (-(12 * b * r ^ γ / s U ^ γ)) (hR.inner U h.1).1 (hn1 U h) le_rfl le_rfl (by omega) hb'
    rw [mul_neg, h2, ← hn U h] at this
    rw [regions_eq h, annulusEvent_eq h]
    exact this
  have layS : IsLayered P ψ za (diskRegions za r) A univ := by
    refine ⟨fun i j hij x hx => ?_, ⟨1, rfl⟩, MeasurableSet.univ, fun _ _ _ => rfl,
      fun i _ => ⟨univ, MeasurableSet.univ, fun _ _ _ => rfl, subset_univ _, ?_⟩⟩
    · rcases eq_or_ne j 0 with rfl | hj
      · rwa [Nat.le_zero.1 hij]
      · simp [diskRegions, hj] at hx
    · refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact mul_nonneg (by linarith) (by linarith)
  set zx : Option (Finset (Fin m)) → Plane := fun x => x.elim za (centre r k) with hzx
  set Kx : Option (Finset (Fin m)) → ℕ → Set Plane :=
    fun x => x.elim (diskRegions za r) (regions r k 𝒰 s t n) with hKx
  set Ex : Option (Finset (Fin m)) → Set C(Plane, ℝ) :=
    fun x => x.elim univ (annulusEvent γ r b k 𝒰 s t) with hEx
  have lay : ∀ x, IsLayered P ψ (zx x) (Kx x) A (Ex x) := by
    rintro (_ | U)
    exacts [layS, layU U]
  set T0 : Set C(Plane, ℝ) := {f | b ≤ roughness γ f r (k a)} with hT0
  have T0m : MeasurableSet T0 := measurableSet_le measurable_const (measurable_roughness γ r (k a))
  have T0d : DependsOnInc za (diskRegions za r 0) (· ∈ T0) := fun f f' hff => by
    have h2 := dependsOnInc_roughness γ r (k a) f f' hff
    change (b ≤ roughness γ f r (k a)) = (b ≤ roughness γ f' r (k a))
    rw [show roughness γ f r (k a) = roughness γ f' r (k a) from h2]
  -- the event is the intersection
  have pset : {ω | (∀ x, ψ ω ∈ Ex x) ∧ ψ ω ∈ T0} =
      {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun U hU i hi hmin hst => ?_⟩
      have h3 : ψ ω ∈ annulusEvent γ r b k 𝒰 s t U := h1 (some U)
      rw [annulusEvent_eq ⟨hU, hst⟩] at h3
      obtain ⟨p, hp, pmin, ep⟩ := geo.centre_eq hU
      have : p = i := le_antisymm (pmin i hi) (hmin p hp)
      rwa [ep, this] at h3
    · intro hω
      refine ⟨?_, hω.1⟩
      rintro (_ | U)
      · exact mem_univ _
      change ψ ω ∈ annulusEvent γ r b k 𝒰 s t U
      by_cases h : HasAnnulus 𝒰 s t U
      swap
      · rw [annulusEvent_univ h]
        exact mem_univ _
      rw [annulusEvent_eq h]
      obtain ⟨i, hi, hmin, ei⟩ := geo.centre_eq h.1
      rw [ei]
      exact hω.2 U h.1 i hi hmin h.2
  by_cases hzero : ∃ x, P {ω | ψ ω ∈ Ex x} = 0
  · obtain ⟨x, hx⟩ := hzero
    have sub : {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a} ⊆ {ω | ψ ω ∈ Ex x} := by
      rw [← pset]
      exact fun ω hω => hω.1 x
    rw [measure_mono_null sub hx]
    exact zero_le
  rw [not_exists] at hzero
  -- the comparison
  have comp := compare_bound hcomp hCf.le hψ (Nat.cast_nonneg g) hA hg zx Kx Ex lay
    (hs_pairs geo dec hCd.le hξ0.le Kg hn a) hzero none rfl T0 T0m T0d
  rw [pset] at comp
  set p := P {ω | ψ ω ∈ groupCross γ r b k 𝒰 s t a} with hp
  set Q := P (ψ ⁻¹' T0) with hQ
  set Dp : ℝ≥0∞ := ∏ x, P {ω | ψ ω ∈ Ex x} with hDp
  have Qle : √Q.toReal ≤ √Ct * Real.exp (-(ct / 2 * b ^ 2)) := by
    have h1 : Q.toReal ≤ Ct * Real.exp (-(ct * b ^ 2)) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCt.le (Real.exp_nonneg _))
        (htail Ω P ψ hψ r (k a) b r0 hb)
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul hCt.le]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_add]
    congr 1
    ring
  -- the groups
  have each : ∀ U ∈ 𝒰, (P {ω | ψ ω ∈ annulusEvent γ r b k 𝒰 s t U}).toReal ≤
      C1 * (A1 * b ^ (1 / γ) * (d U / D U)) ^ α := by
    intro U hU
    obtain ⟨tU, ratio⟩ := radii_ratio geo hρ0 hρ.2 hU
    have sU := geo.s_pos hU
    have st0 : 0 ≤ s U / t U := div_nonneg sU.le tU.le
    have le : (s U / t U) ^ α ≤ (A1 * b ^ (1 / γ) * (d U / D U)) ^ α :=
      Real.rpow_le_rpow st0 ratio hα0
    have C11 : 1 ≤ C1 := le_max_right _ _
    by_cases h : HasAnnulus 𝒰 s t U
    swap
    · have ts : t U ≤ s U := not_lt.1 fun hst => h ⟨hU, hst⟩
      rw [annulusEvent_univ h]
      simp only [mem_univ, ofPred_true, measure_univ, ENNReal.toReal_one]
      have h1 : 1 ≤ (s U / t U) ^ α := Real.one_le_rpow ((one_le_div tU).2 ts) hα0
      exact one_le_mul_of_one_le_of_one_le C11 (h1.trans le)
    obtain ⟨h0, h1', h2⟩ := height geo hh'0 Kh hU
    have h1 := (hpow Ω P ψ hψ (centre r k U) (s U) (n U) (hR.inner U hU).1 (hn1 U h)).1
      (12 * b * r ^ γ / s U ^ γ) ⟨h0, h1'.trans (min_le_right _ _)⟩
    rw [h2, ← hn U h, measureReal_def] at h1
    rw [annulusEvent_eq h]
    refine h1.trans ?_
    have e3 : (3 : ℝ) ^ (-(α * (n U : ℝ))) = (s U / t U) ^ α := by
      have : s U / t U = ((3 : ℝ) ^ (n U))⁻¹ := by
        rw [hn U h]
        field_simp
      rw [this, Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, Real.inv_rpow (pow_nonneg (by norm_num) _)]
    rw [e3]
    exact mul_le_mul (le_max_left _ _) le (Real.rpow_nonneg st0 _) (zero_le_one.trans C11)
  have prodD : Dp.toReal ≤ B0 * b ^ E0 * r ^ ((m : ℝ) * α) *
      ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) := by
    have e1 : Dp = ∏ U ∈ 𝒰, P {ω | ψ ω ∈ annulusEvent γ r b k 𝒰 s t U} := by
      rw [hDp, Fintype.prod_option]
      have h1 : P {ω | ψ ω ∈ Ex none} = 1 := by
        change P {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1
        simp
      rw [h1, one_mul]
      refine (Finset.prod_subset (Finset.subset_univ 𝒰) fun U _ hU => ?_).symm
      change P {ω | ψ ω ∈ annulusEvent γ r b k 𝒰 s t U} = 1
      rw [annulusEvent_univ fun h => hU h.1]
      simp
    rw [e1, ENNReal.toReal_prod]
    exact prod_bound geo hα0 _ (fun _ => ENNReal.toReal_nonneg) (le_max_right _ _) A11 each
  -- conclusion
  have fin : p ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal (comp.trans ?_)
  set Pr := ∏ U ∈ 𝒰 with 2 ≤ U.card, d U ^ (-α) with hPr
  have Pr0 : 0 ≤ Pr := Finset.prod_nonneg fun U hU =>
    Real.rpow_nonneg (geo.d_pos (Finset.mem_filter.1 hU).1).le _
  have B00 : 0 ≤ B0 := pow_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _))
    (Real.rpow_nonneg (zero_le_one.trans A11) _)) _
  have rp : 0 ≤ r ^ ((m : ℝ) * α) := Real.rpow_nonneg r0.le _
  have step : √Cf * √Q.toReal * Dp.toReal ≤ (√Cf * √Ct * B0) * b ^ E0 *
      Real.exp (-(ct / 2 * b ^ 2)) * r ^ ((m : ℝ) * α) * Pr := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left Qle (Real.sqrt_nonneg _)) prodD
      ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))).trans_eq ?_
    ring
  refine step.trans ?_
  have h1 : √Cf * √Ct * B0 ≤ C := (le_max_left _ _).trans (by rw [hC]; linarith)
  have h2 : b ^ E0 ≤ b ^ C :=
    Real.rpow_le_rpow_of_exponent_le hb ((le_max_right _ _).trans (by rw [hC]; linarith))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (Real.rpow_nonneg b0.le _) C0.le) (Real.exp_nonneg _)) rp) Pr0

end PlanarASD
