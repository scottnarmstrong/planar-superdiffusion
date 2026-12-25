module

public import PlanarASD.Proofs.Borderline.AssemblyLoss
public import PlanarASD.Statements.Background.PDE.Analysis

/-! Lemma 11.4 from the expansion in the amplitude, with real power series in place of
Montel's theorem. The first part is about a curve `t ↦ x t` in a Hilbert space, which stands for the
gradient of `u[ψ + t H_Q]` in `L²(Λ)`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

section Curve
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- What the expansion gives at the point `t₀`. -/
def HasExpansion (x : ℝ → X) (PV : X → X) (a t₀ : ℝ) : Prop :=
  ∃ r : ℕ → X, r 0 = x t₀ ∧ (∀ m, 1 ≤ m → ‖r m‖ ≤ a ^ m * ‖PV (x t₀)‖) ∧
    ∀ s : ℝ, |s| * a ≤ 1 / 2 → ∀ n : ℕ, 1 ≤ n →
      ‖x (t₀ + s) - ∑ m ∈ Finset.range n, s ^ m • r m‖ ≤ 2 * (|s| * a) ^ n * ‖PV (x t₀)‖

theorem HasExpansion.step {x : ℝ → X} {PV : X → X} {a t₀ s : ℝ} (h : HasExpansion x PV a t₀)
    (hs : |s| * a ≤ 1 / 2) : ‖x (t₀ + s) - x t₀‖ ≤ ‖PV (x t₀)‖ := by
  obtain ⟨r, h0, -, h⟩ := h
  have h1 := h s hs 1 le_rfl
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, h0, pow_one] at h1
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))

variable {x : ℝ → X} {PV PE : X → X} {a δ : ℝ} {n₀ : ℕ}

/-- (11.15) at the points of the grid. -/
theorem norm_grid_le (hsub : ∀ y z, PV (y - z) = PV y - PV z) (hle : ∀ y, ‖PV y‖ ≤ ‖y‖)
    (hδ : 0 < δ) (hδa : δ * a ≤ 1 / 2)
    (h : ∀ k : ℤ, |k * δ| ≤ 2 → HasExpansion x PV a (k * δ)) :
    ∀ (i : ℕ) (k : ℤ), k.natAbs = i → |k * δ| ≤ 2 →
      ‖x (k * δ) - x 0‖ ≤ (2 ^ i - 1) * ‖PV (x 0)‖ ∧ ‖PV (x (k * δ))‖ ≤ 2 ^ i * ‖PV (x 0)‖ := by
  have hP : ∀ y c, ‖y - x 0‖ ≤ (c - 1) * ‖PV (x 0)‖ → ‖PV y‖ ≤ c * ‖PV (x 0)‖ := fun y c hy => by
    have h1 := norm_le_norm_add_norm_sub' (PV y) (PV (x 0))
    have h2 := hle (y - x 0)
    rw [hsub] at h2
    linarith
  intro i
  induction i with
  | zero =>
    intro k hk _
    obtain rfl := Int.natAbs_eq_zero.1 hk
    simp
  | succ i ih =>
    intro k hk hk2
    obtain ⟨e, he, hk', hab⟩ : ∃ e : ℤ, |(e : ℝ)| = 1 ∧ (k - e).natAbs = i ∧
        |((k - e : ℤ) : ℝ)| ≤ |(k : ℝ)| := by
      rcases lt_or_ge 0 k with h0 | h0
      · refine ⟨1, by simp, by omega, ?_⟩
        rw [← Int.cast_abs, ← Int.cast_abs]
        exact_mod_cast (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega : |k - 1| ≤ |k|)
      · refine ⟨-1, by simp, by omega, ?_⟩
        rw [← Int.cast_abs, ← Int.cast_abs]
        exact_mod_cast (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega : |k - -1| ≤ |k|)
    have hk3 : |((k - e : ℤ) : ℝ) * δ| ≤ 2 := by
      rw [abs_mul] at hk2 ⊢
      exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans hk2
    obtain ⟨h1, h2⟩ := ih _ hk' hk3
    have h3 := (h _ hk3).step (s := e * δ) (by rw [abs_mul, he, one_mul, abs_of_pos hδ]; exact hδa)
    have h4 : ((k - e : ℤ) : ℝ) * δ + e * δ = k * δ := by push_cast; ring
    rw [h4] at h3
    have h5 : ‖x (k * δ) - x 0‖ ≤ (2 ^ (i + 1) - 1) * ‖PV (x 0)‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (x (k * δ)) (x (((k - e : ℤ) : ℝ) * δ)) (x 0)
      rw [pow_succ]
      linarith
    exact ⟨h5, hP _ _ h5⟩

theorem natAbs_le_of_grid (hn : 0 < n₀) {k : ℤ} (hk : |(k : ℝ) * (n₀ : ℝ)⁻¹| ≤ 2) :
    k.natAbs ≤ 2 * n₀ := by
  have hn' : (0 : ℝ) < n₀ := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (inv_pos.2 hn'), ← div_eq_mul_inv, div_le_iff₀ hn'] at hk
  have : ((k.natAbs : ℕ) : ℝ) ≤ ((2 * n₀ : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hk
  exact_mod_cast this

/-- Every `t ∈ [-2,2]` is close to a point of the grid in `[-2,2]`. -/
theorem exists_grid (hn : 0 < n₀) {t : ℝ} (ht : |t| ≤ 2) :
    ∃ k : ℤ, |(k : ℝ) * (n₀ : ℝ)⁻¹| ≤ 2 ∧ |t - k * (n₀ : ℝ)⁻¹| ≤ (n₀ : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n₀ := by exact_mod_cast hn
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∃ k : ℤ, |(k : ℝ) * (n₀ : ℝ)⁻¹| ≤ 2 ∧ |t - k * (n₀ : ℝ)⁻¹| ≤ (n₀ : ℝ)⁻¹ := by
    intro t h0 h2
    have h3 := Int.floor_le (t * n₀)
    have h4 := (Int.lt_floor_add_one (t * n₀)).le
    have h5 : (0 : ℝ) ≤ ⌊t * n₀⌋ := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
    have h6 : (⌊t * n₀⌋ : ℝ) * (n₀ : ℝ)⁻¹ ≤ t := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn']; exact h3
    have h7 : t ≤ (⌊t * n₀⌋ : ℝ) * (n₀ : ℝ)⁻¹ + (n₀ : ℝ)⁻¹ := by
      rw [← add_one_mul, ← div_eq_mul_inv, le_div_iff₀ hn']; exact h4
    have h8 : 0 ≤ (⌊t * n₀⌋ : ℝ) * (n₀ : ℝ)⁻¹ := by positivity
    exact ⟨_, by rw [abs_of_nonneg h8]; linarith, abs_le.2 ⟨by linarith [inv_pos.2 hn'],
      by linarith⟩⟩
  rw [abs_le] at ht
  rcases le_total 0 t with h0 | h0
  · exact key t h0 ht.2
  · obtain ⟨k, h1, h2⟩ := key (-t) (by linarith) (by linarith)
    refine ⟨-k, by push_cast; rwa [neg_mul, abs_neg], ?_⟩
    rw [← abs_neg]
    convert h2 using 2
    push_cast; ring

/-- The second half of the proof of Lemma 11.4 in a Hilbert space. -/
theorem exists_retained (hA : AnalyticLowerBound.Stmt) (n₀ : ℕ) (hn : 0 < n₀) (τ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ → X) (PV PE : X → X) (a : ℝ), 0 < a → 2 * a ≤ n₀ →
      (∀ y z, PV (y - z) = PV y - PV z) → (∀ y, ‖PV y‖ ≤ ‖y‖) →
      (∀ y, ‖PE y‖ ≤ ‖y‖) → (∀ y z, ⟪y, PE z⟫ = ⟪PE y, PE z⟫) →
      (∀ k : ℤ, |k * (n₀ : ℝ)⁻¹| ≤ 2 → HasExpansion x PV a (k * (n₀ : ℝ)⁻¹)) →
      0 < ‖PE (x 0)‖ → ‖PV (x 0)‖ ≤ τ * ‖PE (x 0)‖ →
      (∀ t, |t| ≤ 2 → ‖x t‖ ≤ (1 + 2 ^ (2 * n₀ + 1)) * ‖x 0‖) ∧
      ∃ g : ℝ → ℝ, (∀ t, g t ^ 2 * ‖PE (x 0)‖ ^ 2 ≤ ‖PE (x t)‖ ^ 2) ∧
        c ≤ (∫ t in (1 : ℝ)..2, g t ^ 2) ∧ c ≤ ∫ t in (-2 : ℝ)..(-1), g t ^ 2 := by
  have hn' : (0 : ℝ) < n₀ := by exact_mod_cast hn
  set δ : ℝ := (n₀ : ℝ)⁻¹ with hδdef
  have hδ : 0 < δ := inv_pos.2 hn'
  obtain ⟨c, hc, hA⟩ := hA δ (1 + 2 ^ (2 * n₀) * τ) hδ
  refine ⟨c, hc, fun x PV PE a ha han hsub hle hleE hin h hE0 hVE => ?_⟩
  have hδa : δ * a ≤ 1 / 2 := by
    rw [hδdef, inv_mul_le_iff₀ hn']; linarith
  have hgrid : ∀ k : ℤ, |k * δ| ≤ 2 → ‖x (k * δ) - x 0‖ ≤ 2 ^ (2 * n₀) * ‖PV (x 0)‖ ∧
      ‖PV (x (k * δ))‖ ≤ 2 ^ (2 * n₀) * ‖PV (x 0)‖ := fun k hk => by
    obtain ⟨h1, h2⟩ := norm_grid_le hsub hle hδ hδa h _ k rfl hk
    have h3 : (2 : ℝ) ^ k.natAbs ≤ 2 ^ (2 * n₀) :=
      pow_le_pow_right₀ (by norm_num) (natAbs_le_of_grid hn hk)
    exact ⟨h1.trans (by gcongr; linarith), h2.trans (by gcongr)⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨k, hk, hs⟩ := exists_grid hn ht
    obtain ⟨h1, h2⟩ := hgrid k hk
    have h3 := (h k hk).step (s := t - k * δ) ((mul_le_mul_of_nonneg_right hs ha.le).trans hδa)
    rw [add_sub_cancel] at h3
    have h4 := norm_le_norm_add_norm_sub' (x t) (x 0)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (x t) (x (k * δ)) (x 0)
    have h6 : (2 : ℝ) ^ (2 * n₀) * ‖PV (x 0)‖ ≤ 2 ^ (2 * n₀) * ‖x 0‖ := by gcongr; exact hle _
    rw [pow_succ]
    linarith
  set e := ‖PE (x 0)‖ with he
  have hip : ∀ y, |⟪y, PE (x 0)⟫| ≤ ‖PE y‖ * e := fun y => by
    rw [hin]; exact abs_real_inner_le_norm _ _
  refine ⟨fun t => ⟪x t, PE (x 0)⟫ / e ^ 2, fun t => ?_, hA _ (fun k hk => ?_) ?_⟩
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hip (x t)) 2
    rw [sq_abs, mul_pow] at h1
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg e]
  · obtain ⟨r, h0, h1, h2⟩ := h k hk
    obtain ⟨g1, g2⟩ := hgrid k hk
    have hbd : ∀ m, |⟪r m, PE (x 0)⟫ / e ^ 2| ≤ (1 + 2 ^ (2 * n₀) * τ) * δ⁻¹ ^ m := by
      intro m
      rw [abs_div, abs_of_pos (by positivity : 0 < e ^ 2), div_le_iff₀ (by positivity)]
      have h3 : 2 ^ (2 * n₀) * ‖PV (x 0)‖ ≤ 2 ^ (2 * n₀) * τ * e := by
        rw [mul_assoc]; gcongr
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h4 : r 0 = x 0 + (x (k * δ) - x 0) := by rw [h0]; abel
        rw [h4, inner_add_left, hin (x 0), real_inner_self_eq_norm_sq, pow_zero, mul_one]
        have h5 := (hip (x (k * δ) - x 0)).trans
          (mul_le_mul_of_nonneg_right ((hleE _).trans (g1.trans h3)) hE0.le)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      · have ha' : a ≤ δ⁻¹ := by rw [hδdef, inv_inv]; linarith
        have h5 : ‖PE (r m)‖ ≤ δ⁻¹ ^ m * (2 ^ (2 * n₀) * τ * e) :=
          (hleE _).trans ((h1 m hm).trans (mul_le_mul (pow_le_pow_left₀ ha.le ha' m)
            (g2.trans h3) (norm_nonneg _) (by positivity)))
        refine (hip _).trans ((mul_le_mul_of_nonneg_right h5 hE0.le).trans ?_)
        have h6 : 0 ≤ δ⁻¹ ^ m * e ^ 2 := by positivity
        nlinarith
    refine ⟨fun m => ⟪r m, PE (x 0)⟫ / e ^ 2, hbd, fun t ht => ?_⟩
    set s := t - k * δ with hs
    have hsa : |s| * a ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.le ha.le).trans hδa
    have hsum : Summable fun m => ⟪r m, PE (x 0)⟫ / e ^ 2 * s ^ m := by
      refine Summable.of_norm_bounded (g := fun m => (1 + 2 ^ (2 * n₀) * τ) * (δ⁻¹ * |s|) ^ m)
        ((summable_geometric_of_lt_one (by positivity) ?_).mul_left _) fun m => ?_
      · rw [inv_mul_lt_iff₀ hδ, mul_one]; exact ht
      · rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, ← mul_assoc]
        gcongr
        exact hbd m
    rw [hsum.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 2 * (|s| * a) ^ n * ‖PV (x (k * δ))‖ * ‖PE (x 0)‖ / e ^ 2)
        atTop (𝓝 0) := by
      have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := |s| * a) (by positivity)
        (by linarith)
      simpa using (((h3.const_mul 2).mul_const ‖PV (x (k * δ))‖).mul_const
        ‖PE (x 0)‖).div_const (e ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have h3 := h2 s hsa n hn1
    rw [hs, add_sub_cancel, ← hs] at h3
    have h4 : ∑ m ∈ Finset.range n, ⟪r m, PE (x 0)⟫ / e ^ 2 * s ^ m - ⟪x t, PE (x 0)⟫ / e ^ 2 =
        -(⟪x t - ∑ m ∈ Finset.range n, s ^ m • r m, PE (x 0)⟫ / e ^ 2) := by
      rw [inner_sub_left, sum_inner, sub_div, Finset.sum_div, neg_sub]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [real_inner_smul_left]; ring
    rw [h4, norm_neg, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ e ^ 2)]
    gcongr
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr)
  · rw [hin, real_inner_self_eq_norm_sq, ← he, div_self (by positivity)]

end Curve

/-! ## Restriction to a set in `L²(Λ)` -/

/-- `L²(Λ; ℝ²)`. -/
noncomputable abbrev RingL2 := Lp Plane 2 (volume.restrict ringDomain)

/-- Multiplication by the indicator function of `E`. -/
noncomputable def ringRestrict {E : Set Plane} (hE : MeasurableSet E) (y : RingL2) : RingL2 :=
  ((Lp.memLp y).indicator hE).toLp _

section Restrict
variable {E : Set Plane} (hE : MeasurableSet E)

theorem ringRestrict_ae (y : RingL2) :
    ringRestrict hE y =ᵐ[volume.restrict ringDomain] E.indicator y := MemLp.coeFn_toLp _

theorem ringRestrict_sub (y z : RingL2) :
    ringRestrict hE (y - z) = ringRestrict hE y - ringRestrict hE z := by
  refine Lp.ext ?_
  filter_upwards [ringRestrict_ae hE (y - z), ringRestrict_ae hE y, ringRestrict_ae hE z,
    Lp.coeFn_sub y z, Lp.coeFn_sub (ringRestrict hE y) (ringRestrict hE z)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.sub_apply, h2, h3]
  by_cases hx : x ∈ E
  · simp only [indicator_of_mem hx, h4, Pi.sub_apply]
  · simp only [indicator_of_notMem hx, sub_zero]

theorem norm_ringRestrict_le (y : RingL2) : ‖ringRestrict hE y‖ ≤ ‖y‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [ringRestrict_ae hE y] with x hx
  rw [hx]; exact norm_indicator_le_norm_self _ _

theorem inner_ringRestrict (y z : RingL2) :
    ⟪y, ringRestrict hE z⟫ = ⟪ringRestrict hE y, ringRestrict hE z⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ringRestrict_ae hE y, ringRestrict_ae hE z] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ E <;> simp [hx]

theorem norm_toLp_ring_sq {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict ringDomain)) :
    ‖hp.toLp p‖ ^ 2 = ∫ x in ringDomain, ‖p x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem norm_ringRestrict_toLp_sq {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict ringDomain)) :
    ‖ringRestrict hE (hp.toLp p)‖ ^ 2 = ∫ x in E ∩ ringDomain, ‖p x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← Measure.restrict_restrict hE,
    ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [ringRestrict_ae hE (hp.toLp p), hp.coeFn_toLp] with x h1 h2
  rw [h1, real_inner_self_eq_norm_sq]
  by_cases hx : x ∈ E <;> simp [hx, h2]

end Restrict

/-- `V_Q ⊆ Λ`, §11.3. -/
theorem coverSet_subset_ring {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane} (hχ : IsRingShape χ b)
    {j : ℕ} {k : Fin 2 → ℤ} (h : IsRingCell j k) : coverSet b j k ⊆ ringDomain := by
  intro y hy
  obtain ⟨h5, x, hxQ, hxW⟩ := h
  have hl := (depthLen_anti h5).trans depthLen_five.le
  have h1 := norm_sub_ringCentre_le hxQ
  have h2 := mem_closedBall_iff_norm.1 (coverSet_subset hχ hy)
  have h3 := norm_sub_le_norm_sub_add_norm_sub y (ringCentre j k) x
  rw [norm_sub_rev (ringCentre j k) x] at h3
  have h4 := norm_sub_norm_le y x
  have h5 := norm_sub_norm_le x y
  rw [norm_sub_rev] at h5
  have h6 := hxW.1
  have h7 := hxW.2
  norm_num at h6 h7
  refine ⟨mem_openSquare_of_norm (by linarith), fun hy' => ?_⟩
  have a0 := abs_le.1 (hy' 0)
  have a1 := abs_le.1 (hy' 1)
  simp only [PiLp.zero_apply, sub_zero] at a0 a1
  have := InverseAsm.norm_sq_eq y
  nlinarith

/-- `𝔪[f](E)` in terms of the norms in `L²(Λ)`. -/
theorem ringMass_eq_norm (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) {f : C(Plane, ℝ)}
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsRingSolution ν f u p) {E : Set Plane}
    (hE : MeasurableSet E) : 0 < ‖hu.isWeakSolution.gradMemLp.toLp p‖ ∧
    ringMass ν f E = ENNReal.ofReal (‖ringRestrict hE (hu.isWeakSolution.gradMemLp.toLp p)‖ ^ 2 /
      ‖hu.isWeakSolution.gradMemLp.toLp p‖ ^ 2) := by
  have hp := hu.isWeakSolution.gradMemLp
  have hκ := (hR ν hν f).2.2.2.1
  have e1 : ringEnergy ν f univ = ENNReal.ofReal (ν * ‖hp.toLp p‖ ^ 2) := by
    rw [ringEnergy_eq hR hν hu, univ_inter, energyOn_eq hν.le hp, norm_toLp_ring_sq]
  have e2 : ringEnergy ν f E = ENNReal.ofReal (ν * ‖ringRestrict hE (hp.toLp p)‖ ^ 2) := by
    rw [ringEnergy_eq hR hν hu, energyOn_eq hν.le
      (hp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)),
      norm_ringRestrict_toLp_sq]
  rw [e1, ENNReal.ofReal_pos] at hκ
  have h0 : 0 < ‖hp.toLp p‖ := (norm_nonneg _).lt_of_ne fun h => by
    rw [← h] at hκ; simp at hκ
  refine ⟨h0, ?_⟩
  rw [ringMass, e1, e2, ← ENNReal.ofReal_div_of_pos hκ, mul_div_mul_left _ _ hν.ne']

/-- **Lemma 11.4**. -/
theorem EnergyRetained.proof_of (hX : AmplitudeExpansion.Stmt) (hA : AnalyticLowerBound.Stmt)
    (hR : RingSolution.Stmt) : EnergyRetained.Stmt := by
  intro γ hγ χ N b hχ
  obtain ⟨C₁, hC₁, hX⟩ := hX γ hγ χ N b hχ
  refine ⟨C₁, hC₁, fun K M hK hM τ hτ => ?_⟩
  set a := C₁ * K * M ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set n₀ : ℕ := ⌈2 * C₁ * K * M ^ 2⌉₊ with hn₀
  have han : 2 * a ≤ n₀ := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [ha]; ring
  have hn : 0 < n₀ := by
    have : (0 : ℝ) < n₀ := by linarith
    exact_mod_cast this
  obtain ⟨c, hc, hmain⟩ := exists_retained (X := RingL2) hA n₀ hn (√τ)⁻¹
  set A : ℝ := 1 + 2 ^ (2 * n₀ + 1) with hAdef
  have hA0 : 0 < A := by positivity
  refine ⟨c / A ^ 2, by positivity, fun j k hcell ν hν f hgrid E hE hEV => ?_⟩
  set H := ringBump γ χ K j k with hH
  choose u p hu using fun t : ℝ => (hR ν hν (f + t • H)).1
  let x : ℝ → RingL2 := fun t => (hu t).isWeakSolution.gradMemLp.toLp (p t)
  have hV : MeasurableSet (coverSet b j k) := measurableSet_coverSet
  have hVΛ := coverSet_subset_ring hχ hcell
  have hf0 : f + (0 : ℝ) • H = f := by rw [zero_smul, add_zero]
  have hm : ∀ (t : ℝ) {E : Set Plane} (hE : MeasurableSet E), 0 < ‖x t‖ ∧
      ringMass ν ⇑(f + t • H) E = ENNReal.ofReal (‖ringRestrict hE (x t)‖ ^ 2 / ‖x t‖ ^ 2) :=
    fun t E hE => ringMass_eq_norm hR hν (hu t) hE
  have hm0 : ∀ {E : Set Plane} (hE : MeasurableSet E),
      ringMass ν f E = ENNReal.ofReal (‖ringRestrict hE (x 0)‖ ^ 2 / ‖x 0‖ ^ 2) := fun hE => by
    have h1 := (hm 0 hE).2
    rwa [hf0] at h1
  have hx0 := (hm 0 hE).1
  rcases (norm_nonneg (ringRestrict hE (x 0))).eq_or_lt with hz | hpos
  · have h0 : ringMass ν f E = 0 := by rw [hm0 hE, ← hz]; simp
    simp only [h0, mul_zero, zero_le, and_self]
  -- the expansion at the points of the grid
  have hsqν : 0 < √ν := Real.sqrt_pos.2 hν
  have hNV : ∀ t, √(ν * ∫ y in coverSet b j k, ‖p t y‖ ^ 2) =
      √ν * ‖ringRestrict hV (x t)‖ := fun t => by
    have h1 := norm_ringRestrict_toLp_sq hV (hu t).isWeakSolution.gradMemLp
    rw [inter_eq_left.2 hVΛ] at h1
    rw [Real.sqrt_mul hν.le, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hN : ∀ {q : Plane → Plane} (hq : MemLp q 2 (volume.restrict ringDomain)),
      √(ν * ∫ y in ringDomain, ‖q y‖ ^ 2) = √ν * ‖hq.toLp q‖ := fun hq => by
    rw [Real.sqrt_mul hν.le, ← norm_toLp_ring_sq hq, Real.sqrt_sq (norm_nonneg _)]
  have hexp : ∀ i : ℤ, |i * (n₀ : ℝ)⁻¹| ≤ 2 →
      HasExpansion x (ringRestrict hV) a (i * (n₀ : ℝ)⁻¹) := by
    intro i hi
    set t₀ : ℝ := i * (n₀ : ℝ)⁻¹ with ht₀
    obtain ⟨r, h0, hr, h1, h2⟩ := hX K M hK hM j k hcell ν hν (f + t₀ • H) (hgrid i hi)
      (u t₀) (p t₀) (hu t₀)
    refine ⟨fun m => (hr m).toLp (r m), ?_, fun m hm1 => ?_, fun s hs n hn1 => ?_⟩
    · simp only [h0, x]
    · have h3 := h1 m hm1
      rw [hN (hr m), hNV] at h3
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hsqν
      ring
    · have hs' : f + t₀ • H + s • H = f + (t₀ + s) • H := by rw [add_smul, add_assoc]
      have h3 := h2 s hs (u (t₀ + s)) (p (t₀ + s)) (by rw [← hH, hs']; exact hu (t₀ + s)) n hn1
      have hq : MemLp (fun y => p (t₀ + s) y - ∑ m ∈ Finset.range n, s ^ m • r m y) 2
          (volume.restrict ringDomain) := (hu (t₀ + s)).isWeakSolution.gradMemLp.sub
        (memLp_finsetSum _ fun m _ => (hr m).const_smul (s ^ m))
      have he : hq.toLp _ = x (t₀ + s) - ∑ m ∈ Finset.range n, s ^ m • (hr m).toLp (r m) := by
        refine Lp.ext ?_
        have hae : ∀ᵐ y ∂volume.restrict ringDomain, ∀ m, (hr m).toLp (r m) y = r m y :=
          ae_all_iff.2 fun m => (hr m).coeFn_toLp
        have hae2 : ∀ᵐ y ∂volume.restrict ringDomain, ∀ m,
            (s ^ m • (hr m).toLp (r m) : RingL2) y = s ^ m • (hr m).toLp (r m) y :=
          ae_all_iff.2 fun m => Lp.coeFn_smul _ _
        filter_upwards [hq.coeFn_toLp, hae, hae2,
          Lp.coeFn_sub (x (t₀ + s)) (∑ m ∈ Finset.range n, s ^ m • (hr m).toLp (r m)),
          (hu (t₀ + s)).isWeakSolution.gradMemLp.coeFn_toLp,
          Lp.coeFn_finsetSum (Finset.range n) fun m => (s ^ m • (hr m).toLp (r m) : RingL2)]
          with y e1 e2 e3 e4 e5 e6
        rw [e1, e4, Pi.sub_apply, e6, Finset.sum_apply]
        simp only [e3, e2, x, e5]
      rw [hN hq, hNV, he] at h3
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hsqν
      ring
  -- the hypothesis on `E`
  have hVE : ‖ringRestrict hV (x 0)‖ ≤ (√τ)⁻¹ * ‖ringRestrict hE (x 0)‖ := by
    rw [hm0 hV, hm0 hE, ← ENNReal.ofReal_mul hτ.1.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity)] at hEV
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 hτ.1)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt hτ.1.le]
  obtain ⟨hbd, g, hg, hg1, hg2⟩ := hmain x (ringRestrict hV) (ringRestrict hE) a ha0 han
    (ringRestrict_sub hV) (norm_ringRestrict_le hV) (norm_ringRestrict_le hE)
    (inner_ringRestrict hE) hexp hpos hVE
  have hpt : ∀ t : ℝ, |t| ≤ 2 → ENNReal.ofReal (g t ^ 2) *
      (ENNReal.ofReal (A ^ 2)⁻¹ * ringMass ν f E) ≤ ringMass ν ⇑(f + t • H) E := fun t ht => by
    rw [hm0 hE, (hm t hE).2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hm t hE).1
    have h2 := pow_le_pow_left₀ h1.le (hbd t ht) 2
    rw [mul_pow] at h2
    calc g t ^ 2 * ((A ^ 2)⁻¹ * (‖ringRestrict hE (x 0)‖ ^ 2 / ‖x 0‖ ^ 2))
        = g t ^ 2 * ‖ringRestrict hE (x 0)‖ ^ 2 / (A ^ 2 * ‖x 0‖ ^ 2) := by field_simp
      _ ≤ ‖ringRestrict hE (x t)‖ ^ 2 / ‖x t‖ ^ 2 := by gcongr; exact hg t
  have hfin : ∀ (F : ℝ → ℝ), c ≤ ∫ t in (1 : ℝ)..2, F t ^ 2 → ∀ G : ℝ → ℝ≥0∞,
      (∀ t ∈ Icc (1 : ℝ) 2, ENNReal.ofReal (F t ^ 2) *
        (ENNReal.ofReal (A ^ 2)⁻¹ * ringMass ν f E) ≤ G t) →
      ENNReal.ofReal (c / A ^ 2) * ringMass ν f E ≤ ∫⁻ t in Icc (1 : ℝ) 2, G t := by
    intro F hF G hG
    have hmt : ENNReal.ofReal (A ^ 2)⁻¹ * ringMass ν f E ≠ ∞ := by
      rw [hm0 hE]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hG)
    rw [lintegral_mul_const' _ _ hmt, div_eq_mul_inv, ENNReal.ofReal_mul hc.le, mul_assoc]
    gcongr
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at hF
    refine (ENNReal.ofReal_le_ofReal hF).trans ?_
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg (F t)),
      ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.norm_eq_abs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hfin g hg1 _ fun t ht => hpt t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩),
    hfin (fun t => g (-t)) ?_ _ fun t ht => ?_⟩
  · rw [intervalIntegral.integral_comp_neg fun t => g t ^ 2]
    exact hg2
  · rw [sub_eq_add_neg, ← neg_smul]
    exact hpt (-t) (by rw [abs_neg]; exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩)

end PlanarASD
