module

public import PlanarASD.Statements.Insertion.Disk
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Gauss.Shift.Local
import PlanarASD.Proofs.Insertion.Disk.Before
import PlanarASD.Proofs.Insertion.Disk.Curves
import PlanarASD.Proofs.Insertion.Disk.Local
import PlanarASD.Proofs.Insertion.Disk.Scaling
import PlanarASD.Proofs.Insertion.NewLaw.Events

/-! # The insertion in one disk

Proof of `OneDisk.Stmt` (Lemma 10.7, §10.5), from `Pattern.Stmt` (Lemma 10.6). The shift of
the proof of Lemma 10.7 and the conclusion. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace OneDisk

variable {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ}

/-- A shell that is small compared with `δ`. -/
private theorem exists_small_shell {A₀ δ : ℝ} (hA : 0 < A₀) (hδ : 0 < δ) :
    ∃ n₀ : ℤ, ∀ n ≤ n₀, A₀ * (3 : ℝ) ^ n ≤ δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hA) (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨-(N : ℤ), fun n hn => ?_⟩
  have h1 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hn
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at h1
  rw [mul_comm, ← le_div_iff₀ hA]
  exact h1.trans hN.le

/-- **The shift**, proof of Lemma 10.7, for one pair of points: a shift of the noise of `Y_{0,1}`.
-/
private theorem exists_shift [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {d : SiteData} (hd : d.Valid φ μ γ) {κ M ε : ℝ} (hκ : 0 < κ)
    (hM : 0 ≤ M) (hε : 0 < ε) {q q' : Plane} (hq : ‖q‖ = 2) (hq' : ‖q'‖ = 2) (hne : q ≠ q') :
    ∃ (h : NoiseSpace μ) (H : C(Plane, ℝ)),
      (∀ x, ∫ p, partKernel (replacedNoise d.lam d.ρ₀ 0 1) (shellKernel γ φ) x p * h p
        ∂noiseMeasure μ = H x) ∧ IsBridge κ d.ρ₀ M ε q q' H := by
  obtain ⟨F, hF1, hF2, hF3, δ, hδ, hF4⟩ := exists_bridge hq hq' hne hκ hd.rho hM
  obtain ⟨n₀, hn₀, hL⟩ := LocalShift.proof φ μ hφ hμ γ hγ F hF1 hF2 0 d.A₀ hd.support ε hε
  obtain ⟨n₁, hn₁⟩ := exists_small_shell hd.A₀_pos hδ
  obtain ⟨n₂, hn₂⟩ := hd.lam_triadic
  obtain ⟨h, F', h1, h2, h3, h4, h5⟩ := hL (min n₀ (min n₁ n₂)) (min_le_left _ _)
  have a1 : min n₀ (min n₁ n₂) ≤ n₁ := (min_le_right _ _).trans (min_le_left _ _)
  have a2 : min n₀ (min n₁ n₂) ≤ n₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h, ⟨F', h3.continuous⟩, fun x => ?_, ?_⟩
  · refine Eq.trans (integral_congr_ae ?_) (h2 x)
    filter_upwards [h1] with p hp
    by_cases h0 : h p = 0
    · simp only [h0, mul_zero]
    obtain ⟨p1, p2⟩ := hp h0
    have hpS : p ∈ replacedNoise d.lam d.ρ₀ 0 1 := by
      refine ⟨?_, ?_⟩
      · rw [mul_one, p1, hn₂]
        exact zpow_le_zpow_right₀ (by norm_num) a2
      · have := mem_closedBall_zero_iff.1 (hF3 p2)
        rw [mem_ball_zero_iff]
        linarith [hd.rho.1]
    have hp0 : ¬ 0 < p.1 := by
      rw [p1]
      exact not_lt.2 ((min_le_left _ _).trans hn₀)
    simp only [partKernel, indicator_of_mem hpS, tildeKernel, ite_eq_right hp0, sub_zero]
  · refine hF4 ε _ (fun x => ?_) (h5.trans (Metric.cthickening_mono (hn₁ _ a1) _))
    have := h4 0 le_rfl x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

/-- One bound for the shifts for all pairs of points of `𝒵`, proof of Lemma 10.7. -/
private theorem exists_shifts [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {d : SiteData} (hd : d.Valid φ μ γ) {κ M ε : ℝ} (hκ : 0 < κ)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ q ∈ d.Z, ∀ q' ∈ d.Z, q ≠ q' → ∃ (h : NoiseSpace μ) (H : C(Plane, ℝ)), ‖h‖ ≤ C ∧
      (∀ x, ∫ p, partKernel (replacedNoise d.lam d.ρ₀ 0 1) (shellKernel γ φ) x p * h p
        ∂noiseMeasure μ = H x) ∧ IsBridge κ d.ρ₀ M ε q q' H := by
  have key : ∀ w : Plane × Plane, ∃ C : ℝ, 0 ≤ C ∧ (w.1 ∈ d.Z → w.2 ∈ d.Z → w.1 ≠ w.2 →
      ∃ (h : NoiseSpace μ) (H : C(Plane, ℝ)), ‖h‖ ≤ C ∧
      (∀ x, ∫ p, partKernel (replacedNoise d.lam d.ρ₀ 0 1) (shellKernel γ φ) x p * h p
        ∂noiseMeasure μ = H x) ∧ IsBridge κ d.ρ₀ M ε w.1 w.2 H) := fun w => by
    by_cases hw : w.1 ∈ d.Z ∧ w.2 ∈ d.Z ∧ w.1 ≠ w.2
    · obtain ⟨h, H, h1, h2⟩ := exists_shift hφ hμ hγ hd hκ hM hε (hd.net_norm _ hw.1)
        (hd.net_norm _ hw.2.1) hw.2.2
      exact ⟨‖h‖, norm_nonneg _, fun _ _ _ => ⟨h, H, le_rfl, h1, h2⟩⟩
    · exact ⟨0, le_rfl, fun a b c => absurd ⟨a, b, c⟩ hw⟩
  choose C hC0 hC using key
  refine ⟨∑ w ∈ d.Z ×ˢ d.Z, C w, fun q hq q' hq' hne => ?_⟩
  obtain ⟨h, H, h1, h2⟩ := hC (q, q') hq hq' hne
  exact ⟨h, H, h1.trans (Finset.single_le_sum (fun w _ => hC0 w)
    (Finset.mk_mem_product hq hq')), h2⟩

end OneDisk

open OneDisk in
/-- **Lemma 10.7**, §10.5, from Lemma 10.6. -/
theorem OneDisk.proof_of (hP : Pattern.Stmt) : OneDisk.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα c₁ hc d hd
  obtain ⟨κ, hκ, c₃, M₄, r₁, hc₃, hM₄, hr₁, hB⟩ := prob_before hP hφ hμ hγ hα hc hd
  have hζ := hd.zeta.1
  have hM₀ := hd.one_le_M₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 / 27 : ℝ) ^ γ * κ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by positivity) hκ.1
  obtain ⟨C, hC⟩ := exists_shifts hφ hμ hγ hd (κ := κ / 27) (M := 2 * d.M₀ + M₄ + 4)
    (ε := min d.ζ m / 8) (by linarith [hκ.1]) (by linarith)
    (div_pos (lt_min hζ hm0) (by norm_num))
  refine ⟨Real.exp (-C ^ 2) * c₃ ^ 2, min m (d.ζ / 2) / 4, r₁, 4 * d.M₀ + 2 * M₄ + 7,
    by positivity, div_pos (lt_min hm0 (by linarith)) (by norm_num), hr₁, ?_⟩
  intro Ω _ P _ W ψ Y hY y R hR _ q hq q' hq' hne g hg hgs hp hn r hr hrr
  -- the law of the field does not depend on `y` and `R`
  set T : Set C(Plane, ℝ) := {f | HasInsertion (min m (d.ζ / 2) / 4) (4 * d.M₀ + 2 * M₄ + 7)
    c₁ γ α r q q' (g + f)} with hT
  have mT : MeasurableSet T := (continuous_const.add continuous_id).measurable
    (NewLaw.measurableSet_hasInsertion _ _ c₁ γ α r q q')
  have hY0 := hY.part 0 1
  have hlaw : P {ω | zoom γ y R (Y y R ω) ∈ T} = P {ω | Y 0 1 ω ∈ T} := by
    have h1 := congrArg (fun ν => ν T) (map_replaced hμ hY y hR)
    have mz : Measurable fun ω => zoom γ y R (Y y R ω) :=
      (NewLaw.continuous_zoom γ y R).measurable.comp (hY.part y R).measurable
    rwa [Measure.map_apply mz mT, Measure.map_apply hY0.measurable mT] at h1
  change _ ≤ P {ω | zoom γ y R (Y y R ω) ∈ T}
  rw [hlaw]
  -- the shift
  obtain ⟨h, H, hh, hint, hbr⟩ := hC q hq q' hq' hne
  have hshift := FieldRelativeShift.proof μ Ω P W hY.isonormal _ _ hY0 h H hint
    (innerPattern c₁ γ α κ r g ∩ smallFrom (3 / 2) (d.ζ / 4) ∩ smallFrom 0 M₄) univ T
    (((measurableSet_innerPattern c₁ γ α κ r g).inter (measurableSet_smallFrom _ _)).inter
      (measurableSet_smallFrom _ _)) MeasurableSet.univ (fun _ => iff_of_true trivial trivial)
    (subset_univ _) fun f hf => hasInsertion_of_bridge hκ hm hd.zeta hd.rho.2
      (hd.net_norm q hq) (hd.net_norm q' hq') hbr hg hp hn hf.1.1 hf.1.2 hf.2
  have hbefore := hB Ω P W ψ Y hY g hg hgs r hr hrr
  simp only [mem_univ, ofPred_true, measure_univ, mul_one] at hshift
  have h1 : ENNReal.ofReal (c₃ ^ 2) ≤ ENNReal.ofReal (Real.exp (C ^ 2)) * P {ω | Y 0 1 ω ∈ T} := by
    rw [ENNReal.ofReal_pow hc₃.le]
    refine (pow_le_pow_left' hbefore 2).trans (hshift.trans ?_)
    gcongr
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

end PlanarASD
