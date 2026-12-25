module

public import PlanarASD.Statements.Main
public import PlanarASD.Statements.Section3.Contours
public import PlanarASD.Statements.Section3.LowerBound
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Inverse.Elementary
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deduction of Theorem B, §3.3, from Propositions 3.4, 3.5, 3.6, 7.1 and the two lower
bounds of Section 8. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology

namespace PlanarASD

/-- (3.15), §3.3; step `u.upper.b`: if `0 ≤ b < 1` and `γ b > F`, then `ν^b c(ν)` is
bounded. -/
theorem upper_b (hS : Scalar.Stmt) (hI : Insertion.Stmt) : ForExponents fun φ μ γ α =>
    ∀ b ∈ Ico (0 : ℝ) 1, excess γ α < γ * b → EveryStream φ μ γ fun P ψ =>
      ∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, ν ^ b * meanInv P (fun ω => ψ ω) ν ≤ M := by
  intro φ μ _ hφ hμ γ hγ α hα b hb hF Ω _ P _ ψ hψ
  by_contra hcon
  obtain ⟨E, -, hE, hU⟩ := hS φ μ hφ hμ γ hγ b hb Ω P ψ hψ hcon
  have hg0 : 0 < γ * (1 - b) := mul_pos hγ.1 (by linarith [hb.2])
  have hg1 : γ * (1 - b) < 1 := by nlinarith [hγ.1, hγ.2, hb.1, hb.2]
  have key : ∀ s, 1 / 2 < s → s < 1 - γ * (1 - b) / 2 → 2 - γ - α - γ ≤ 2 - 2 * s := by
    intro s h1 h2
    refine hI φ μ hφ hμ γ hγ α hα s ⟨h1, by linarith⟩ Ω P ψ hψ fun hae => hE.ne' ?_
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
    obtain ⟨a, a', U, h, hs⟩ := hU ω hω
    exact not_not.2 ⟨a, a', U, h, hs s (by linarith) h2⟩
  have : 2 - γ - α - γ ≤ 2 - 2 * (1 - γ * (1 - b) / 2) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm : max (1 / 2) (1 - γ * (1 - b) / 2 - ε / 2) < 1 - γ * (1 - b) / 2 :=
      max_lt (by linarith) (by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_between hm
    have := key s ((le_max_left _ _).trans_lt hs1) hs2
    have := (le_max_right (1 / 2) (1 - γ * (1 - b) / 2 - ε / 2)).trans_lt hs1
    linarith
  unfold excess at hF
  nlinarith

/-- `log (C ν^{-a}) / log (1/ν) → a`. -/
theorem tendsto_log_rpow {C : ℝ} (hC : 0 < C) (a : ℝ) :
    Tendsto (fun ν : ℝ => Real.log (C * ν ^ (-a)) / Real.log (1 / ν)) (𝓝[>] 0) (𝓝 a) := by
  have hL : Tendsto (fun ν : ℝ => Real.log (1 / ν)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun ν : ℝ => Real.log C / Real.log (1 / ν) + a) (𝓝[>] 0) (𝓝 (0 + a)) :=
    (hL.const_div_atTop _).add_const a
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.eventually_gt_atTop 0] with ν (hν : 0 < ν) hl
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hν _).ne', Real.log_rpow hν, add_div]
  congr 1
  rw [one_div, Real.log_inv] at hl ⊢
  field_simp [show Real.log ν ≠ 0 by linarith]

/-- **Theorem B**, §3.3. -/
theorem TheoremB.proof_of (hS : Scalar.Stmt) (hI : Insertion.Stmt) (hE : Equality.Stmt)
    (hL : LowerBound.Stmt) (hB : BoundedBelow.Stmt) (hD : DimensionGtOne.Stmt)
    (hM : InverseMean.Stmt) : TheoremB.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  have hα1 : α < 1 - γ := hD φ μ hφ hμ γ hγ α hα
  obtain ⟨c₀, hc₀, hlow⟩ := hL φ μ hφ hμ γ hγ α hα
  have hbd : excess γ α < 0 → EveryStream φ μ γ fun P ψ => BoundedMean P ψ := by
    intro hF Ω _ P _ ψ hψ
    obtain ⟨M, hM⟩ := upper_b hS hI φ μ hφ hμ γ hγ α hα 0 ⟨le_rfl, one_pos⟩ (by simpa using hF)
      Ω P ψ hψ
    exact ⟨M, fun ν hν => by simpa using hM ν hν⟩
  refine ⟨⟨c₀, hc₀, hlow⟩, fun Ω _ P _ ψ hψ => ?_⟩
  have hlow := hlow Ω P ψ hψ
  have hup : ∀ b ∈ Ico (0 : ℝ) 1, excess γ α < γ * b →
      ∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, ν ^ b * meanInv P (fun ω => ψ ω) ν ≤ M := fun b hb h =>
    upper_b hS hI φ μ hφ hμ γ hγ α hα b hb h Ω P ψ hψ
  have hbdd : excess γ α < 0 → BoundedMean P ψ := fun hF => hbd hF Ω P ψ hψ
  have hFγ : excess γ α < γ := by unfold excess; linarith [hγ.2]
  have hpos : ∀ ν ∈ Ioc (0 : ℝ) 1, 0 < meanInv P (fun ω => ψ ω) ν := fun ν hν =>
    (mul_pos hc₀ (Real.rpow_pos_of_pos hν.1 _)).trans_le (hlow ν hν)
  have hI1 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hmono : ∀ ν ∈ Ioo (0 : ℝ) 1, 0 < Real.log (1 / ν) := fun ν hν =>
    Real.log_pos (by rw [lt_div_iff₀ hν.1]; linarith [hν.2])
  refine ⟨fun ν hν => ?_, ?_, ⟨fun hb => ?_, hbdd⟩⟩
  · have h := hM φ μ hφ hμ γ hγ Ω P ψ hψ 0 ν hν
    simp only [Matrix.trace_fin_two]
    exact (h 0 0).1.add (h 1 1).1
  · -- the limit, from two bounds
    have lower : ∀ x < max (excess γ α) 0 / γ, ∀ᶠ ν : ℝ in 𝓝[>] 0,
        x < Real.log (meanInv P (fun ω => ψ ω) ν) / Real.log (1 / ν) := by
      intro x hx
      obtain ⟨c, a, hc, ha, hca⟩ : ∃ c a : ℝ, 0 < c ∧ max (excess γ α) 0 / γ ≤ a ∧
          ∀ ν ∈ Ioc (0 : ℝ) 1, c * ν ^ (-a) ≤ meanInv P (fun ω => ψ ω) ν := by
        rcases le_or_gt 0 (excess γ α) with hF | hF
        · exact ⟨c₀, excess γ α / γ, hc₀, by rw [max_eq_left hF], hlow⟩
        · obtain ⟨c, hc, h⟩ := hB φ μ hφ hμ γ hγ (hbd hF)
          exact ⟨c, 0, hc, by rw [max_eq_right hF.le]; simp, fun ν hν => by
            simpa using h Ω P ψ hψ ν hν⟩
      filter_upwards [(tendsto_log_rpow hc a).eventually_const_lt (hx.trans_le ha),
        hI1] with ν h1 hν
      refine h1.trans_le (div_le_div_of_nonneg_right ?_ (hmono ν hν).le)
      exact Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hν.1 _)) (hca ν ⟨hν.1, hν.2.le⟩)
    have upper : ∀ x > max (excess γ α) 0 / γ, ∀ᶠ ν : ℝ in 𝓝[>] 0,
        Real.log (meanInv P (fun ω => ψ ω) ν) / Real.log (1 / ν) < x := by
      intro x hx
      have h0 : 0 ≤ max (excess γ α) 0 / γ := div_nonneg (le_max_right _ _) hγ.1.le
      have h1 : max (excess γ α) 0 / γ < 1 := (div_lt_one hγ.1).2 (max_lt hFγ hγ.1)
      obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min hx h1)
      have hFb : excess γ α < γ * b :=
        (le_max_left _ 0).trans_lt (by rw [div_lt_iff₀ hγ.1] at hb1; linarith)
      obtain ⟨M, hM⟩ := hup b ⟨h0.trans hb1.le, hb2.trans_le (min_le_right _ _)⟩ hFb
      have hM1 : 0 < max M 1 := one_pos.trans_le (le_max_right _ _)
      filter_upwards [(tendsto_log_rpow hM1 b).eventually_lt_const
        (hb2.trans_le (min_le_left _ _)), hI1] with ν h1 hν
      refine (div_le_div_of_nonneg_right ?_ (hmono ν hν).le).trans_lt h1
      have hν' : ν ∈ Ioc (0 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
      refine Real.log_le_log (hpos ν hν') ?_
      rw [Real.rpow_neg hν.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hν.1 _),
        mul_comm]
      exact (hM ν hν').trans (le_max_left _ _)
    exact tendsto_order.2 ⟨lower, upper⟩
  · -- bounded only if `F < 0`
    by_contra hF
    push Not at hF
    rcases hF.eq_or_lt with hF | hF
    · exact hE φ μ hφ hμ γ hγ α hα hF.symm Ω P ψ hψ hb
    obtain ⟨M, hM⟩ := hb
    have ha : 0 < excess γ α / γ := div_pos hF hγ.1
    have ht : Tendsto (fun ν : ℝ => c₀ * ν ^ (-(excess γ α / γ))) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop hc₀
    obtain ⟨ν, h1, hν⟩ := ((ht.eventually_gt_atTop M).and hI1).exists
    linarith [hlow ν ⟨hν.1, hν.2.le⟩, hM ν ⟨hν.1, hν.2.le⟩]

end PlanarASD
