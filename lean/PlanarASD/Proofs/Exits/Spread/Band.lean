module

public import PlanarASD.Statements.Exits.Units
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Main
public import PlanarASD.Statements.Section3.Moments
import PlanarASD.Proofs.Barrier.AssemblyBelow
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyMoments

/-! # The moments of the coarse-grained inverse in the band

Proof of `BandMoments.Stmt`, (13.4), §13.1, from Theorem B (its
upper half) and `D > 1`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- `F₊ < γ`, that is `σ > 0`, §13.1. -/
theorem max_excess_lt {γ α : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : α < 1 - γ) :
    max (excess γ α) 0 < γ := by
  refine max_lt ?_ hγ.1
  rw [excess]
  linarith [hγ.2]

/-- The upper half of Theorem B as a bound with a constant that serves all streams, §13.1. -/
theorem exists_mean_le (hB : TheoremB.Stmt) : ForExponents fun φ μ γ α => ∀ a : ℝ,
    max (excess γ α) 0 / γ < a → ∃ C : ℝ, 1 ≤ C ∧ EveryStream φ μ γ fun P ψ =>
      ∀ y ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) y ≤ C * y ^ (-a) := by
  intro φ μ _ hφ hμ γ hγ α hα a ha
  have ha0 : 0 < a := (div_nonneg (le_max_right _ _) hγ.1.le).trans_lt ha
  obtain ⟨Ω₀, _, P₀, ψ₀, _, hψ₀⟩ := (StreamExists.proof φ μ hφ hμ γ hγ).1
  have ht := ((hB φ μ hφ hμ γ hγ α hα).2 Ω₀ P₀ ψ₀ hψ₀).2.1
  have hmeas : Measurable ψ₀ := by obtain ⟨W, -, h⟩ := hψ₀; exact h.measurable
  obtain ⟨y₀, hy₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ht.eventually_lt_const ha)
  have hy₀ : 0 < y₀ := hy₀
  set y₁ := min y₀ 1
  have hy₁ : 0 < y₁ := lt_min hy₀ one_pos
  refine ⟨y₁⁻¹, (one_le_inv₀ hy₁).2 (min_le_right _ _), fun Ω _ P _ ψ hψ y hy => ?_⟩
  rw [BarrierAsm.meanInv_congr StreamExists.proof InverseContinuous.proof hφ hμ hγ hψ hψ₀ hy.1]
  obtain ⟨c0, c1, -⟩ := MeanInvMonotone.proof Ω₀ P₀ ψ₀ hmeas y hy.1
  have e1 : 1 ≤ y ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2 (by linarith)
  have e2 : 1 ≤ y₁⁻¹ := (one_le_inv₀ hy₁).2 (min_le_right _ _)
  rcases lt_or_ge y y₁ with h1 | h1
  · have h2 : Real.log (meanInv P₀ (fun ω => ψ₀ ω) y) / Real.log (1 / y) < a :=
      h ⟨hy.1, h1.trans_le (min_le_left _ _)⟩
    have h3 : 0 < Real.log (1 / y) :=
      Real.log_pos ((one_lt_div hy.1).2 (h1.trans_le (min_le_right _ _)))
    rw [div_lt_iff₀ h3, one_div, Real.log_inv] at h2
    have h4 : meanInv P₀ (fun ω => ψ₀ ω) y ≤ y ^ (-a) := by
      rw [← Real.log_le_log_iff c0 (by linarith), Real.log_rpow hy.1]
      linarith
    exact h4.trans (le_mul_of_one_le_left (by linarith) e2)
  · calc _ ≤ y⁻¹ := c1
      _ ≤ y₁⁻¹ := inv_anti₀ hy₁ h1
      _ ≤ _ := le_mul_of_one_le_right (by linarith) e1

/-- The two cases of §13.1 for `l ≥ r`: `l^{-γ} c(ν l^{-γ}) ≤ C r^{-ζ} H l^{-σ}`. -/
theorem band_arith {γ F ζ C r ν l c : ℝ} (hγ : 0 < γ) (hF : 0 ≤ F) (hζ : 0 < ζ) (hC : 1 ≤ C)
    (hr : 0 < r) (hrl : r ≤ l) (hl1 : l ≤ 1) (hν : r ^ γ ≤ ν)
    (h1 : ν * l ^ (-γ) ≤ 1 → c ≤ C * (ν * l ^ (-γ)) ^ (-((F + ζ) / γ)))
    (h2 : c ≤ (ν * l ^ (-γ))⁻¹) :
    l ^ (-γ) * c ≤ C * (r ^ (-ζ) * r ^ (-F)) * l ^ (-(γ - F)) := by
  have hl : 0 < l := hr.trans_le hrl
  have hb : 0 < F + ζ := by linarith
  have hν0 : 0 < ν := (Real.rpow_pos_of_pos hr γ).trans_le hν
  set y := ν * l ^ (-γ) with hy
  have hy0 : 0 < y := by positivity
  have hq0 : 0 < r / l := by positivity
  have hyr : (r / l) ^ γ ≤ y := by
    rw [Real.div_rpow hr.le hl.le, div_eq_mul_inv, ← Real.rpow_neg hl.le]
    exact mul_le_mul_of_nonneg_right hν (by positivity)
  have hc : c ≤ C * (r / l) ^ (-(F + ζ)) := by
    rcases le_or_gt y 1 with h | h
    · refine (h1 h).trans ?_
      gcongr
      calc y ^ (-((F + ζ) / γ)) ≤ ((r / l) ^ γ) ^ (-((F + ζ) / γ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hyr (neg_nonpos.2 (by positivity))
        _ = _ := by
            rw [← Real.rpow_mul hq0.le]
            congr 1
            field_simp
    · have e : 1 ≤ (r / l) ^ (-(F + ζ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 ((div_le_one hl).2 hrl) (by linarith)
      calc c ≤ y⁻¹ := h2
        _ ≤ 1 := inv_le_one_of_one_le₀ h.le
        _ ≤ _ := by nlinarith
  calc l ^ (-γ) * c ≤ l ^ (-γ) * (C * (r / l) ^ (-(F + ζ))) := by gcongr
    _ = C * (r ^ (-ζ) * r ^ (-F)) * (l ^ (-(γ - F)) * l ^ ζ) := by
        rw [Real.div_rpow hr.le hl.le, Real.rpow_neg hl.le (F + ζ), div_inv_eq_mul,
          show -(F + ζ) = -ζ + -F by ring, Real.rpow_add hr, Real.rpow_add hl F ζ,
          show -(γ - F) = -γ + F by ring, Real.rpow_add hl (-γ) F]
        ring
    _ ≤ C * (r ^ (-ζ) * r ^ (-F)) * (l ^ (-(γ - F)) * 1) := by
        gcongr
        exact Real.rpow_le_one hl.le hl1 hζ.le
    _ = _ := by rw [mul_one]

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **(13.4)**, §13.1: the moments of the coarse-grained inverses for every `ν` in the band. -/
theorem BandMoments.proof_of (hB : TheoremB.Stmt) (hD : DimensionGtOne.Stmt) :
    BandMoments.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ζ hζ
  have hγ0 := hγ.1
  have hF0 : 0 ≤ max (excess γ α) 0 := le_max_right _ _
  have hFγ := max_excess_lt hγ (hD φ μ hφ hμ γ hγ α hα)
  obtain ⟨C, hC, hc⟩ := exists_mean_le hB φ μ hφ hμ γ hγ α hα ((max (excess γ α) 0 + ζ) / γ)
    (by gcongr; linarith)
  have hM : ∀ q : ℝ, ∃ M : ℝ, 0 < q → 0 < M ∧ EveryStream φ μ γ fun P ψ =>
      ∀ ν : ℝ, 0 < ν → ∀ (z : Plane) (l : ℝ), IsTriadic l → l ≤ 1 →
        eLpNorm (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (M * l ^ (-γ) * meanInv P (fun ω => ψ ω) (ν * l ^ (-γ))) := by
    intro q
    by_cases hq : 0 < q
    · obtain ⟨M, hM, h⟩ := Moments.proof φ μ hφ hμ γ hγ q hq
      exact ⟨M, fun _ => ⟨hM, fun Ω _ P _ ψ hψ => (h Ω P ψ hψ).2⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose M hM using hM
  refine ⟨fun q => max 1 (M q * C), fun Ω _ P _ ψ hψ r hr hr1 ν hν q hq z l hl hl1 => ?_⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  have hν0 : 0 < ν := (Real.rpow_pos_of_pos hr0 γ).trans_le hν.1
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  simp only [unitTime, timeGap]
  set F := max (excess γ α) 0
  obtain ⟨hM0, hMb⟩ := hM q hq
  rcases lt_or_ge l r with h | h
  · -- `l < r`: the bound of Lemma 5.3
    have hb : ∀ ω, ‖coarseNorm (openSquare z l) ν (ψ ω)‖ ≤ r ^ (-γ) := fun ω => by
      rw [Real.norm_of_nonneg (InverseAsm.coarseNorm_nonneg _ _ _), Real.rpow_neg hr0.le]
      exact (CoarseNormBounds.proof z l ν hl0 hν0 (ψ ω) (ψ ω).continuous.continuousOn).2.1.trans
        (inv_anti₀ (by positivity) hν.1)
    have hm := (InverseAsm.measurable_coarseNorm InverseContinuous.proof hψm z hl0 hν0)
    refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable (Eventually.of_forall hb)).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 1 ≤ r ^ (-ζ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
    have e2 : r ^ (-(γ - F)) ≤ l ^ (-(γ - F)) :=
      Real.rpow_le_rpow_of_nonpos hl0 h.le (by linarith)
    calc r ^ (-γ) = 1 * (1 * r ^ (-F)) * r ^ (-(γ - F)) := by
          rw [one_mul, one_mul, ← Real.rpow_add hr0]; congr 1; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · refine (hMb Ω P ψ hψ ν hν0 z l hl hl1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hy : 0 < ν * l ^ (-γ) := by positivity
    have h3 := band_arith hγ0 hF0 hζ hC hr0 h hl1 hν.1
      (fun hy1 => hc Ω P ψ hψ _ ⟨hy, hy1⟩) (MeanInvMonotone.proof Ω P ψ hψm _ hy).2.1
    calc _ = M q * (l ^ (-γ) * meanInv P (fun ω => ψ ω) (ν * l ^ (-γ))) := by ring
      _ ≤ M q * (C * (r ^ (-ζ) * r ^ (-F)) * l ^ (-(γ - F))) := by gcongr
      _ = M q * C * (r ^ (-ζ) * r ^ (-F)) * l ^ (-(γ - F)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end PlanarASD
