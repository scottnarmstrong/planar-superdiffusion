module

public import PlanarASD.Statements.Insertion.Disk
public import PlanarASD.Proofs.Insertion.Disk.Local
import PlanarASD.Proofs.Insertion.Disk.Scaling
import PlanarASD.Proofs.Insertion.NewLaw.Events
import PlanarASD.Proofs.Insertion.Sites.Fields
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyFields
import PlanarASD.Proofs.Field.AssemblyStream
import PlanarASD.Proofs.Gauss.Kernels.PartField

/-! # The noise before the shift

For `OneDisk`, proof of Lemma 10.7: the pattern near the centre, `|Y'| ≤ ζ/4` for `3/2 ≤ |x| ≤ 2`
and `|Y'| ≤ M₄` occur together with a probability that is bounded from below. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD.OneDisk

variable {φ : Plane → ℝ} {μ : Measure ℝ} {γ α c₁ : ℝ}

private theorem zoom_one (f : C(Plane, ℝ)) : zoom γ 0 1 f = f := by
  ext x
  change (1 : ℝ) ^ (-γ) * f (0 + (1 : ℝ) • x) = f x
  rw [Real.one_rpow, one_mul, zero_add, one_smul]

/-- Markov's inequality for the supremum on the disk, proof of Lemma 10.7. -/
private theorem prob_large {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → C(Plane, ℝ)}
    (hY : Measurable Y) {b t : ℝ} (ht : 0 < t)
    (h : ∫⁻ ω, ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖Y ω x‖ₑ ∂P ≤ ENNReal.ofReal b) :
    P {ω | Y ω ∉ smallFrom 0 t} ≤ ENNReal.ofReal (b / t) := by
  have hm : Measurable fun f : C(Plane, ℝ) => ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖f x‖ₑ :=
    (lowerSemicontinuous_biSup fun x _ =>
      ((continuous_eval_const x).enorm).lowerSemicontinuous).measurable
  have ht' : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have h1 := meas_ge_le_lintegral_div (μ := P) (hm.comp hY).aemeasurable ht' ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos ht]
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.div_le_div_right h _))
  simp only [smallFrom, mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨x, hx, -, hxt⟩ := hω
  have h2 : ENNReal.ofReal t ≤ ‖Y ω x‖ₑ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hxt.le
  exact h2.trans (le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : Plane) 2) => ‖Y ω x‖ₑ) x hx)

private theorem mem_shells_replaced {n : ℤ} {ρ₀ : ℝ} (hρ : ρ₀ ≤ 1 / 4) {p : NoisePoint}
    (hp : p.1 ≤ n) (h : physicalPoint p ∈ Metric.ball (0 : Plane) (1 / 2)) :
    p ∈ replacedNoise ((3 : ℝ) ^ n) ρ₀ 0 1 :=
  ⟨by rw [mul_one]; exact zpow_le_zpow_right₀ (by norm_num) hp,
    Metric.ball_subset_ball (by linarith) h⟩

/-- The three events before the shift occur together with a probability that is bounded from below,
proof of Lemma 10.7. -/
theorem prob_before [IsFiniteMeasure μ] (hP : Pattern.Stmt) (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : IsCrossingExponent φ μ γ α)
    (hc : IsCountConstant φ μ γ α c₁) {d : SiteData} (hd : d.Valid φ μ γ) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ c₃ M₄ r₁ : ℝ, 0 < c₃ ∧ 0 < M₄ ∧ 0 < r₁ ∧
      EverySiteModel φ μ γ d.lam d.ρ₀ fun P _ Y => ∀ g : C(Plane, ℝ),
        (∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ 2 * d.M₀ + 2) →
        HasSmoothBound d.M₁ g → ∀ r : ℝ, IsTriadic r → r ≤ r₁ →
          ENNReal.ofReal c₃ ≤ P {ω | Y 0 1 ω ∈
            innerPattern c₁ γ α κ r g ∩ smallFrom (3 / 2) (d.ζ / 4) ∩ smallFrom 0 M₄} := by
  obtain ⟨κ, hκ, H⟩ := hP φ μ hφ hμ γ hγ α hα c₁ hc
  obtain ⟨n, hn⟩ := hd.lam_triadic
  have hζ := hd.zeta.1
  have hρ0 := hd.rho.1
  have hρ1 := hd.rho.2
  have hn3 : n ≤ -3 := by
    refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 ?_
    rw [← hn]
    exact hd.lam_le.trans (by norm_num)
  obtain ⟨c, r₀, hc0, hr₀, H⟩ := H (n + 3) (by omega) (27 * (2 * d.M₀ + 2 + d.M₁))
  have hM₄ : 0 < d.ζ / (2 * c) := by positivity
  refine ⟨κ, hκ, c / 4, d.ζ / (2 * c), r₀, by positivity, hM₄, hr₀, ?_⟩
  intro Ω _ P _ W ψ Y hY g hg hgs r hr hrr
  have hW := hY.isonormal
  have hYp := hY.part 0 1
  -- the fields
  have mD : MeasurableSet (physicalPoint ⁻¹' Metric.ball (0 : Plane) (1 / 2)) := by
    have h1 : Measurable fun p : NoisePoint => (3 : ℝ) ^ p.1 :=
      (measurable_from_top (f := fun n : ℤ => (3 : ℝ) ^ n)).comp measurable_fst
    have h2 : Measurable physicalPoint :=
      (h1.mul (measurable_fst.comp measurable_snd)).smul (measurable_snd.comp measurable_snd)
    exact h2 measurableSet_ball
  have mS : ∀ J : Set ℤ, MeasurableSet (shells J) := fun J =>
    measurable_fst (MeasurableSet.of_discrete (s := J))
  set D : Set NoisePoint := physicalPoint ⁻¹' Metric.ball (0 : Plane) (1 / 2) with hD
  set S : Set NoisePoint := replacedNoise d.lam d.ρ₀ 0 1 with hS
  have hSsub : S ⊆ shells (Iic n) := fun p hp => by
    have h1 := hp.1
    rw [mul_one, hn] at h1
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  have hex := fun T hT m hm => (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ T hT).2.2 m hm
  obtain ⟨Ψ, hΨ⟩ := hex (shells (Iic n)) (mS _) n subset_rfl
  obtain ⟨Ψ', hΨ'⟩ := hex (shells (Iic (n + 3))) (mS _) (n + 3) subset_rfl
  obtain ⟨Y₁, hY₁⟩ := hex (shells (Iic n) ∩ D) ((mS _).inter mD) n inter_subset_left
  obtain ⟨Y₂, hY₂⟩ := hex (shells (Iic n) ∩ (S \ D))
    ((mS _).inter ((measurableSet_replacedNoise _ _ _ _).diff mD)) n inter_subset_left
  have hYp' : IsFieldOf (partKernel (shells (Iic n) ∩ S) (shellKernel γ φ)) W P (Y 0 1) := by
    rwa [inter_eq_right.2 hSsub]
  have hDS : shells (Iic n) ∩ D ⊆ S := fun p hp => by
    rw [hS, hn]
    exact mem_shells_replaced hρ1 hp.1 hp.2
  have hsum : ∀ᵐ ω ∂P, ∀ x, Y 0 1 ω x = Y₁ ω x + Y₂ ω x := by
    refine Sites.field_add hW hYp' hY₁ hY₂ fun x p => ?_
    simp only [partKernel, indicator]
    by_cases h1 : p ∈ shells (Iic n) <;> by_cases h2 : p ∈ D
    · have h3 : p ∈ S := hDS ⟨h1, h2⟩
      simp [h1, h2, h3]
    · by_cases h3 : p ∈ S <;> simp [h1, h2, h3]
    · simp [h1]
    · simp [h1]
  -- the noise that matters near the centre and in the outer ring
  have hA : ∀ p : NoisePoint, p.1 ≤ n → d.A₀ * (3 : ℝ) ^ p.1 ≤ 1 / 32 := fun p hp => by
    have h1 : (3 : ℝ) ^ p.1 ≤ d.lam := by rw [hn]; exact zpow_le_zpow_right₀ (by norm_num) hp
    have := mul_le_mul_of_nonneg_left h1 hd.A₀_pos.le
    linarith [hd.lam_rho]
  have hclose : ∀ p : NoisePoint, p.1 ∈ Iic n → (∃ x ∈ Metric.closedBall (0 : Plane) (2 / 27),
      ‖x - physicalPoint p‖ < d.A₀ * (3 : ℝ) ^ p.1) → p ∈ D := by
    rintro p hp ⟨x, hx, hxp⟩
    rw [mem_closedBall_zero_iff] at hx
    have h1 := norm_sub_norm_le (physicalPoint p) x
    rw [norm_sub_rev] at h1
    change physicalPoint p ∈ Metric.ball (0 : Plane) (1 / 2)
    rw [mem_ball_zero_iff]
    linarith [hA p hp]
  have hin1 := (ShellRestriction.proof φ μ hμ γ d.A₀ hd.support Ω P W hW (Iic n) D Ψ Y₁ hΨ hY₁).1
    _ hclose
  have hin2 := (ShellRestriction.proof φ μ hμ γ d.A₀ hd.support Ω P W hW (Iic n) S Ψ _ hΨ hYp').1
    _ fun p hp h => hDS ⟨hp, hclose p hp h⟩
  have hout := (ShellRestriction.proof φ μ hμ γ d.A₀ hd.support Ω P W hW (Iic n) D Ψ Y₁ hΨ hY₁).2
    {x : Plane | 3 / 2 ≤ ‖x‖} fun p hp hpn x hx => by
      have h1 : ‖physicalPoint p‖ < 1 / 2 := mem_ball_zero_iff.1 hp
      have h2 := norm_sub_norm_le x (physicalPoint p)
      have h3 : 3 / 2 ≤ ‖x‖ := hx
      linarith [hA p hpn]
  -- the pattern
  set g' := zoom γ 0 (1 / 27) g with hg'
  have hsm := zoom_smooth hγ (by linarith [hd.one_le_M₀]) (by linarith [hd.one_le_M₁]) hg hgs
  have hpat := H Ω P W Ψ' hW hΨ' r hr hrr g' hsm.1 hsm.2
  have hlaw : P.map (fun ω => zoom γ 0 (1 / 27) (Ψ ω)) = P.map Ψ' := by
    have := map_zoom hμ hW (-3) 0 (S := shells (Iic n)) (S' := shells (Iic (n + 3)))
      (fun p _ => by
        change p.1 + -3 ≤ n ↔ p.1 ≤ n + 3
        omega) hΨ hΨ'
    have e : (3 : ℝ) ^ (-3 : ℤ) = 1 / 27 := by norm_num
    rwa [e] at this
  have hzadd : ∀ f : C(Plane, ℝ), zoom γ 0 (1 / 27) (g + f) =
      zoom γ 0 (1 / 27) f + g' := fun f => by
    ext x
    rw [ContinuousMap.add_apply, hg', zoom_centre, zoom_centre, zoom_centre,
      ContinuousMap.add_apply]
    ring
  have hzm : Measurable (zoom γ 0 (1 / 27)) := (NewLaw.continuous_zoom γ 0 (1 / 27)).measurable
  have mcore : MeasurableSet {f : C(Plane, ℝ) | f + g' ∈ patternCore c₁ γ α κ r} :=
    ((isOpen_patternCore c₁ γ α κ r).preimage (continuous_id.add continuous_const)).measurableSet
  have hΨc : ENNReal.ofReal c ≤ P {ω | Ψ ω ∈ innerPattern c₁ γ α κ r g} := by
    refine hpat.trans (le_of_eq ?_)
    have h1 := congrArg (fun ν => ν {f : C(Plane, ℝ) | f + g' ∈ patternCore c₁ γ α κ r}) hlaw
    have mz : Measurable fun ω => zoom γ 0 (1 / 27) (Ψ ω) := hzm.comp hΨ.measurable
    rw [Measure.map_apply mz mcore,
      Measure.map_apply hΨ'.measurable mcore] at h1
    refine h1.symm.trans (congrArg P ?_)
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, innerPattern, hzadd]
  have hcongr : ∀ f f' : C(Plane, ℝ), (∀ x ∈ Metric.closedBall (0 : Plane) (2 / 27), f x = f' x) →
      f ∈ innerPattern c₁ γ α κ r g → f' ∈ innerPattern c₁ γ α κ r g := fun f f' hff h => by
    refine patternCore_congr hκ.2.le (fun x hx => ?_) h
    rw [zoom_centre, zoom_centre, ContinuousMap.add_apply, ContinuousMap.add_apply, hff]
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  -- the bounds
  have hmean := hd.mean Ω P W ψ Y hY 0 1 ⟨0, by simp⟩ le_rfl
  simp only [zoom_one] at hmean
  have hsup1 := prob_large hYp.measurable (show 0 < d.ζ / 4 by positivity) hmean
  have hsup2 := prob_large hYp.measurable hM₄ hmean
  rw [show d.ζ / 8 / (d.ζ / 4) = 1 / 2 by field_simp; norm_num] at hsup1
  rw [show d.ζ / 8 / (d.ζ / (2 * c)) = c / 4 by field_simp; norm_num] at hsup2
  -- independence
  have hind : IndepFun Y₁ Y₂ P := by
    have := IndependentParts.proof μ Ω P W hW Bool
      (fun b => bif b then shells (Iic n) ∩ D else shells (Iic n) ∩ (S \ D))
      (fun _ => shellKernel γ φ) (fun b => bif b then Y₁ else Y₂) (by
        have h0 : Disjoint (shells (Iic n) ∩ D) (shells (Iic n) ∩ (S \ D)) :=
          disjoint_left.2 fun p h1 h2 => h2.2.2 h1.2
        rintro (_ | _) (_ | _) hb
        exacts [absurd rfl hb, h0.symm, h0, absurd rfl hb]) (by
        rintro (_ | _)
        exacts [hY₂, hY₁])
    exact this.indepFun (show true ≠ false by decide)
  have m1 := measurableSet_innerPattern c₁ γ α κ r g
  have m2 := measurableSet_smallFrom (3 / 2) (d.ζ / 4)
  have p1 : ENNReal.ofReal c ≤ P (Y₁ ⁻¹' innerPattern c₁ γ α κ r g) := by
    refine hΨc.trans (measure_mono_ae ?_)
    filter_upwards [hin1] with ω hω h
    exact hcongr _ _ hω h
  have p2 : ENNReal.ofReal (1 / 2) ≤ P (Y₂ ⁻¹' smallFrom (3 / 2) (d.ζ / 4)) := by
    have h1 : P (Y₂ ⁻¹' smallFrom (3 / 2) (d.ζ / 4))ᶜ ≤ ENNReal.ofReal (1 / 2) := by
      refine (measure_mono_ae ?_).trans hsup1
      filter_upwards [hsum, hout] with ω h2 h3 h4 h5
      refine h4 fun x hx hx' => ?_
      have := h5 x hx (norm_nonneg x)
      rwa [h2 x, h3 x hx', zero_add] at this
    have h2 := measure_add_measure_compl (μ := P) (hY₂.measurable m2)
    rw [measure_univ] at h2
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := 1 / 2))).1 ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      ENNReal.ofReal_one, ← h2]
    gcongr
  have p3 : ENNReal.ofReal (c / 2) ≤ P (Y₁ ⁻¹' innerPattern c₁ γ α κ r g ∩
      Y₂ ⁻¹' smallFrom (3 / 2) (d.ζ / 4)) := by
    rw [hind.measure_inter_preimage_eq_mul _ _ m1 m2, show c / 2 = c * (1 / 2) by ring,
      ENNReal.ofReal_mul hc0.le]
    exact mul_le_mul' p1 p2
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := c / 4))).1 ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show c / 4 + c / 4 = c / 2 by ring]
  refine p3.trans ?_
  refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add_right hsup2 _))
  refine measure_mono_ae ?_
  filter_upwards [hsum, hout, hin1, hin2] with ω h1 h2 h3 h4 ⟨h5, h6⟩
  by_cases h7 : Y 0 1 ω ∈ smallFrom 0 (d.ζ / (2 * c))
  · refine Or.inl ⟨⟨hcongr _ _ (fun x hx => (h3 x hx).symm.trans (h4 x hx)) h5, ?_⟩, h7⟩
    intro x hx hx'
    rw [h1 x, h2 x hx', zero_add]
    exact h6 x hx hx'
  · exact Or.inr h7

end PlanarASD.OneDisk
