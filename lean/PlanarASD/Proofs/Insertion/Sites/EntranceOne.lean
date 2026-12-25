module

public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Closing.Close4
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Shift.Duality
import PlanarASD.Proofs.Topology.SeparationProofs
import PlanarASD.Proofs.Topology.ShortPaths
import PlanarASD.Proofs.Topology.Thresholds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The entrance at one radius (proof of Lemma 10.5)

For every `p > 0` there are `ζ` and a measurable set `T` of functions, which depends only on the
values in the annulus `2 ≤ |x| ≤ 4`, such that the stream lies in `T` with probability at most `p`,
and every function outside `T` has property (i) of a typical radius. -/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal FourierTransform

namespace PlanarASD.Sites

/-- The annulus `2 ≤ |x| ≤ 4` of property (i). -/
@[expose] def entranceRing : Set Plane := {x | 2 ≤ dist x 0 ∧ dist x 0 ≤ 4}

private theorem isRegion_ring : IsRegion entranceRing :=
  Or.inr (Or.inr ⟨0, 2, 4, by norm_num, by norm_num, rfl⟩)

private theorem isCompact_ring : IsCompact entranceRing := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 4)).subset fun _ h => h.2

/-- The radial segment to the inner circle. -/
private theorem ring_joined_circle {y : Plane} (hy : y ∈ entranceRing) :
    ∃ w : Plane, ‖w‖ = 2 ∧ JoinedIn entranceRing y w := by
  obtain ⟨h1, h2⟩ := hy
  rw [dist_zero_right] at h1 h2
  have h0 : 0 < ‖y‖ := by linarith
  set w : Plane := (2 / ‖y‖) • y with hw
  have hwn : ‖w‖ = 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
  refine ⟨w, hwn, ⟨⟨⟨fun t => (1 - (t : ℝ) + t * (2 / ‖y‖)) • y, by fun_prop⟩, by simp,
    by simp [hw]⟩, fun t => ?_⟩⟩
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hc : 0 ≤ 1 - (t : ℝ) + t * (2 / ‖y‖) := by
    have : 0 ≤ (t : ℝ) * (2 / ‖y‖) := mul_nonneg ht0 (by positivity)
    linarith
  have hn : ‖(1 - (t : ℝ) + t * (2 / ‖y‖)) • y‖ = (1 - t) * ‖y‖ + t * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc]
    field_simp
  change (1 - (t : ℝ) + t * (2 / ‖y‖)) • y ∈ entranceRing
  refine ⟨?_, ?_⟩ <;> rw [dist_zero_right, hn]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h2), mul_nonneg ht0 h0.le]

/-! ## Components in the annulus -/

/-- A component in the subspace `B` is the component in the plane. -/
private theorem image_connectedComponentIn {B : Set Plane} (S : Set Plane) (hS : S ⊆ B)
    (x : B) (hx : (x : Plane) ∈ S) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' S : Set B) x =
      connectedComponentIn S (x : Plane) := by
  apply Subset.antisymm
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn (show x ∈ Subtype.val ⁻¹' S from hx), rfl⟩ ?_
    exact image_subset_iff.2 (connectedComponentIn_subset _ _)
  · intro y hy
    have hsub : connectedComponentIn S (x : Plane) ⊆ B :=
      (connectedComponentIn_subset _ _).trans hS
    have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn S (x : Plane) : Set B) =
        connectedComponentIn S (x : Plane) := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn S (x : Plane) : Set B) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    refine ⟨⟨y, hsub hy⟩, ?_, rfl⟩
    exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
      (preimage_mono (connectedComponentIn_subset _ _)) hy

/-- Property (i) of a typical radius from the three events of the proof of Lemma 10.5. -/
private theorem entersDisk_of {g : Plane → ℝ} (hg : Continuous g) {δ ρ ζ : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) (Λ : Finset Plane)
    (hnet : ∀ x ∈ entranceRing, ∃ y ∈ Λ, JoinedIn (entranceRing ∩ Metric.closedBall x ρ) x y)
    (hmod : ∀ x ∈ entranceRing, ∀ y ∈ entranceRing, dist x y ≤ ρ → |g x - g y| ≤ δ / 2)
    (hdeep : ∀ (t : ℝ) (x : entranceRing),
      2 ≤ Metric.diam (connectedComponentIn {y : entranceRing | t < g y} x) →
      ∃ y ∈ connectedComponentIn {y : entranceRing | t < g y} x, t + δ < g y)
    (hthr : ∀ y ∈ Λ, 5 * ζ < |threshold entranceRing {y} (Metric.sphere 0 2) g|) :
    EntersDisk ζ g := by
  intro t ht x x' hx hgx hx' hmem
  have eA : {z : Plane | (2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4) ∧ t < g z} =
      entranceRing ∩ {z | t < g z} := by
    ext z; simp [entranceRing]
  rw [eA] at hmem ⊢
  set S := entranceRing ∩ {z | t < g z} with hS
  have hSA : S ⊆ entranceRing := inter_subset_left
  have hxA : x ∈ entranceRing := by simp [entranceRing, hx]; norm_num
  have hxS : x ∈ S := ⟨hxA, hgx⟩
  set K := connectedComponentIn S x with hK
  have hxK : x ∈ K := mem_connectedComponentIn hxS
  have hKS : K ⊆ S := connectedComponentIn_subset _ _
  set xs : entranceRing := ⟨x, hxA⟩ with hxs
  have eS : (Subtype.val ⁻¹' S : Set entranceRing) = {y : entranceRing | t < g y} := by
    ext z; simp [hS]
  have hKimg : Subtype.val '' connectedComponentIn {y : entranceRing | t < g y} xs = K := by
    rw [← eS]; exact image_connectedComponentIn S hSA xs hxS
  have hdiam : 2 ≤ Metric.diam (connectedComponentIn {y : entranceRing | t < g y} xs) := by
    rw [← isometry_subtype_coe.diam_image, hKimg]
    have hb : Bornology.IsBounded K :=
      isCompact_ring.isBounded.subset (hKS.trans hSA)
    refine le_trans ?_ (Metric.dist_le_diam_of_mem hb hmem hxK)
    have := norm_sub_norm_le x' x
    rw [dist_eq_norm]; linarith
  obtain ⟨z0s, hz0s, hz0⟩ := hdeep t xs hdiam
  have hz0K : (z0s : Plane) ∈ K := hKimg ▸ mem_image_of_mem _ hz0s
  set z0 : Plane := (z0s : Plane) with hz0def
  obtain ⟨y, hyΛ, hj⟩ := hnet z0 z0s.2
  have hsub : entranceRing ∩ Metric.closedBall z0 ρ ⊆ S := by
    rintro w ⟨hw, hwρ⟩
    refine ⟨hw, ?_⟩
    have := (abs_le.1 (hmod w hw z0 z0s.2 hwρ)).1
    change t < g w
    linarith
  have hyK : y ∈ K := by
    have h1 : JoinedIn S z0 y := hj.mono hsub
    have h2 : y ∈ connectedComponentIn S z0 := by
      obtain ⟨γ, hγ⟩ := h1
      refine (isPreconnected_range γ.continuous).subset_connectedComponentIn
        ⟨0, γ.source⟩ (range_subset_iff.2 hγ) ⟨1, γ.target⟩
    rwa [← connectedComponentIn_eq hz0K] at h2
  have hyS := hKS hyK
  have hyx : JoinedIn S y x := by
    have hy' : (⟨y, hyS.1⟩ : entranceRing) ∈
        connectedComponentIn {y : entranceRing | t < g y} xs := by
      rw [← hKimg] at hyK
      obtain ⟨w, hw, e⟩ := hyK
      rwa [show (⟨y, hyS.1⟩ : entranceRing) = w from Subtype.ext e.symm]
    have hO : IsOpen {y : entranceRing | t < g y} :=
      isOpen_lt continuous_const (hg.comp continuous_subtype_val)
    have hj' := (RegionSpaces.proof.1 entranceRing isRegion_ring).2 _ hO xs _ hy'
    have := (hj'.map continuous_subtype_val.continuousOn).mono hKimg.subset
    exact (this.mono hKS).symm
  have hgc : ContinuousOn g entranceRing := hg.continuousOn
  obtain ⟨w, hw, hyw⟩ := ring_joined_circle hyS.1
  have hex : ∃ a ∈ ({y} : Set Plane), ∃ b ∈ Metric.sphere (0 : Plane) 2,
      JoinedIn entranceRing a b :=
    ⟨y, rfl, w, mem_sphere_zero_iff_norm.2 hw, hyw⟩
  have hT := (Thresholds.proof Plane entranceRing {y} (Metric.sphere 0 2) g isCompact_ring hgc
    hex).1
  have h1 : t < threshold entranceRing {y} (Metric.sphere 0 2) g :=
    (hT t).2 ⟨y, rfl, x, mem_sphere_zero_iff_norm.2 hx, hyx⟩
  have h2 : 4 * ζ < threshold entranceRing {y} (Metric.sphere 0 2) g := by
    have h3 := hthr y hyΛ
    have h4 := (abs_le.1 ht).1
    rcases le_or_gt 0 (threshold entranceRing {y} (Metric.sphere 0 2) g) with h | h
    · rw [abs_of_nonneg h] at h3; linarith
    · rw [abs_of_neg h] at h3; linarith
  obtain ⟨a, ha, b, hb, hab⟩ := (hT _).1 h2
  obtain rfl : a = y := ha
  have h4t : t < 4 * ζ := by have := (abs_le.1 ht).2; linarith
  have hbK : b ∈ K := by
    have h5 : JoinedIn S a b := hab.mono fun v hv =>
      ⟨hv.1, show t < g v from h4t.trans hv.2⟩
    have h6 : b ∈ connectedComponentIn S a := by
      obtain ⟨γ, hγ⟩ := h5
      exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
        ⟨0, γ.source⟩ (range_subset_iff.2 hγ) ⟨1, γ.target⟩
    rwa [← connectedComponentIn_eq hyK] at h6
  exact ⟨b, hbK, mem_sphere_zero_iff_norm.1 hb, hab.target_mem.2⟩

/-! ## The function that is added -/

private theorem sobolevSq_const_mul (s a : ℝ) (F : Plane → ℝ) :
    sobolevSq s (fun x => a * F x) = ENNReal.ofReal (a ^ 2) * sobolevSq s F := by
  have h : ∀ ξ, 𝓕 (fun x => ((a * F x : ℝ) : ℂ)) ξ = (a : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
    intro ξ
    simp only [Real.fourier_eq]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast
    ring
  unfold sobolevSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [h, enorm_mul, mul_pow]
  have : ‖(a : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [this]
  ring

/-- A function that is constant and positive on the annulus, zero at the origin, and of norm at
most one. -/
private theorem exists_ring_function : ∃ (H : C(Plane, ℝ)) (h0 : ℝ), 0 < h0 ∧
    ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧ (∀ x ∈ entranceRing, H x = h0) ∧ H 0 = 0 ∧
    ∀ γ ∈ Icc (0 : ℝ) 1, homSobolevSq (1 + γ) H ≤ 1 := by
  let ζ₁ : ContDiffBump (0 : Plane) := ⟨4, 5, by norm_num, by norm_num⟩
  let ζ₀ : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set χ : Plane → ℝ := fun x => ζ₁ x - ζ₀ x with hχ
  have hs : ContDiff ℝ (⊤ : ℕ∞) χ := ζ₁.contDiff.sub ζ₀.contDiff
  have hc : HasCompactSupport χ := ζ₁.hasCompactSupport.sub ζ₀.hasCompactSupport
  set S := (sobolevSq 2 χ).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  set a : ℝ := (1 + S)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  refine ⟨⟨fun x => a * χ x, continuous_const.mul hs.continuous⟩, a, ha0, contDiff_const.mul hs,
    hc.mul_left, fun x hx => ?_, ?_, fun γ hγ => ?_⟩
  · have h1 : ζ₁ x = 1 := ζ₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]; exact hx.2)
    have h2 : ζ₀ x = 0 := ζ₀.zero_of_le_dist (by
      have := hx.1
      change (1 : ℝ) ≤ dist x 0
      linarith)
    change a * (ζ₁ x - ζ₀ x) = a
    rw [h1, h2, sub_zero, mul_one]
  · have h1 : ζ₁ 0 = 1 := ζ₁.one_of_mem_closedBall (by simp [ζ₁])
    have h2 : ζ₀ 0 = 1 := ζ₀.one_of_mem_closedBall (by simp [ζ₀])
    change a * (ζ₁ 0 - ζ₀ 0) = 0
    rw [h1, h2, sub_self, mul_zero]
  · change homSobolevSq (1 + γ) (fun x => a * χ x) ≤ 1
    refine (Decay.homSobolevSq_le_sobolevSq_two hγ.1 hγ.2 _).trans ?_
    rw [sobolevSq_const_mul, ← ENNReal.ofReal_toReal (Shift.sobolevSq_ne_top le_rfl hs hc), ← hS,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    calc a ^ 2 * S = S / (1 + S) ^ 2 := by rw [ha]; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)

/-! ## Probability -/

private theorem gaussian_le_volume (s : Set ℝ) : gaussianReal 0 1 s ≤ volume s := by
  rw [gaussianReal_apply 0 one_ne_zero]
  refine le_trans (lintegral_mono fun x => ?_) (setLIntegral_one s).le
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
  have h1 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    rw [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff, NNReal.coe_one]
    have := sq_nonneg (x - 0)
    linarith
  refine (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

private theorem continuous_threshold_path {y : Plane} (hy : y ∈ entranceRing) (e : ℝ) :
    Continuous fun f : C(Plane, ℝ) =>
      threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * f x := by
  obtain ⟨w, hw, hyw⟩ := ring_joined_circle hy
  have hex : ∃ a ∈ ({y} : Set Plane), ∃ b ∈ Metric.sphere (0 : Plane) 2,
      JoinedIn entranceRing a b :=
    ⟨y, rfl, w, mem_sphere_zero_iff_norm.2 hw, hyw⟩
  have hc : ∀ f : C(Plane, ℝ), ContinuousOn (fun x => e * f x) entranceRing := fun f =>
    (continuous_const.mul f.continuous).continuousOn
  refine continuous_iff_continuousAt.2 fun f0 => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (α := C(Plane, ℝ)) (x := 𝓝 f0)) entranceRing isCompact_ring
  have he : 0 < |e| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2 / (|e| + 1)) (by positivity)]
    with f hf
  have := (Thresholds.proof Plane entranceRing {y} (Metric.sphere 0 2) _ isCompact_ring (hc f)
    hex).2.2 (fun x => e * f0 x) (ε / 2) (hc f0) fun x hx => by
      have h1 := hf x hx
      rw [Real.dist_eq] at h1
      simp only [id_eq] at h1
      rw [← mul_sub, abs_mul, abs_sub_comm]
      calc |e| * |f0 x - f x| ≤ (|e| + 1) * (ε / 2 / (|e| + 1)) := by
            exact mul_le_mul (by linarith) h1.le (abs_nonneg _) he.le
        _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  linarith

/-- The set of the functions whose modulus of continuity on the annulus is small. -/
private def modSet (δ ρ : ℝ) : Set C(Plane, ℝ) :=
  {f | ∀ x ∈ entranceRing, ∀ y ∈ entranceRing, dist x y ≤ ρ → |f x - f y| ≤ δ / 2}

private theorem isClosed_modSet (δ ρ : ℝ) : IsClosed (modSet δ ρ) := by
  have e : modSet δ ρ = ⋂ x ∈ entranceRing, ⋂ y ∈ entranceRing, ⋂ (_ : dist x y ≤ ρ),
      {f : C(Plane, ℝ) | |f x - f y| ≤ δ / 2} := by
    ext f; simp [modSet]
  rw [e]
  exact isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const

private theorem exists_modSet (Q : Measure C(Plane, ℝ)) [IsFiniteMeasure Q] {δ p : ℝ}
    (hδ : 0 < δ) (hp : 0 < p) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, Q (modSet δ ρ)ᶜ ≤ ENNReal.ofReal p := by
  have hanti : Antitone fun n : ℕ => (modSet δ (1 / (n + 1)))ᶜ := by
    intro m n h
    refine compl_subset_compl.2 fun f hf x hx y hy hxy => hf x hx y hy (hxy.trans ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hinter : ⋂ n : ℕ, (modSet δ (1 / (n + 1)))ᶜ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun f hf => ?_
    have hu : UniformContinuousOn f entranceRing :=
      isCompact_ring.uniformContinuousOn_of_continuous f.continuous.continuousOn
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu (δ / 2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine mem_iInter.1 hf n fun x hx y hy hxy => ?_
    rw [← Real.dist_eq]
    exact h x hx y hy (hxy.trans hn.le)
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (fun n => (isClosed_modSet δ _).measurableSet.compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp))).exists
  refine ⟨1 / (n + 1), ⟨by positivity, ?_⟩, hn.le⟩
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-! ## One radius -/

/-- The entrance at one radius, proof of Lemma 10.5. -/
theorem exists_entrance_set {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) {p : ℝ} (hp : 0 < p) :
    ∃ ζ ∈ Ioo (0 : ℝ) (1 / 10), ∃ T : Set C(Plane, ℝ), MeasurableSet T ∧
      (∀ f g : C(Plane, ℝ), (∀ x ∈ entranceRing, f x = g x) → (f ∈ T ↔ g ∈ T)) ∧
      P {ω | ψ ω ∈ T} ≤ ENNReal.ofReal p ∧
      ∀ f ∉ T, EntersDisk ζ f ∧ EntersDisk ζ (-f) := by
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set Q : Measure C(Plane, ℝ) := P.map ψ with hQ
  have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hψm.aemeasurable).2 inferInstance
  -- the deep components
  obtain ⟨C, hC, hLE⟩ := LongExcursions.proof φ μ hφ hμ γ γ hγ.1 hγ.2 entranceRing
    isRegion_ring 2 1 two_pos
  set δ : ℝ := min (1 / 2) (p / (4 * C)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨T₀, hT₀m, hT₀inc, hT₀deep, hT₀p⟩ := hLE γ ⟨le_rfl, le_rfl⟩ δ
    ⟨hδ0, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hQT : Q T₀ ≤ ENNReal.ofReal (p / 4) := by
    rw [hQ, Measure.map_apply hψm hT₀m]
    refine (hT₀p Ω P ψ hψ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_one]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp
  -- the modulus and the net
  obtain ⟨ρ, hρ, hQM⟩ := exists_modSet Q hδ0 (show 0 < p / 4 by positivity)
  obtain ⟨C', -, hnets⟩ := PathNets.proof entranceRing isRegion_ring
  obtain ⟨Λ, hΛ, -, hnet⟩ := hnets ρ hρ
  -- the density of the thresholds
  obtain ⟨H, h0, hh0, hHs, hHc, hHring, hH0, hHn⟩ := exists_ring_function
  set b : ℝ := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  obtain ⟨c, hc, hIC⟩ := IndependentCoordinates.proof φ μ hφ hμ b hb0
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨ν, hν, -, hlaw⟩ := hIC γ hγb 1 1 (fun _ => H) le_rfl (fun _ => hHs) (fun _ => hHc)
    (fun _ => hHn γ ⟨hγ.1.le, hγ.2.le⟩) fun z => by
      refine (ncard_le_ncard (subset_univ _) finite_univ).trans ?_
      simp
  set π : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 => gaussianReal 0 1 with hπ
  set Φ : C(Plane, ℝ) × (Fin 1 → ℝ) → C(Plane, ℝ) := fun q => q.1 + (c * q.2 0) • H with hΦ
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    change Measurable fun q : C(Plane, ℝ) × (Fin 1 → ℝ) => q.1 x + c * q.2 0 * H x
    have h1 : Measurable fun q : C(Plane, ℝ) × (Fin 1 → ℝ) => q.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    exact ((continuous_eval_const x).measurable.comp measurable_fst).add
      ((h1.const_mul c).mul_const (H x))
  have hQlaw : Q = (ν.prod π).map Φ := by
    rw [hQ, hlaw Ω P ψ hψ]
    congr 1
    funext q
    ext x
    simp [hΦ, hH0]
    ring
  set ζ : ℝ := min (1 / 20) (p * (c * h0) / (80 * (Λ.card + 1))) with hζdef
  have hζ0 : 0 < ζ := lt_min (by norm_num) (by positivity)
  set bad : Plane → ℝ → Set C(Plane, ℝ) := fun y e =>
    {f | |threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * f x| ≤ 5 * ζ} with hbad
  have hbadm : ∀ y ∈ Λ, ∀ e : ℝ, MeasurableSet (bad y e) := fun y hy e =>
    (isClosed_le (continuous_threshold_path (hΛ (by exact_mod_cast hy)) e).abs
      continuous_const).measurableSet
  have hQbad : ∀ y ∈ Λ, ∀ e : ℝ, e ^ 2 = 1 →
      Q (bad y e) ≤ ENNReal.ofReal (10 * ζ / (c * h0)) := by
    intro y hy e he
    have hyA : y ∈ entranceRing := hΛ (by exact_mod_cast hy)
    obtain ⟨w, hw, hyw⟩ := ring_joined_circle hyA
    have hex : ∃ a ∈ ({y} : Set Plane), ∃ b ∈ Metric.sphere (0 : Plane) 2,
        JoinedIn entranceRing a b := ⟨y, rfl, w, mem_sphere_zero_iff_norm.2 hw, hyw⟩
    rw [hQlaw, Measure.map_apply hΦm (hbadm y hy e), Measure.prod_apply (hΦm (hbadm y hy e))]
    refine le_trans (lintegral_mono fun g => ?_)
      (lintegral_const (ENNReal.ofReal (10 * ζ / (c * h0)))
        |>.trans (by rw [measure_univ, mul_one])).le
    set T := threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * g x with hT
    set a : ℝ := e * (c * h0) with ha
    have hshift : ∀ t : Fin 1 → ℝ,
        (threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * Φ (g, t) x) =
          T + a * t 0 := by
      intro t
      have h1 := (Thresholds.proof Plane entranceRing {y} (Metric.sphere 0 2)
        (fun x => e * g x) isCompact_ring
        (continuous_const.mul g.continuous).continuousOn hex).2.1 (a * t 0)
      rw [← h1]
      unfold threshold thresholdValues
      congr 1
      ext m
      refine exists_congr fun cc => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun hcc => ?_
      have : (fun s => e * Φ (g, t) (cc s)) = fun s => e * g (cc s) + a * t 0 := by
        funext s
        change e * (g (cc s) + c * t 0 * H (cc s)) = _
        rw [hHring _ (hcc s), ha]; ring
      rw [this]
    have hch : 0 < c * h0 := by positivity
    have hsub : Prod.mk g ⁻¹' (Φ ⁻¹' bad y e) ⊆
        (fun t : Fin 1 → ℝ => t 0) ⁻¹' Metric.closedBall (-(e * T) / (c * h0))
          (5 * ζ / (c * h0)) := by
      intro t ht
      have h1 : |T + a * t 0| ≤ 5 * ζ := by
        rw [← hshift t]; exact ht
      have h2 : T + a * t 0 = e * (c * h0 * (t 0 - -(e * T) / (c * h0))) := by
        have : c * h0 * (t 0 - -(e * T) / (c * h0)) = c * h0 * t 0 + e * T := by
          field_simp
          ring
        rw [this, ha]
        linear_combination (-T) * he
      have h3 : |e| = 1 := by
        have := (sq_eq_sq₀ (abs_nonneg e) zero_le_one).1 (by rw [sq_abs, one_pow, he])
        exact this
      rw [h2, abs_mul, h3, one_mul, abs_mul, abs_of_pos hch] at h1
      rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ hch, mul_comm]
      exact h1
    refine (measure_mono hsub).trans ?_
    rw [(measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    refine (gaussian_le_volume _).trans ?_
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  set U : Set C(Plane, ℝ) := ⋃ y ∈ Λ, bad y 1 ∪ bad y (-1) with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun y hy =>
    (hbadm y hy 1).union (hbadm y hy (-1))
  have hQU : Q U ≤ ENNReal.ofReal (p / 4) := by
    have h1 : ∀ y ∈ Λ, Q (bad y 1 ∪ bad y (-1)) ≤ ENNReal.ofReal (20 * ζ / (c * h0)) := by
      intro y hy
      refine (measure_union_le _ _).trans ((add_le_add (hQbad y hy 1 (by norm_num))
        (hQbad y hy (-1) (by norm_num))).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ζ * (80 * (Λ.card + 1)) ≤ p * (c * h0) := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have hch : 0 < c * h0 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hch]
    nlinarith [hζ0]
  refine ⟨ζ, ⟨hζ0, (min_le_left _ _).trans_lt (by norm_num)⟩, T₀ ∪ (modSet δ ρ)ᶜ ∪ U,
    (hT₀m.union (isClosed_modSet δ ρ).measurableSet.compl).union hUm, ?_, ?_, ?_⟩
  · intro f g hfg
    have h1 : f ∈ T₀ ↔ g ∈ T₀ := by
      have hz : (EuclideanSpace.single 0 3 : Plane) ∈ entranceRing := by
        constructor <;> rw [dist_zero_right, PiLp.norm_single] <;> norm_num
      exact iff_of_eq (hT₀inc (EuclideanSpace.single 0 3) f g fun x hx => by
        rw [hfg x hx, hfg _ hz])
    have h2 : f ∈ modSet δ ρ ↔ g ∈ modSet δ ρ := by
      refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
      rw [hfg x hx, hfg y hy]
    have h3 : ∀ y e, f ∈ bad y e ↔ g ∈ bad y e := by
      intro y e
      have : (threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * f x) =
          threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * g x := by
        unfold threshold thresholdValues
        congr 1
        ext m
        refine exists_congr fun cc => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun hcc => ?_
        have : (fun s => e * f (cc s)) = fun s => e * g (cc s) :=
          funext fun s => by rw [hfg _ (hcc s)]
        rw [this]
      change |_| ≤ _ ↔ |_| ≤ _
      rw [this]
    simp only [hU, mem_union, mem_compl_iff, mem_iUnion, h1, h2, h3]
  · have h1 : P {ω | ψ ω ∈ T₀ ∪ (modSet δ ρ)ᶜ ∪ U} = Q (T₀ ∪ (modSet δ ρ)ᶜ ∪ U) := by
      rw [hQ, Measure.map_apply hψm
        ((hT₀m.union (isClosed_modSet δ ρ).measurableSet.compl).union hUm)]
      rfl
    rw [h1]
    refine (measure_union_le _ _).trans (le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_)
    refine (add_le_add (add_le_add hQT hQM) hQU).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro f hf
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hf
    obtain ⟨⟨hfT, hfM⟩, hfU⟩ := hf
    have hdeep := hT₀deep f hfT
    have hthr : ∀ y ∈ Λ, ∀ e : ℝ, e = 1 ∨ e = -1 →
        5 * ζ < |threshold entranceRing {y} (Metric.sphere 0 2) fun x => e * f x| := by
      intro y hy e he
      refine lt_of_not_ge fun h => hfU (mem_biUnion hy ?_)
      rcases he with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    constructor
    · refine entersDisk_of f.continuous hδ0 hζ0 Λ hnet hfM (fun t x hx => ?_)
        (fun y hy => by simpa using hthr y hy 1 (Or.inl rfl))
      obtain ⟨y, hy, hyd⟩ := (hdeep t x).1 hx
      refine ⟨y, hy, ?_⟩
      have h1 := connectedComponentIn_subset _ _ hy
      change t < f y at h1
      rw [abs_of_pos (by linarith)] at hyd
      linarith
    · have hg : Continuous fun x => -f x := f.continuous.neg
      refine entersDisk_of hg hδ0 hζ0 Λ hnet (fun x hx y hy hxy => ?_) (fun t x hx => ?_)
        (fun y hy => by simpa using hthr y hy (-1) (Or.inr rfl))
      · rw [neg_sub_neg, abs_sub_comm]; exact hfM x hx y hy hxy
      · have e : {y : entranceRing | t < -f y} = {y : entranceRing | f y < -t} := by
          ext y; exact lt_neg
        rw [e] at hx ⊢
        obtain ⟨y, hy, hyd⟩ := (hdeep (-t) x).2 hx
        refine ⟨y, hy, ?_⟩
        have h1 := connectedComponentIn_subset _ _ hy
        change f y < -t at h1
        rw [abs_of_neg (by linarith)] at hyd
        linarith

end PlanarASD.Sites
