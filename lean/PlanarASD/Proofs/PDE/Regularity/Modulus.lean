module

public import PlanarASD.Statements.Background.PDE.Regularity
public import PlanarASD.Proofs.PDE.Regularity.Circles
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Proof of `InteriorModulus.Stmt`, a modulus of continuity for weak solutions which does not
depend on `ν` and `ψ` (§9.2, proof of Proposition 9.2), by the argument of Lebesgue and Courant.
On almost every circle of the disk of radius `a` the oscillation of a smooth approximation is at
most the integral of its gradient; the maximum principle moves this bound inside, and the integral
in the radius against `dρ / ρ` gives the logarithm. The constant is `2 π`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace Real

namespace PlanarASD.Regularity

/-- If the approximations have oscillation at most `L` on the circle of radius `ρ` infinitely
often, then the essential oscillation of the solution in the disk is at most `L`. -/
private theorem exists_Icc_of_circle {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ν : ℝ} (hν : 0 < ν) {ψ u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (heq : ∀ w r, IsH10 U w r → ∫ y in U, ⟪flux ν ψ p y, r y⟫ = 0)
    {x : Plane} {a : ℝ} (hxa : Metric.closedBall x a ⊆ U) {f : ℕ → Plane → ℝ}
    (hf : ∀ n, IsTest U (f n))
    (hfu : Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hae : ∀ᵐ y ∂volume.restrict (Metric.ball x a), Tendsto (fun n => f n y) atTop (𝓝 (u y)))
    {ρ L : ℝ} (hρ : 0 < ρ) (hρa : ρ < a)
    (hfreq : ∃ᶠ n in atTop, ∀ y ∈ Metric.sphere x ρ, ∀ y' ∈ Metric.sphere x ρ,
      |f n y - f n y'| ≤ L) :
    ∃ m M : ℝ, M - m ≤ L ∧ ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ∈ Icc m M := by
  obtain ⟨φ, hφ, hφL⟩ := extraction_of_frequently_atTop hfreq
  have hφt := hφ.tendsto_atTop
  have hne : (Metric.sphere x ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
  have hcpt : IsCompact (Metric.sphere x ρ) := isCompact_sphere x ρ
  choose z hz hzmax using fun k => hcpt.exists_isMaxOn hne
    (hf (φ k)).contDiff.continuous.continuousOn
  choose z' hz' hzmin using fun k => hcpt.exists_isMinOn hne
    (hf (φ k)).contDiff.continuous.continuousOn
  set Mk : ℕ → ℝ := fun k => f (φ k) (z k) with hMk
  set mk : ℕ → ℝ := fun k => f (φ k) (z' k) with hmk
  have hosc : ∀ k, Mk k - mk k ≤ L := fun k =>
    (le_abs_self _).trans (hφL k _ (hz k) _ (hz' k))
  have hle : ∀ k, mk k ≤ Mk k := fun k => hzmax k (hz' k)
  have hAU : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  have hum : AEMeasurable u (volume.restrict (Metric.ball x a)) :=
    (hu.memLp.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hAU le_rfl)).aemeasurable
  -- the subsolutions `u` and `-u`
  have hsub : ∀ w r, IsH10 U w r → 0 ≤ᵐ[volume.restrict U] w →
      ∫ y in U, ⟪flux ν ψ p y, r y⟫ ≤ 0 := fun w r h _ => (heq w r h).le
  have hflux : ∀ y, flux ν ψ (-p) y = -flux ν ψ p y := by
    intro y
    have hrot : rot (-p y) = -rot (p y) := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [rot]
    simp only [flux, Pi.neg_apply, hrot, smul_neg, neg_add]
  have hsub' : ∀ w r, IsH10 U w r → 0 ≤ᵐ[volume.restrict U] w →
      ∫ y in U, ⟪flux ν ψ (-p) y, r y⟫ ≤ 0 := fun w r h _ => by
    simp only [hflux, inner_neg_left, integral_neg, heq w r h, neg_zero, le_refl]
  -- the upper bound
  have hup : ∀ c : ℝ, (∃ᶠ k in atTop, Mk k < c) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ c := by
    intro c hc
    have key : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
        u y ≤ c + 1 / ((j : ℝ) + 1) := by
      intro j
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨K, hK, hK0⟩ := exists_null_level hum (lt_add_of_pos_right c hj)
      have h := ae_le_of_circle hU hb hν hu hsub hxa (f := fun k => f (φ k)) (fun k => hf (φ k))
        (hfu.comp hφt) (hfp.comp hφt) (hae.mono fun y hy => hy.comp hφt) hρa hK0
        (hc.mono fun k hk y hy => (hzmax k hy).trans_lt (hk.trans hK.1))
      exact h.mono fun y hy => hy.trans hK.2.le
    filter_upwards [ae_all_iff.mpr key] with y hy
    refine ge_of_tendsto' (x := atTop) (f := fun j : ℕ => c + 1 / ((j : ℝ) + 1)) ?_ hy
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
  -- the lower bound
  have hlow : ∀ c : ℝ, (∃ᶠ k in atTop, c < mk k) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), c ≤ u y := by
    intro c hc
    have key : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
        c - 1 / ((j : ℝ) + 1) ≤ u y := by
      intro j
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨K, hK, hK0⟩ := exists_null_level hum.neg
        (lt_add_of_pos_right (-c) hj)
      have hntest : ∀ k, IsTest U (fun y => -f (φ k) y) := fun k =>
        ⟨(hf (φ k)).contDiff.neg, (hf (φ k)).compact.neg,
          (tsupport_neg (f (φ k))).le.trans (hf (φ k)).support⟩
      have hgrad : ∀ k y, ∇ (fun y => -f (φ k) y) y = -∇ (f (φ k)) y := by
        intro k y
        simp only [gradient, fderiv_fun_neg, map_neg]
      have h := ae_le_of_circle hU hb hν (u := -u) (p := -p) hu.neg hsub' hxa
        (f := fun k y => -f (φ k) y) hntest
        ((hfu.comp hφt).congr fun k => by
          rw [Function.comp_apply, ← eLpNorm_neg]
          refine congrArg (eLpNorm · 2 _) (funext fun y => ?_)
          simp only [Pi.neg_apply]
          ring)
        ((hfp.comp hφt).congr fun k => by
          rw [Function.comp_apply, ← eLpNorm_neg]
          refine congrArg (eLpNorm · 2 _) (funext fun y => ?_)
          simp only [Pi.neg_apply, hgrad]
          abel)
        (hae.mono fun y hy => (hy.comp hφt).neg) hρa hK0
        (hc.mono fun k hk y hy => by
          have h1 : mk k ≤ f (φ k) y := hzmin k hy
          linarith [hK.1])
      refine h.mono fun y hy => ?_
      simp only [Pi.neg_apply] at hy
      linarith [hK.2]
    filter_upwards [ae_all_iff.mpr key] with y hy
    refine le_of_tendsto' (x := atTop) (f := fun j : ℕ => c - 1 / ((j : ℝ) + 1)) ?_ hy
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub c
  -- the boundary values are bounded
  have hμ : (ae (volume.restrict (Metric.ball x ρ))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume x hρ).ne'
  have hbdd1 : ∃ N : ℕ, ∀ᶠ k in atTop, Mk k ≤ N + L := by
    by_contra h
    push Not at h
    have : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), ∀ N : ℕ, (N : ℝ) ≤ u y :=
      ae_all_iff.mpr fun N => hlow N ((h N).mono fun k hk => by linarith [hosc k])
    obtain ⟨y, hy⟩ := this.exists
    obtain ⟨N, hN⟩ := exists_nat_gt (u y)
    exact absurd (hy N) (not_le.mpr hN)
  have hbdd2 : ∃ N : ℕ, ∀ᶠ k in atTop, -(N : ℝ) - L ≤ mk k := by
    by_contra h
    push Not at h
    have : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), ∀ N : ℕ, u y ≤ -(N : ℝ) :=
      ae_all_iff.mpr fun N => hup _ ((h N).mono fun k hk => by linarith [hosc k])
    obtain ⟨y, hy⟩ := this.exists
    obtain ⟨N, hN⟩ := exists_nat_gt (-u y)
    exact absurd (hy N) (not_le.mpr (by linarith))
  obtain ⟨N, hN⟩ := hbdd1
  obtain ⟨N', hN'⟩ := hbdd2
  have hmem : ∀ᶠ k in atTop, Mk k ∈ Icc (-(N' : ℝ) - L) (N + L) := by
    filter_upwards [hN, hN'] with k h1 h2
    exact ⟨h2.trans (hle k), h1⟩
  obtain ⟨b, -, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  have hfr : ∀ s : Set ℝ, s ∈ 𝓝 b → ∃ᶠ k in atTop, Mk k ∈ s := fun s hs =>
    hχ.tendsto_atTop.frequently (hlim.eventually_mem hs).frequently
  refine ⟨b - L, b, by linarith, ?_⟩
  have h1 : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
      u y ≤ b + 1 / ((j : ℝ) + 1) := fun j =>
    hup _ (hfr _ (Iio_mem_nhds (lt_add_of_pos_right b (by positivity))))
  have h2 : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
      b - L - 1 / ((j : ℝ) + 1) ≤ u y := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    refine hlow _ ((hfr _ (Ioi_mem_nhds (sub_lt_self b hj))).mono fun k hk => ?_)
    have := hosc k
    have hk' : b - 1 / ((j : ℝ) + 1) < Mk k := hk
    linarith
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with y hy1 hy2
  constructor
  · refine le_of_tendsto' (x := atTop) (f := fun j : ℕ => b - L - 1 / ((j : ℝ) + 1)) ?_ hy2
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (b - L)
  · refine ge_of_tendsto' (x := atTop) (f := fun j : ℕ => b + 1 / ((j : ℝ) + 1)) ?_ hy1
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add b

/-- The essential oscillation of a solution in the disk of radius `s` inside the disk of radius
`a` decays like `1 / log (a / s)`. -/
private theorem exists_osc_bound {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ν : ℝ} (hν : 0 < ν) {ψ u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (heq : ∀ w r, IsH10 U w r → ∫ y in U, ⟪flux ν ψ p y, r y⟫ = 0)
    {x : Plane} {a s : ℝ} (hxa : Metric.closedBall x a ⊆ U) (hs : 0 < s) (hsa : s < a) :
    ∃ m M : ℝ, (∀ᵐ y ∂volume.restrict (Metric.ball x s), u y ∈ Icc m M) ∧
      (M - m) ^ 2 * Real.log (a / s) ≤ 2 * π * ∫ y in Metric.ball x a, ‖p y‖ ^ 2 := by
  have ha : 0 < a := hs.trans hsa
  have hAU : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  set μ := volume.restrict (Metric.ball x a) with hμ
  have hμU : μ ≤ volume.restrict U := Measure.restrict_mono hAU le_rfl
  obtain ⟨f₀, hf₀, hfu₀, hfp₀⟩ := exists_approx hU hu hxa
  have hum : AEStronglyMeasurable u μ := hu.memLp.aestronglyMeasurable.mono_measure hμU
  have hpm : AEStronglyMeasurable p μ := hu.gradMemLp.aestronglyMeasurable.mono_measure hμU
  have htm : TendstoInMeasure μ f₀ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfu₀
  obtain ⟨σ, hσ, hae⟩ := htm.exists_seq_tendsto_ae
  set f : ℕ → Plane → ℝ := fun n => f₀ (σ n) with hfdef
  have hf : ∀ n, IsTest U (f n) := fun n => hf₀ (σ n)
  have hfu : Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2 μ) atTop (𝓝 0) :=
    hfu₀.comp hσ.tendsto_atTop
  have hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2 μ) atTop (𝓝 0) :=
    hfp₀.comp hσ.tendsto_atTop
  have hgc : ∀ n, Continuous (∇ (f n)) := fun n =>
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      ((hf n).contDiff.continuous_fderiv (by simp))
  -- the Dirichlet integrals on the circles
  set g : ℕ → Plane → ℝ≥0∞ := fun n y => ‖∇ (f n) y‖ₑ ^ 2 with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (hgc n).enorm.measurable.pow_const 2
  set Φ : ℕ → ℝ → ℝ≥0∞ := fun n ρ => ENNReal.ofReal (2 * π) *
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * g n (x + ρ • angle θ) with hΦ
  have hcm : ∀ n, Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g n (x + q.1 • angle q.2) :=
    fun n => measurable_fst.ennreal_ofReal.mul ((hgm n).comp (measurable_const.add
      (measurable_fst.smul (continuous_angle.measurable.comp measurable_snd))))
  have hΦm : ∀ n, Measurable (Φ n) := fun n =>
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) (hcm n)).const_mul _
  set Φs : ℝ → ℝ≥0∞ := fun ρ => liminf (fun n => Φ n ρ) atTop with hΦs
  -- Fatou's lemma
  have hFatou : ∫⁻ ρ in Ioo 0 a, Φs ρ ≤ ENNReal.ofReal (2 * π) * eLpNorm p 2 μ ^ 2 := by
    refine (lintegral_liminf_le hΦm).trans ?_
    have hub : Tendsto (fun n => ENNReal.ofReal (2 * π) *
        (eLpNorm (fun y => ∇ (f n) y - p y) 2 μ + eLpNorm p 2 μ) ^ 2) atTop
        (𝓝 (ENNReal.ofReal (2 * π) * eLpNorm p 2 μ ^ 2)) := by
      have h1 := hfp.add (tendsto_const_nhds (x := eLpNorm p 2 μ))
      rw [zero_add] at h1
      exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).tendsto _ |>.comp h1)
        (Or.inr ENNReal.ofReal_ne_top)
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq hub.liminf_eq
    have hΦn : ∫⁻ ρ in Ioo 0 a, Φ n ρ ≤
        ENNReal.ofReal (2 * π) * ∫⁻ y, g n y ∂μ := by
      rw [hΦ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_circles_le (hgm n) x a) _
    refine hΦn.trans (mul_le_mul_right ?_ _)
    rw [hg, ← sq_eLpNorm_two (hgc n).aestronglyMeasurable]
    refine pow_le_pow_left₀ zero_le ?_ 2
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 μ) ?_))
      (eLpNorm_add_le (f := fun y => ∇ (f n) y - p y) (g := p) one_le_two)
    funext y
    rw [Pi.add_apply, sub_add_cancel]
  have hpfin : eLpNorm p 2 μ ≠ ∞ :=
    ((eLpNorm_mono_measure p hμU).trans_lt hu.gradMemLp).ne
  have hfin : ∫⁻ ρ in Ioo 0 a, Φs ρ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hpfin)) hFatou
  -- one circle with a small Dirichlet integral bounds the oscillation inside
  have hB : ∀ ρ L : ℝ, 0 < ρ → ρ < a → 0 ≤ L →
      ENNReal.ofReal ρ * Φs ρ < ENNReal.ofReal (L ^ 2) →
      ∃ m M : ℝ, M - m ≤ L ∧ ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ∈ Icc m M := by
    intro ρ L hρ hρa hL h
    have hρ0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
    have h' : Φs ρ < ENNReal.ofReal (L ^ 2) / ENNReal.ofReal ρ := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hρ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h
    refine exists_Icc_of_circle hU hb hν hu heq hxa hf hfu hfp hae hρ hρa ?_
    refine (frequently_lt_of_liminf_lt (h := h')).mono fun n hn y hy y' hy' => ?_
    have hn' : ENNReal.ofReal ρ * Φ n ρ < ENNReal.ofReal (L ^ 2) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hρ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hn
      exact hn
    have hosc := abs_sub_le_of_mem_sphere ((hf n).contDiff.of_le (by exact_mod_cast le_top))
      hρ.le hy hy'
    have hm : Measurable fun θ => ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ :=
      (((hgc n).comp (continuous_const.add (continuous_angle.const_smul ρ))).enorm.measurable
        ).const_mul _
    have hCS := sq_lintegral_angle_le hm.aemeasurable
    have e : ENNReal.ofReal (2 * π) *
        ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ) ^ 2 =
        ENNReal.ofReal ρ * Φ n ρ := by
      have e1 : ∀ θ, (ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ) ^ 2 =
          ENNReal.ofReal ρ * (ENNReal.ofReal ρ * g n (x + ρ • angle θ)) := fun θ => by
        simp only [hg]
        ring
      simp only [e1, hΦ]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring
    have hlt : (ENNReal.ofReal |f n y - f n y'|) ^ 2 < ENNReal.ofReal L ^ 2 := by
      rw [← ENNReal.ofReal_pow hL]
      exact ((pow_le_pow_left₀ zero_le hosc 2).trans (hCS.trans_eq e)).trans_lt hn'
    have : ENNReal.ofReal |f n y - f n y'| < ENNReal.ofReal L := by
      by_contra h
      exact absurd (pow_le_pow_left₀ zero_le (not_lt.mp h) 2) (not_le.mpr hlt)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp this).le
  have hμs : (volume.restrict (Metric.ball x s)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume x hs).ne'
  have : (ae (volume.restrict (Metric.ball x s))).NeBot := ae_neBot.mpr hμs
  -- the solution is bounded in the small disk
  obtain ⟨m₀, M₀, h₀⟩ : ∃ m M : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x s), u y ∈ Icc m M := by
    obtain ⟨ρ, hρ, hρfin⟩ : ∃ ρ ∈ Ioo s a, Φs ρ ≠ ∞ := by
      by_contra h
      push Not at h
      refine hfin (top_unique (le_trans ?_ (lintegral_mono_set
        (Ioo_subset_Ioo_left hs.le : Ioo s a ⊆ Ioo 0 a))))
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => ∞) h, setLIntegral_const,
        Real.volume_Ioo, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsa)).ne']
    have hρ0 : 0 < ρ := hs.trans hρ.1
    set L : ℝ := Real.sqrt (ρ * (Φs ρ).toReal + 1) with hL
    have hL2 : L ^ 2 = ρ * (Φs ρ).toReal + 1 :=
      Real.sq_sqrt (by have := ENNReal.toReal_nonneg (a := Φs ρ); positivity)
    have hlt : ENNReal.ofReal ρ * Φs ρ < ENNReal.ofReal (L ^ 2) := by
      have e : ENNReal.ofReal ρ * Φs ρ = ENNReal.ofReal (ρ * (Φs ρ).toReal) := by
        rw [ENNReal.ofReal_mul hρ0.le, ENNReal.ofReal_toReal hρfin]
      rw [e, hL2, ENNReal.ofReal_lt_ofReal_iff (by
        have := ENNReal.toReal_nonneg (a := Φs ρ); positivity)]
      exact lt_add_one _
    obtain ⟨m, M, -, h⟩ := hB ρ L hρ0 hρ.2 (Real.sqrt_nonneg _) hlt
    exact ⟨m, M, ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ.1.le) h⟩
  -- the essential supremum and infimum
  set M := essSup u (volume.restrict (Metric.ball x s)) with hM
  set m := essInf u (volume.restrict (Metric.ball x s)) with hm
  have hbu : IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Metric.ball x s))) u :=
    ⟨M₀, h₀.mono fun y hy => hy.2⟩
  have hbl : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Metric.ball x s))) u :=
    ⟨m₀, h₀.mono fun y hy => hy.1⟩
  have hmem : ∀ᵐ y ∂volume.restrict (Metric.ball x s), u y ∈ Icc m M := by
    filter_upwards [ae_essInf_le hbl, ae_le_essSup hbu] with y h1 h2
    exact ⟨h1, h2⟩
  have hD : 0 ≤ M - m := by
    obtain ⟨y, hy⟩ := hmem.exists
    exact sub_nonneg.mpr (hy.1.trans hy.2)
  set D := M - m with hDdef
  have hcirc : ∀ ρ ∈ Ioo s a, ENNReal.ofReal (D ^ 2 / ρ) ≤ Φs ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hs.trans hρ.1
    have key : ENNReal.ofReal (D ^ 2) ≤ ENNReal.ofReal ρ * Φs ρ := by
      by_contra hcon
      rw [not_le] at hcon
      have htop : ENNReal.ofReal ρ * Φs ρ ≠ ∞ := hcon.ne_top
      set t := (ENNReal.ofReal ρ * Φs ρ).toReal with ht
      have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
      have htD : t < D ^ 2 := by
        have h := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hcon
        rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h
      have hsqrt : Real.sqrt t < D := (Real.sqrt_lt' (by
        rcases hD.lt_or_eq with h | h
        · exact h
        · rw [← h] at htD; nlinarith)).mpr htD
      set L := (Real.sqrt t + D) / 2 with hL
      have hL0 : 0 ≤ L := by positivity
      have hLD : L < D := by rw [hL]; linarith
      have htL : t < L ^ 2 := by
        have h1 : Real.sqrt t < L := by rw [hL]; linarith
        have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg t) two_ne_zero
        rwa [Real.sq_sqrt ht0] at h2
      have hlt : ENNReal.ofReal ρ * Φs ρ < ENNReal.ofReal (L ^ 2) := by
        rw [← ENNReal.ofReal_toReal htop, ← ht]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt htL)).mpr htL
      obtain ⟨m', M', hmM, h⟩ := hB ρ L hρ0 hρ.2 hL0 hlt
      have h' := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ.1.le) h
      have h1 : M ≤ M' := essSup_le_of_ae_le M' (h'.mono fun y hy => hy.2)
        hbl.isCoboundedUnder_le
      have h2 : m' ≤ m := le_essInf_of_ae_le m' (h'.mono fun y hy => hy.1)
        hbu.isCoboundedUnder_ge
      exact absurd (lt_of_le_of_lt (show D ≤ L by linarith) hLD) (lt_irrefl _)
    rw [ENNReal.ofReal_div_of_pos hρ0]
    exact ENNReal.div_le_of_le_mul' key
  -- integrate in the radius
  have hint : ∫⁻ ρ in Ioo s a, ENNReal.ofReal (D ^ 2 / ρ) =
      ENNReal.ofReal (D ^ 2 * Real.log (a / s)) := by
    have hcont : ContinuousOn (fun ρ : ℝ => D ^ 2 / ρ) (Icc s a) :=
      continuousOn_const.div continuousOn_id fun ρ hρ => (hs.trans_le hρ.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ =>
        div_nonneg (sq_nonneg _) (hs.trans hρ.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsa.le]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs ha]
    rw [div_eq_mul_inv a s]
  have hfinal : ENNReal.ofReal (D ^ 2 * Real.log (a / s)) ≤
      ENNReal.ofReal (2 * π) * eLpNorm p 2 μ ^ 2 := by
    rw [← hint]
    exact (setLIntegral_mono' measurableSet_Ioo hcirc).trans
      ((lintegral_mono_set (Ioo_subset_Ioo_left hs.le)).trans hFatou)
  have hp2 : eLpNorm p 2 μ ^ 2 = ENNReal.ofReal (∫ y, ‖p y‖ ^ 2 ∂μ) :=
    sq_eLpNorm_two_eq_ofReal hpfin.lt_top
  refine ⟨m, M, hmem, ?_⟩
  rw [← hDdef]
  rw [hp2, ← ENNReal.ofReal_mul (by positivity)] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg _))).mp hfinal

end PlanarASD.Regularity

namespace PlanarASD

open PlanarASD.Regularity

/-- Interior continuity with a modulus that does not depend on `ν` and `ψ`. -/
theorem InteriorModulus.proof : InteriorModulus.Stmt := by
  refine ⟨2 * π, by positivity, fun U hU hb ν ψ u p hν _ hsol => ?_⟩
  have hu : IsH1 U u p := hsol.toIsH1
  have heq : ∀ w r, IsH10 U w r → ∫ y in U, ⟪flux ν ψ p y, r y⟫ = 0 := fun w r h => by
    simpa using hsol.eqn w r h
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hui : Integrable u (volume.restrict U) := hu.memLp.integrable one_le_two
  have hp2 : Integrable (fun y => ‖p y‖ ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hu.gradMemLp.aestronglyMeasurable).mp hu.gradMemLp
  set E := ∫ y in U, ‖p y‖ ^ 2 with hE
  have hE0 : 0 ≤ E := integral_nonneg fun y => sq_nonneg _
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set av : Plane → ℕ → ℝ := fun y n => ⨍ z in Metric.closedBall y (δ n), u z with hav
  set v : Plane → ℝ := fun y => limUnder atTop (av y) with hv
  -- the oscillation bound, with the energy of `U`
  have hosc : ∀ (x : Plane) (a s : ℝ), Metric.closedBall x a ⊆ U → 0 < s → s < a →
      ∃ m M : ℝ, (∀ y ∈ Metric.ball x s, ∀ᶠ n in atTop, av y n ∈ Icc m M) ∧
        (M - m) ^ 2 * Real.log (a / s) ≤ 2 * π * E := by
    intro x a s hxa hs hsa
    obtain ⟨m, M, hmem, hbound⟩ := exists_osc_bound hU hb hν hu heq hxa hs hsa
    have hAU : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
    refine ⟨m, M, fun y hy => ?_, hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    swap
    · exact setIntegral_mono_set hp2 (Eventually.of_forall fun z => sq_nonneg _)
        (Eventually.of_forall hAU)
    have hr : 0 < s - dist y x := sub_pos.mpr hy
    filter_upwards [hδt.eventually_lt_const hr] with n hn
    have hsub : Metric.closedBall y (δ n) ⊆ Metric.ball x s :=
      Metric.closedBall_subset_ball' (by linarith)
    have hsubU : Metric.closedBall y (δ n) ⊆ U :=
      hsub.trans ((Metric.ball_subset_ball hsa.le).trans hAU)
    exact (convex_Icc m M).set_average_mem isClosed_Icc
      (Metric.measure_closedBall_pos volume y (hδ0 n)).ne' measure_closedBall_lt_top.ne
      (ae_restrict_of_ae_restrict_of_subset hsub hmem) (hui.mono_measure
        (Measure.restrict_mono hsubU le_rfl))
  -- small disks give small oscillation
  have hsmall : ∀ (x : Plane) (a ε : ℝ), Metric.closedBall x a ⊆ U → 0 < a → 0 < ε →
      ∃ s, 0 < s ∧ s < a ∧ ∃ m M : ℝ, M - m < ε ∧
        ∀ y ∈ Metric.ball x s, ∀ᶠ n in atTop, av y n ∈ Icc m M := by
    intro x a ε hxa ha hε
    set k := 2 * π * E / ε ^ 2 with hk
    have hk0 : 0 ≤ k := by positivity
    set s := a * Real.exp (-(k + 1)) with hs
    have hs0 : 0 < s := mul_pos ha (Real.exp_pos _)
    have hsa : s < a := by
      have : Real.exp (-(k + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      simpa [hs] using mul_lt_mul_of_pos_left this ha
    have hlog : Real.log (a / s) = k + 1 := by
      have : a / s = Real.exp (k + 1) := by
        rw [hs, Real.exp_neg]
        field_simp
      rw [this, Real.log_exp]
    obtain ⟨m, M, hmem, hbound⟩ := hosc x a s hxa hs0 hsa
    refine ⟨s, hs0, hsa, m, M, ?_, hmem⟩
    rw [hlog] at hbound
    have hkε : k * ε ^ 2 = 2 * π * E := by
      rw [hk]; field_simp
    have : (M - m) ^ 2 < ε ^ 2 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ k + 1), sq_pos_of_pos hε]
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq this hε.le)
  have hball : ∀ x ∈ U, ∃ a, 0 < a ∧ Metric.closedBall x a ⊆ U := fun x hx =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hlim : ∀ y ∈ U, Tendsto (av y) atTop (𝓝 (v y)) := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := hball y hy
    have hc : CauchySeq (av y) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨s, hs, -, m, M, hmM, hmem⟩ := hsmall y a ε hya ha hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmem y (Metric.mem_ball_self hs))
      exact ⟨N, fun i hi j hj => (Real.dist_le_of_mem_Icc (hN i hi) (hN j hj)).trans_lt hmM⟩
    exact hc.tendsto_limUnder
  have hvmem : ∀ (y : Plane) (m M : ℝ), y ∈ U → (∀ᶠ n in atTop, av y n ∈ Icc m M) →
      v y ∈ Icc m M := fun y m M hy h => isClosed_Icc.mem_of_tendsto (hlim y hy) h
  refine ⟨v, fun x hx => ?_, ?_, fun a x y ha hxa hxy => ?_⟩
  · -- continuity
    obtain ⟨a, ha, hxa⟩ := hball x hx
    refine (Metric.continuousAt_iff.mpr fun ε hε => ?_).continuousWithinAt
    obtain ⟨s, hs, hsa, m, M, hmM, hmem⟩ := hsmall x a ε hxa ha hε
    refine ⟨s, hs, fun {z} hz => ?_⟩
    have hzU : z ∈ U := hxa (Metric.ball_subset_closedBall (Metric.ball_subset_ball hsa.le hz))
    exact (Real.dist_le_of_mem_Icc (hvmem z m M hzU (hmem z hz))
      (hvmem x m M hx (hmem x (Metric.mem_ball_self hs)))).trans_lt hmM
  · -- `v` is a version of `u`
    have hf : LocallyIntegrable (U.indicator u) volume :=
      (IntegrableOn.integrable_indicator hui hU.measurableSet).locallyIntegrable
    have hd := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hf 1
    refine (ae_restrict_iff' hU.measurableSet).mpr ?_
    filter_upwards [hd] with y hy hyU
    have h := hy (fun _ : ℕ => y) δ
      (tendsto_nhdsWithin_iff.mpr ⟨hδt, Eventually.of_forall hδ0⟩)
      (Eventually.of_forall fun n => Metric.mem_closedBall_self
        (by have := (hδ0 n).le; positivity))
    rw [indicator_of_mem hyU] at h
    obtain ⟨a, ha, hya⟩ := hball y hyU
    refine tendsto_nhds_unique (hlim y hyU) (h.congr' ?_)
    filter_upwards [hδt.eventually_lt_const ha] with n hn
    refine average_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := y) (ε := δ n))] with z hz
    exact indicator_of_mem (hya (Metric.closedBall_subset_closedBall hn.le hz)) _
  · -- the modulus
    have hE' : 0 ≤ 2 * π * E := by positivity
    rcases eq_or_ne x y with rfl | hne
    · simpa using hE'
    set d := ‖x - y‖ with hd
    have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hda : d < a := lt_of_le_of_lt hxy (half_lt_self ha)
    have hkey : ∀ s ∈ Ioo d a, (v x - v y) ^ 2 * Real.log (a / s) ≤ 2 * π * E := by
      intro s hs
      have hs0 : 0 < s := hd0.trans hs.1
      obtain ⟨m, M, hmem, hbound⟩ := hosc x a s hxa hs0 hs.2
      have hxs : x ∈ Metric.ball x s := Metric.mem_ball_self hs0
      have hys : y ∈ Metric.ball x s := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← hd]
        exact hs.1
      have hsub : Metric.ball x s ⊆ U :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall hs.2.le)).trans hxa
      have h1 := hvmem x m M (hsub hxs) (hmem x hxs)
      have h2 := hvmem y m M (hsub hys) (hmem y hys)
      have hlog : 0 ≤ Real.log (a / s) := Real.log_nonneg ((one_le_div hs0).mpr hs.2.le)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hlog) hbound
      have h := Real.dist_le_of_mem_Icc h1 h2
      rw [Real.dist_eq] at h
      exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    have ht : Tendsto (fun s => (v x - v y) ^ 2 * Real.log (a / s)) (𝓝[>] d)
        (𝓝 ((v x - v y) ^ 2 * Real.log (a / d))) := by
      have hc : ContinuousAt (fun s => (v x - v y) ^ 2 * Real.log (a / s)) d :=
        continuousAt_const.mul ((continuousAt_const.div continuousAt_id hd0.ne').log
          (div_pos ha hd0).ne')
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hda] with s hs
    exact hkey s hs

end PlanarASD
