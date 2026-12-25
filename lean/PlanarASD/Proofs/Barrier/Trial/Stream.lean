module

public import PlanarASD.Proofs.Barrier.Trial.Mollified
public import PlanarASD.Proofs.Barrier.AssemblyLocalTools

/-! `TrialStream.Stmt`, proof of Proposition 3.3: the pair `(V,q)` depends
continuously on the stream in the ring event, and `V` and the cost density are functions of the
increments of the stream in `{1/2 ≤ |x| ≤ 3/2}`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient

namespace PlanarASD.Trial

/-- Streams which are close in the compact-open topology are close on the ring. -/
private theorem eventually_close_on_ring (f₀ : C(Plane, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in 𝓝 f₀, ∀ x ∈ floodRing, |f x - f₀ x| ≤ ε := by
  have h : TendstoUniformlyOn (fun f : C(Plane, ℝ) => ⇑f) f₀ (𝓝 f₀) floodRing :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id _
      Flood.isCompact_floodRing
  refine (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun f hf x hx => ?_
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (hf x hx).le

private theorem sphere_subset_ring {ρ : ℝ} (h1 : 3 / 4 ≤ ρ) (h2 : ρ ≤ 5 / 4) :
    Metric.sphere (0 : Plane) ρ ⊆ floodRing := fun x hx => by
  rw [mem_sphere_zero_iff_norm] at hx
  exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h2⟩

/-- The level `m` changes at most by the distance of the streams on the ring. -/
theorem abs_ringLevel_sub_le {f g : C(Plane, ℝ)} {ε : ℝ}
    (h : ∀ x ∈ floodRing, |f x - g x| ≤ ε) : |ringLevel f - ringLevel g| ≤ ε := by
  have hne : ∀ (u : C(Plane, ℝ)) (ρ : ℝ), 0 ≤ ρ → (u '' Metric.sphere (0 : Plane) ρ).Nonempty :=
    fun u ρ hρ => (NormedSpace.sphere_nonempty.mpr hρ).image _
  have hc : ∀ (u : C(Plane, ℝ)) (ρ : ℝ), IsCompact (u '' Metric.sphere (0 : Plane) ρ) :=
    fun u ρ => (isCompact_sphere _ _).image u.continuous
  have key : ∀ u v : C(Plane, ℝ), (∀ x ∈ floodRing, |u x - v x| ≤ ε) →
      sSup (u '' Metric.sphere 0 (3 / 4)) ≤ sSup (v '' Metric.sphere 0 (3 / 4)) + ε ∧
      sInf (u '' Metric.sphere 0 (5 / 4)) ≤ sInf (v '' Metric.sphere 0 (5 / 4)) + ε := by
    intro u v huv
    constructor
    · refine csSup_le (hne _ _ (by norm_num)) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := le_csSup (hc v _).bddAbove (mem_image_of_mem v hx)
      have h2 := (abs_le.mp (huv x (sphere_subset_ring le_rfl (by norm_num) hx))).2
      linarith
    · rw [← sub_le_iff_le_add]
      refine le_csInf (hne _ _ (by norm_num)) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := csInf_le (hc u _).bddBelow (mem_image_of_mem u hx)
      have h2 := (abs_le.mp (huv x (sphere_subset_ring (by norm_num) le_rfl hx))).2
      linarith
  have h1 := key f g h
  have h2 := key g f fun x hx => by rw [abs_sub_comm]; exact h x hx
  simp only [ringLevel]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem continuous_ringLevel : Continuous ringLevel := by
  refine continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine (eventually_close_on_ring f₀ (half_pos hε)).mono fun f hf => ?_
  rw [Real.dist_eq]
  exact (abs_ringLevel_sub_le hf).trans_lt (half_lt_self hε)

/-- `P` depends on the stream uniformly on the whole plane. -/
private theorem eventually_close_height {f₀ : C(Plane, ℝ)} (hf₀ : f₀ ∈ ringEvent) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in 𝓝[ringEvent] f₀, ∀ x, |height f x - height f₀ x| ≤ ε := by
  filter_upwards [(eventually_close_on_ring f₀ (half_pos hε)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with f hf hfr
  refine FloodHeightStable.proof _ _ (BarrierAsm.isLowHigh_sub hfr)
    (BarrierAsm.isLowHigh_sub hf₀) ε fun x hx => ?_
  have h1 := abs_le.mp (hf x hx)
  have h2 := abs_le.mp (abs_ringLevel_sub_le hf)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A function of the stream and the point which is continuous in the point and depends on the
stream uniformly in the point is continuous in both. -/
private theorem continuousOn_of_uniform {E : Type*} [SeminormedAddCommGroup E]
    {G : C(Plane, ℝ) → Plane → E} (hc : ∀ f ∈ ringEvent, Continuous (G f))
    (hu : ∀ f₀ ∈ ringEvent, ∀ ε : ℝ, 0 < ε → ∀ᶠ f in 𝓝[ringEvent] f₀, ∀ x,
      ‖G f x - G f₀ x‖ ≤ ε) :
    ContinuousOn (fun p : C(Plane, ℝ) × Plane => G p.1 p.2) (ringEvent ×ˢ univ) := by
  rintro ⟨f₀, x₀⟩ ⟨hf₀, -⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  have h1 := (hu f₀ hf₀ (ε / 3) (by positivity)).prod_inl (𝓝 x₀)
  have h2 : ∀ᶠ x in 𝓝 x₀, dist (G f₀ x) (G f₀ x₀) < ε / 3 :=
    Metric.tendsto_nhds.mp ((hc f₀ hf₀).tendsto x₀) _ (by positivity)
  filter_upwards [h1, h2.prod_inr (𝓝[ringEvent] f₀)] with p hp1 hp2
  have h3 : dist (G p.1 p.2) (G f₀ p.2) ≤ ε / 3 := by
    rw [dist_eq_norm]; exact hp1 p.2
  linarith [dist_triangle (G p.1 p.2) (G f₀ p.2) (G f₀ x₀)]

variable {η : Plane → ℝ} {r : ℝ}

theorem continuousOn_trialHeight (hη : IsMollifier η) (hr : 0 < r) :
    ContinuousOn (fun p : C(Plane, ℝ) × Plane => trialHeight η r p.1 p.2)
      (ringEvent ×ˢ univ) := by
  refine continuousOn_of_uniform (G := fun f x => trialHeight η r f x)
    (fun f hf => (contDiff_trialHeight hη hr hf).continuous) fun f₀ hf₀ ε hε => ?_
  filter_upwards [eventually_close_height hf₀ hε, self_mem_nhdsWithin] with f hf hfr x
  have e : trialHeight η r f x - trialHeight η r f₀ x =
      ∫ y, η y * (height f (x - r • y) - height f₀ (x - r • y)) := by
    simp only [mul_sub]
    rw [integral_sub (integrable_eta_mul hη (continuous_height hfr) x)
      (integrable_eta_mul hη (continuous_height hf₀) x)]
    rfl
  rw [e]
  refine (norm_integral_le_of_norm_le ((integrable_eta hη).mul_const ε)
    (Eventually.of_forall fun y => ?_)).trans
    (by rw [integral_mul_const, hη.integral_eq_one, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (hη.nonneg y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf _) (hη.nonneg y)

theorem continuousOn_gradient_trialHeight (hη : IsMollifier η) (hr : 0 < r) :
    ContinuousOn (fun p : C(Plane, ℝ) × Plane => ∇ (trialHeight η r p.1) p.2)
      (ringEvent ×ˢ univ) := by
  have h : ContinuousOn (fun p : C(Plane, ℝ) × Plane => fderiv ℝ (trialHeight η r p.1) p.2)
      (ringEvent ×ˢ univ) := by
    refine continuousOn_of_uniform (G := fun f x => fderiv ℝ (trialHeight η r f) x)
      (fun f hf => (contDiff_trialHeight hη hr hf).continuous_fderiv (by simp))
      fun f₀ hf₀ ε hε => ?_
    have hs := slope_nonneg η
    have hB : 0 < r⁻¹ * slope η + 1 := by
      have := mul_nonneg (inv_nonneg.mpr hr.le) hs
      linarith
    filter_upwards [eventually_close_height hf₀ (div_pos hε hB), self_mem_nhdsWithin]
      with f hf hfr x
    rw [fderiv_trialHeight hη hr hfr, fderiv_trialHeight hη hr hf₀,
      ← integral_sub (integrable_smul_fderiv_kern hη hr (continuous_height hfr) x)
        (integrable_smul_fderiv_kern hη hr (continuous_height hf₀) x)]
    simp only [← sub_smul]
    refine (norm_integral_smul_fderiv_kern_le hη hr
      (u := fun t => height f (x - t) - height f₀ (x - t)) fun t _ => hf _).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  exact ((InnerProductSpace.toDual ℝ Plane).symm.continuous).comp_continuousOn h

/-- If the streams have the same increments in `{1/2 ≤ |x| ≤ 3/2}`, then `g` is in the ring event,
and `f - m` does not change there. -/
private theorem sub_level_congr {f g : C(Plane, ℝ)} {z : Plane} (hf : f ∈ ringEvent)
    (h : ∀ x ∈ {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}, f x - f z = g x - g z) :
    g ∈ ringEvent ∧ ∀ x ∈ {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2},
      g x - ringLevel g = f x - ringLevel f := by
  set c := g z - f z with hc
  have hg : ∀ x : Plane, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 / 2 → g x = f x + c := fun x h1 h2 => by
    have := h x ⟨h1, h2⟩
    rw [hc]; linarith
  have hgr : g ∈ ringEvent := by
    intro x y hx hy
    rw [hg x (by rw [hx]; norm_num) (by rw [hx]; norm_num),
      hg y (by rw [hy]; norm_num) (by rw [hy]; norm_num)]
    linarith [hf x y hx hy]
  refine ⟨hgr, fun x hx => ?_⟩
  have himage : ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ ≤ 3 / 2 →
      g '' Metric.sphere 0 ρ = (fun t => t + c) '' (f '' Metric.sphere 0 ρ) := by
    intro ρ h1 h2
    rw [image_image]
    refine image_congr fun y hy => ?_
    rw [mem_sphere_zero_iff_norm] at hy
    exact hg y (by rw [hy]; exact h1) (by rw [hy]; exact h2)
  have hne : ∀ ρ : ℝ, 0 ≤ ρ → (f '' Metric.sphere (0 : Plane) ρ).Nonempty := fun ρ hρ =>
    (NormedSpace.sphere_nonempty.mpr hρ).image _
  have hcpt : ∀ ρ : ℝ, IsCompact (f '' Metric.sphere (0 : Plane) ρ) := fun ρ =>
    (isCompact_sphere _ _).image f.continuous
  have h1 : sSup (g '' Metric.sphere 0 (3 / 4)) = sSup (f '' Metric.sphere 0 (3 / 4)) + c := by
    rw [himage _ (by norm_num) (by norm_num)]
    exact ((OrderIso.addRight c).map_csSup' (hne _ (by norm_num)) (hcpt _).bddAbove).symm
  have h2 : sInf (g '' Metric.sphere 0 (5 / 4)) = sInf (f '' Metric.sphere 0 (5 / 4)) + c := by
    rw [himage _ (by norm_num) (by norm_num)]
    exact ((OrderIso.addRight c).map_csInf' (hne _ (by norm_num)) (hcpt _).bddBelow).symm
  have hm : ringLevel g = ringLevel f + c := by
    simp only [ringLevel, h1, h2]; ring
  rw [hm, hg x hx.1 hx.2]
  ring

theorem height_congr {f g : C(Plane, ℝ)} (hf : f ∈ ringEvent) (hg : g ∈ ringEvent)
    (h : ∀ x ∈ floodRing, f x - ringLevel f = g x - ringLevel g) : height f = height g := by
  funext x
  have := FloodHeightStable.proof _ _ (BarrierAsm.isLowHigh_sub hf)
    (BarrierAsm.isLowHigh_sub hg) 0 (fun y hy => by rw [h y hy, sub_self, abs_zero]) x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- Away from `{1/2 ≤ |x| ≤ 3/2}` the gradient of `P_r` vanishes. -/
theorem gradient_trialHeight_eq_zero (hη : IsMollifier η) (hr : 0 < r) (hr27 : r ≤ 1 / 27)
    {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) {x : Plane} (hx : ¬(1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2)) :
    ∇ (trialHeight η r f) x = 0 := by
  by_contra h
  obtain ⟨w, hwb, hw, -⟩ := exists_shore_point hη hr hf h
  rw [Metric.mem_ball, dist_eq_norm] at hwb
  have h1 := norm_sub_norm_le w x
  have h2 := norm_sub_norm_le x w
  rw [norm_sub_rev] at h2
  exact hx ⟨by linarith [hw.1], by linarith [hw.2]⟩

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial

/-- How `V` and `q` depend on the stream, proof of Proposition 3.3. -/
theorem TrialStream.proof : TrialStream.Stmt := by
  intro η hη r hr hr27
  have hP := continuousOn_trialHeight hη hr
  have hG := continuousOn_gradient_trialHeight hη hr
  have hV : ContinuousOn (fun p : C(Plane, ℝ) × Plane => ∇ (trialV η r p.1) p.2)
      (ringEvent ×ˢ univ) :=
    hG.neg.congr fun p _ => BarrierAsm.gradient_trialV η r p.1 p.2
  refine ⟨⟨continuousOn_const.sub hP, hV, ?_⟩, fun f hf g z h => ?_⟩
  · exact (hP.add (continuous_ringLevel.comp continuous_fst).continuousOn).smul
      (BarrierAsm.continuous_rot.comp_continuousOn hV)
  obtain ⟨hg, hsub⟩ := sub_level_congr hf h
  have hring : ∀ x ∈ floodRing, f x - ringLevel f = g x - ringLevel g := fun x hx =>
    (hsub x ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm
  have hh := height_congr hf hg hring
  have hH : trialHeight η r f = trialHeight η r g := by
    funext x
    show ∫ y, η y * height f (x - r • y) = ∫ y, η y * height g (x - r • y)
    rw [hh]
  refine ⟨by funext x; simp only [trialV, hH], fun ν hν x => ?_⟩
  rw [TrialCost.proof η hη r hr ν hν f hf x, TrialCost.proof η hη r hr ν hν g hg x, ← hH]
  by_cases hx : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2
  · rw [hsub x hx]
  · rw [gradient_trialHeight_eq_zero hη hr hr27 hf hx]
    simp

end PlanarASD
