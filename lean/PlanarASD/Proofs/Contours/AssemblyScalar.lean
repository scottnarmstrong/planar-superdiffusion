module

public import PlanarASD.Proofs.Contours.AssemblyLimit
public import PlanarASD.Statements.Contours.Narrow
public import PlanarASD.Statements.Contours.Selection
public import PlanarASD.Statements.Background.PDE.Regularity
public import PlanarASD.Statements.Section3.Counts
public import PlanarASD.Statements.Section3.Contours
public import PlanarASD.Statements.Field.Stream
public import PlanarASD.Statements.Crossings.Quasi
import PlanarASD.Proofs.Barrier.AssemblyCost
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Main.TheoremA
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Proposition 3.4 from Lemma 9.1, Proposition 9.2 and the lemmas of `AssemblyLimit`. The square
`Q` has the centre `0`. The letter `a` is chosen before the realization, which is possible since the
numbers `N_s` are deterministic. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

namespace ContoursAsm

/-- The parameters of the proof of Proposition 3.4, with `ε = α/2`. -/
theorem exists_parameters {γ α b : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hb : b ∈ Ico (0 : ℝ) 1) : ∃ s β : ℝ, 0 < s ∧ s < 1 - γ * (1 - b) / 2 ∧ β < γ ∧
      ∀ a ∈ Ioc (0 : ℝ) (1 / 8), IsNarrowData γ a s β (γ + α / 2) := by
  have h1 : 0 < γ * (1 - b) := mul_pos hγ.1 (by linarith [hb.2])
  have h2 : γ * (1 - b) ≤ γ := mul_le_of_le_one_right hγ.1.le (by linarith [hb.1])
  obtain ⟨s, hs1, hs2⟩ := exists_between (show max (1 / 2) (max (1 - (γ + α / 2) / 2) (1 - γ)) <
    1 - γ * (1 - b) / 2 from
      max_lt (by linarith [hγ.2]) (max_lt (by linarith) (by linarith [hγ.1])))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 hs1
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h4
  have hs : s < 1 := by linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_between (show 1 - s < γ by linarith)
  exact ⟨s, β, by linarith, hs2, hβ2, fun a ha =>
    ⟨hγ, ha, ⟨h3, hs⟩, ⟨by linarith, hβ2.trans hγ.2⟩, by linarith, by linarith⟩⟩

theorem hsNormSq_congr {s : ℝ} {B : Set Plane} {u v : Plane → ℝ}
    (h : v =ᵐ[volume.restrict B] u) : hsNormSq s B v = hsNormSq s B u := by
  unfold hsNormSq hsSeminormSq
  congr 1
  · exact lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  · refine lintegral_congr_ae (h.mono fun x hx => ?_)
    exact lintegral_congr_ae (h.mono fun y hy => by simp only [hx, hy])

theorem weakSolution_congr {U : Set Plane} {ν : ℝ} {ψ f u v : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakSolution U ν ψ f u p) (hv : v =ᵐ[volume.restrict U] u) :
    IsWeakSolution U ν ψ f v p where
  memLp := h.memLp.ae_eq hv.symm
  gradMemLp := h.gradMemLp
  weakGrad φ hφ i := by
    rw [← h.weakGrad φ hφ i]
    exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])
  eqn := h.eqn

/-- Hypothesis (ii) of Proposition 9.2 from Proposition 3.2(iii), proof of Proposition 3.4. -/
theorem hasFewLongLevels {γ α A : ℝ} {f : Plane → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ r : ℝ, IsTriadic r → r ≤ 1 → ∀ h : ℝ,
      ({k : Fin 2 → ℤ | meshSquare r k ⊆ closedSquare 0 (2 * 2) ∧
        MeetsLongLevel f h (r ^ γ) a (meshSquare r k)}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (A * r ^ (-(2 - γ - α) - α / 2))) :
    HasFewLongLevels γ a (γ + α / 2) A 0 f := by
  intro r hr hr1 t
  refine le_trans ?_ ((h r hr hr1 t).trans_eq (by congr 3; ring))
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  refine ENat.toENNReal_le.2 (encard_le_encard ?_)
  rintro k ⟨E, hE, hc, hne, hd, ht⟩
  refine ⟨fun x hx i => ?_, E, hc, hne, ?_, ht⟩
  · obtain ⟨y, hy, hyE⟩ := hne
    have h1 := abs_le.1 (hx i)
    have h2 := abs_le.1 (hy i)
    have h3 := abs_le.1 (hE hyE i)
    simp only [PiLp.zero_apply] at h3 ⊢
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · exact ENNReal.ofReal_le_of_le_toReal hd

theorem HasFewLongLevels.mono {γ a lam A A' : ℝ} {z : Plane} {f : Plane → ℝ}
    (h : HasFewLongLevels γ a lam A z f) (hA : A ≤ A') : HasFewLongLevels γ a lam A' z f := by
  intro r hr hr1 t
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  exact (h r hr hr1 t).trans (ENNReal.ofReal_le_ofReal (by gcongr))

/-- An event of positive probability has a measurable subset of positive probability on which a
given property holds that is almost sure. -/
theorem exists_measurable_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) (h0 : 0 < P E) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ 0 < P E' ∧ ∀ ω ∈ E', p ω := by
  refine ⟨E \ toMeasurable P {ω | ¬ p ω}, sdiff_subset, hE.diff (measurableSet_toMeasurable _ _),
    ?_, fun ω hω => ?_⟩
  · rwa [measure_sdiff_null (by rw [measure_toMeasurable]; exact ae_iff.1 hp)]
  · by_contra h
    exact hω.2 (subset_toMeasurable _ _ h)

/-- Proof of Proposition 3.4 for one realization: the solutions `v j` are continuous, and the bounds
of Lemma 9.1, Proposition 9.2 and (9.16) hold for them. -/
theorem exists_carried {f : C(Plane, ℝ)} {a s sb C η M : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 8))
    (hs : 0 < s ∧ s < sb) (hη : 0 < η) (hC : 0 < C) {N : ℝ → ℝ} {v : ℕ → Plane → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hv : ∀ j, ContinuousOn (v j) (openSquare 0 1))
    (hN : ∀ j t, 0 < t → t < sb → hsNormSq t (openSquare 0 1) (v j) ≤ ENNReal.ofReal (N t ^ 2))
    (hosc : UniformOsc f (innerSquare 0 (2 * a)) v C η M e)
    (hslope : ∀ j, 1 / 4 ≤ ∫ y in (-(1 / 2 - 2 * a))..(1 / 2 - 2 * a),
      (v j !₂[1 / 2 - 2 * a, y] - v j !₂[-(1 / 2 - 2 * a), y])) :
    ∃ a a' U, IsCarriedOn f a a' U ∧
      ∀ t : ℝ, 0 < t → t < sb → MemHs t (closedRect a a') U := by
  set c : ℝ := 1 / 2 - 2 * a with hcdef
  have hc0 : 0 < c := by linarith [ha.2]
  have hc1 : c < 1 / 2 := by linarith [ha.1]
  set B := innerSquare 0 (2 * a) with hBdef
  have hmem : ∀ {x : Plane}, x ∈ B ↔ ∀ i, |x i| ≤ c := fun {x} => by
    refine forall_congr' fun i => ?_
    rw [PiLp.zero_apply, sub_zero, show (1 - 2 * (2 * a)) / 2 = c by rw [hcdef]; ring]
  have hrect : closedRect (WithLp.toLp 2 fun _ => -c) (WithLp.toLp 2 fun _ => c) = B := by
    ext x
    rw [hmem]
    exact forall_congr' fun i => abs_le.symm
  have hB : IsCompact B := InverseAsm.isCompact_closedSquare _ _
  have hBc : Convex ℝ B := by
    intro x hx y hy r t hr ht hrt
    rw [hmem] at hx hy ⊢
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ ≤ |r * x i| + |t * y i| := abs_add_le _ _
      _ = r * |x i| + t * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg ht]
      _ ≤ r * c + t * c := by gcongr; exacts [hx i, hy i]
      _ = c := by rw [← add_mul, hrt, one_mul]
  have hBQ : B ⊆ openSquare 0 1 := fun x hx i => by
    rw [PiLp.zero_apply, sub_zero]; exact (hmem.1 hx i).trans_lt hc1
  have hvol : volume B ≠ 0 := by
    rw [hBdef, innerSquare, BarrierAsm.volume_closedSquare _ (by linarith)]
    have : 0 < 1 - 2 * (2 * a) := by linarith
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvB : ∀ j, ContinuousOn (v j) B := fun j => (hv j).mono hBQ
  have hNB : ∀ j t, 0 < t → t < sb → hsNormSq t B (v j) ≤ ENNReal.ofReal (N t ^ 2) :=
    fun j t h1 h2 => le_trans (add_le_add (lintegral_mono_set hBQ)
      ((lintegral_mono_set hBQ).trans (lintegral_mono fun x => lintegral_mono_set hBQ)))
        (hN j t h1 h2)
  obtain ⟨e₀, he₀⟩ := he.bddAbove_range
  obtain ⟨R, hR0, hR⟩ := hosc.sup f.continuous hB hBc hC.le (fun j => he₀ (mem_range_self j)) hvol
    ENNReal.ofReal_ne_top fun j => le_self_add.trans (hNB j s hs.1 hs.2)
  obtain ⟨U, k, hk, hUc, hU⟩ := hosc.exists_limit f.continuous hB hBc hη he hvB hR
  have hUt : ∀ x ∈ B, Tendsto (fun j => v (k j) x) atTop (𝓝 (U x)) := fun x hx =>
    hU.tendsto_at hx
  refine ⟨WithLp.toLp 2 fun _ => -c, WithLp.toLp 2 fun _ => c, U, ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · change -c < c; linarith
  · rw [hrect]
    exact hosc.isCarried f.continuous hB hBc hC.le hη he hR0 hR hk hUt
  · -- not constant
    rw [hrect]
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 hU (1 / 16) (by norm_num)).exists
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ Icc (-c) c, 1 / 4 ≤ ‖v (k j) !₂[c, y] - v (k j) !₂[-c, y]‖ := by
      by_contra hno
      push Not at hno
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -c) (b := c)
        (C := 1 / 4) (f := fun y => v (k j) !₂[c, y] - v (k j) !₂[-c, y]) fun y hy => by
          rw [uIoc_of_le (by linarith)] at hy
          exact (hno y (Ioc_subset_Icc_self hy)).le
      have h2 := (hslope (k j)).trans ((le_abs_self _).trans h1)
      rw [abs_of_pos (by linarith)] at h2
      linarith
    have hx1 : (!₂[c, y] : Plane) ∈ B := hmem.2 fun i => by
      fin_cases i
      · simp [abs_of_pos hc0]
      · simpa using abs_le.2 hy
    have hx2 : (!₂[-c, y] : Plane) ∈ B := hmem.2 fun i => by
      fin_cases i
      · simp [abs_of_pos hc0]
      · simpa using abs_le.2 hy
    refine ⟨_, hx1, _, hx2, fun hEq => ?_⟩
    have h1 := hj _ hx1
    have h2 := hj _ hx2
    rw [dist_comm, Real.dist_eq] at h1
    rw [Real.dist_eq, ← hEq] at h2
    rw [Real.norm_eq_abs] at hy1
    linarith [abs_sub_le (v (k j) !₂[c, y]) (U !₂[c, y]) (v (k j) !₂[-c, y])]
  · intro t ht0 ht1
    rw [hrect]
    exact memHs_of_tendsto hB (fun j => hvB (k j)) hUc hUt ENNReal.ofReal_ne_top
      fun j => hNB (k j) t ht0 ht1

theorem hsSize_le {s : ℝ} {z : Plane} {u : Plane → ℝ} {N : ℝ}
    (h : hsNormSq s (openSquare z 1) u ≤ ENNReal.ofReal (N ^ 2)) :
    hsSize s z u ≤ ENNReal.ofReal |N| := by
  unfold hsSize
  calc _ ≤ ENNReal.ofReal (N ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr; exact le_add_self.trans h
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq_eq_abs]

theorem dissipationRoot_le {ν δ : ℝ} {z : Plane} {p : Plane → Plane} (hν : 0 < ν)
    (hp : MemLp p 2 (volume.restrict (openSquare z 1)))
    (h : ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2 ≤ δ) :
    dissipationRoot ν z p ≤ ENNReal.ofReal √δ := by
  have h1 : ∫⁻ x in openSquare z 1, ‖p x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x in openSquare z 1, ‖p x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (InverseAsm.integrable_sq hp)
      (Eventually.of_forall fun x => by positivity)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : 0 ≤ δ := le_trans (mul_nonneg hν.le (integral_nonneg fun x => by positivity)) h
  unfold dissipationRoot
  rw [h1, ← ENNReal.ofReal_mul hν.le, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg h2 (by norm_num)]
  gcongr

end ContoursAsm

open ContoursAsm

/-- **Proposition 3.4**. -/
theorem Scalar.proof_of (hSel : Selection.Stmt) (hNar : Narrow.Stmt) (hIn : InnerSlope.Stmt)
    (hMod : InteriorModulus.Stmt) (hH : StreamHolder.Stmt) (hCt : CountUniform.Stmt)
    (hQ : QuasiPower.Stmt) : Scalar.Stmt := by
  intro φ μ _ hφ hμ γ hγ b hb Ω _ P _ ψ hψ hunb
  obtain ⟨α, hα, hexp⟩ := QuasiPower.exists_exponent hQ hφ hμ hγ
  obtain ⟨s, β, hs0, hsb, hβγ, hdata⟩ := exists_parameters hγ hα hb
  have hd0 := hdata (1 / 8) ⟨by norm_num, le_rfl⟩
  have hβ0 := hd0.holder.1
  have hη : 0 < bandExponent γ s (γ + α / 2) :=
    lt_min one_pos (div_pos (by linarith [hd0.area]) (by linarith [hγ.1]))
  obtain ⟨ν, δ, N, E, hν, hν0, hδ, hE, hPE, hsel⟩ := hSel φ μ hφ hμ γ hγ b hb Ω P ψ hψ hunb 0
  -- the number `a`
  obtain ⟨C₁, hC₁, hin⟩ := hIn s hd0.order
  obtain ⟨a, ha, hsmall⟩ : ∃ a ∈ Ioc (0 : ℝ) (1 / 8),
      C₁ * (a ^ (s - 1 / 2) + a ^ (1 / 2 : ℝ)) * |N s| < 1 / 4 := by
    have h1 : 0 < s - 1 / 2 := by linarith [hd0.order.1]
    have h : Tendsto (fun a : ℝ => C₁ * (a ^ (s - 1 / 2) + a ^ (1 / 2 : ℝ)) * |N s|)
        (𝓝[>] 0) (𝓝 0) := by
      have := ((((Real.continuousAt_rpow_const 0 (s - 1 / 2) (Or.inr h1.le)).tendsto.add
        (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto).const_mul
          C₁).mul_const |N s|).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow h1.ne', Real.zero_rpow (by norm_num), add_zero, mul_zero,
        zero_mul] at this
    obtain ⟨a, h2, h3⟩ := ((h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
      (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
    exact ⟨a, h3, h2⟩
  -- the realization
  have hreg : ∀ᵐ ω ∂P, ∃ A : ℝ, IsHolderOnSquare β A 0 (ψ ω) ∧
      HasFewLongLevels γ a (γ + α / 2) A 0 (ψ ω) := by
    let b₀ : ℝ := min β (min (γ - β) (1 - γ))
    have hb₀ : 0 < b₀ := lt_min hβ0 (lt_min (by linarith) (by linarith [hγ.2]))
    have h1 : b₀ ≤ γ - β := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : b₀ ≤ 1 - γ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨c, C, hc, h⟩ := hH φ μ hφ hμ b₀ hb₀
    obtain ⟨T, -, hT, -⟩ := h β γ (min_le_left _ _) (by linarith) (by linarith) Ω P ψ hψ 0 1
      one_pos
    obtain ⟨A, -, -, hA⟩ := hCt φ μ hφ hμ γ hγ α hexp (α / 2) a 2 (by positivity) ha.1
      Ω P ψ hψ
    filter_upwards [hT, hA] with ω h3 h4
    refine ⟨max (T ω) (A ω), fun x hx y hy => ?_,
      HasFewLongLevels.mono (hasFewLongLevels ha.1 h4) (le_max_right _ _)⟩
    have hball : ∀ x ∈ closedSquare 0 1, x ∈ Metric.closedBall (0 : Plane) 1 := fun x hx =>
      mem_closedBall_iff_norm.2 (BarrierAsm.norm_sub_le_side zero_le_one hx)
    refine (h3 x (hball x hx) y (hball y hy)).trans ?_
    rw [Real.one_rpow, mul_one]
    gcongr
    exact le_max_left _ _
  obtain ⟨E', hE'E, hE', hPE', hgood⟩ := exists_measurable_subset hE hPE hreg
  refine ⟨E', hE', hPE', fun ω hω => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hgood ω hω
  obtain ⟨C, M, hC, hM, hnar⟩ := hNar γ a s β (γ + α / 2) A (hdata a ha)
  obtain ⟨k, hk, hsol⟩ := extraction_of_frequently_atTop
    ((hsel ω (hE'E hω)).and_eventually (hν0.eventually_le_const one_pos))
  choose hsol hν1 using hsol
  choose u p hu _ hmean hdis hnorm using hsol
  -- the continuous representatives
  obtain ⟨Cm, -, hmod⟩ := hMod
  have hψm : MemLp (ψ ω) ∞ (volume.restrict (openSquare 0 1)) :=
    InverseAsm.memLp_top_of_continuousOn (ψ ω).continuous.continuousOn
  choose v hv hvu _ using fun j => hmod (openSquare 0 1) (InverseAsm.isOpen_openSquare _ _)
    (InverseAsm.isBounded_openSquare _ _) (ν (k j)) (ψ ω) (u j) (p j) (hν _) hψm (hu j)
  have hvs := fun j => weakSolution_congr (hu j) (hvu j)
  have hvN : ∀ j t, 0 < t → t < 1 - γ * (1 - b) / 2 →
      hsNormSq t (openSquare 0 1) (v j) ≤ ENNReal.ofReal (N t ^ 2) := fun j t h1 h2 =>
    (hsNormSq_congr (hvu j)).trans_le (hnorm j t h1 h2)
  have hsz := fun j => hsSize_le (hvN j s hs0 hsb)
  have he : Tendsto (fun j => √(δ (k j))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (hδ.comp hk.tendsto_atTop)
    rwa [Real.sqrt_zero] at this
  refine exists_carried (C := C * (|N s| + 1)) (M := M) ha ⟨hs0, hsb⟩ hη (by positivity) he hv hvN
    ?_ fun j => ?_
  · intro d hd K hK h1 h2 h3 x hx y hy j
    have hd1 := hd.1
    have h4 := (hnar 0 (ψ ω) hA1 hA2 (ν (k j)) ⟨hν _, hν1 j⟩ (v j) (p j) (hvs j) (hv j) d hd K hK
      h1 h2 h3 x hx y hy).trans (add_le_add (mul_le_mul_right (hsz j) _)
        (mul_le_mul_right (dissipationRoot_le (hν _) (hu j).gradMemLp (hdis j)) _))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 : C * d ^ bandExponent γ s (γ + α / 2) * |N s| ≤
        C * (|N s| + 1) * d ^ bandExponent γ s (γ + α / 2) := by
      rw [mul_right_comm]; gcongr; linarith
    have h6 : C * d ^ (-M) * √(δ (k j)) ≤ C * (|N s| + 1) * d ^ (-M) * √(δ (k j)) := by
      gcongr; exact le_mul_of_one_le_right hC.le (by linarith [abs_nonneg (N s)])
    linarith
  · have h1 := (hin 0 a ha (v j) (p j) (hvs j).toIsH1 (hv j)).trans
      (mul_le_mul_right (hsz j) _)
    have ha0 := ha.1
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 := (abs_le.1 (h1.trans hsmall.le)).2
    have h3 := hmean j
    have e1 : (0 : Plane) 1 - 1 / 2 + 2 * a = -(1 / 2 - 2 * a) := by simp; ring
    have e2 : (0 : Plane) 1 + 1 / 2 - 2 * a = 1 / 2 - 2 * a := by simp
    have e3 : (0 : Plane) 0 - 1 / 2 + 2 * a = -(1 / 2 - 2 * a) := by simp; ring
    have e4 : (0 : Plane) 0 + 1 / 2 - 2 * a = 1 / 2 - 2 * a := by simp
    rw [e1, e2, e3, e4] at h2
    linarith

end PlanarASD
