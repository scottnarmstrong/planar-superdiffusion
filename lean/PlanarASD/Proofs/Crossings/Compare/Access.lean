module

public import PlanarASD.Statements.Crossings.Access
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Closing.Close4
import PlanarASD.Proofs.Crossings.Compare.Annulus
import PlanarASD.Proofs.Crossings.Compare.Circle
import PlanarASD.Proofs.Crossings.Compare.Threshold
import PlanarASD.Proofs.Section3.Shared
import PlanarASD.Proofs.Topology.SeparationProofs
import PlanarASD.Proofs.Topology.ShortPaths

/-! # Access to finitely many points

Proof of `AccessList.Stmt`, Lemma 6.5, §6.3. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

namespace Compare

/-- The functions whose `β`-Hölder seminorm on `K` is at most `M`. -/
private def holderSet (β M : ℝ) (K : Set Plane) : Set C(Plane, ℝ) :=
  {f | ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ M * ‖x - y‖ ^ β}

private theorem measurableSet_holderSet (β M : ℝ) (K : Set Plane) :
    MeasurableSet (holderSet β M K) := by
  refine IsClosed.measurableSet ?_
  have h : holderSet β M K = ⋂ x ∈ K, ⋂ y ∈ K,
      {f : C(Plane, ℝ) | |f x - f y| ≤ M * ‖x - y‖ ^ β} := by
    ext f
    simp only [holderSet, mem_iInter, mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_le
    ((continuous_eval_const (F := C(Plane, ℝ)) x).sub (continuous_eval_const y)).abs
    continuous_const

/-- `T(σ(f - f 0); {y}, ∂B_ρ)` in `K(1/3, 1)`. -/
private noncomputable def circleThreshold (y : Plane) (ρ : ℝ) (σ : ℤˣ) (f : C(Plane, ℝ)) : ℝ :=
  streamThreshold (annulus 0 (1 / 3) 1) {y} {w | ‖w‖ = ρ} σ (f - .const _ (f 0))

private theorem mem_annulus_iff {r R : ℝ} {x : Plane} :
    x ∈ annulus 0 r R ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  simp [annulus]

private theorem sphere_sub {ρ : ℝ} (hρ : ρ = 1 / 3 ∨ ρ = 1) :
    {w : Plane | ‖w‖ = ρ}.Nonempty ∧ {w : Plane | ‖w‖ = ρ} ⊆ annulus 0 (1 / 3) 1 := by
  have h0 : (0 : ℝ) ≤ ρ := by rcases hρ with rfl | rfl <;> norm_num
  refine ⟨⟨EuclideanSpace.single 0 ρ, by simp [abs_of_nonneg h0]⟩, fun w hw => ?_⟩
  rw [mem_annulus_iff, show ‖w‖ = ρ from hw]
  rcases hρ with rfl | rfl <;> norm_num

private theorem measurable_circleThreshold {y : Plane} (hy : y ∈ annulus 0 (1 / 3) 1) {ρ : ℝ}
    (hρ : ρ = 1 / 3 ∨ ρ = 1) (σ : ℤˣ) : Measurable (circleThreshold y ρ σ) := by
  have hpath := exists_path_annulus (by norm_num) (singleton_nonempty y) (sphere_sub hρ).1
    (singleton_subset_iff.2 hy) (sphere_sub hρ).2
  refine ((continuous_streamThreshold (isCompact_annulus _ _ _) hpath σ).comp ?_).measurable
  exact continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))

private theorem circleThreshold_dependsOn (y : Plane) (ρ : ℝ) (σ : ℤˣ) :
    DependsOnInc 0 (annulus 0 (1 / 3) 1) (circleThreshold y ρ σ) := by
  intro f g hfg
  have h : ∀ x ∈ annulus 0 (1 / 3) 1,
      ((σ : ℤ) : ℝ) * (f - .const _ (f 0) : C(Plane, ℝ)) x =
        ((σ : ℤ) : ℝ) * (g - .const _ (g 0) : C(Plane, ℝ)) x := fun x hx =>
    congrArg _ (hfg x hx)
  unfold circleThreshold streamThreshold threshold
  congr 1
  ext m
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hc => ?_
  rw [iInf_congr fun t => h _ (hc t)]

/-- A lower bound for the threshold gives a path. -/
private theorem circleThreshold_iff {y : Plane} (hy : y ∈ annulus 0 (1 / 3) 1) {ρ : ℝ}
    (hρ : ρ = 1 / 3 ∨ ρ = 1) (σ : ℤˣ) (f : C(Plane, ℝ)) (a : ℝ) :
    a < circleThreshold y ρ σ f ↔
      ∃ w, ‖w‖ = ρ ∧ JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f a) y w := by
  have hpath := exists_path_annulus (by norm_num) (singleton_nonempty y) (sphere_sub hρ).1
    (singleton_subset_iff.2 hy) (sphere_sub hρ).2
  have h := (Thresholds.proof Plane _ {y} {w | ‖w‖ = ρ}
    (fun x => ((σ : ℤ) : ℝ) * (f - .const _ (f 0) : C(Plane, ℝ)) x) (isCompact_annulus _ _ _)
    (continuous_const.mul (ContinuousMap.continuous _)).continuousOn hpath).1 a
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨x, rfl, w, hw, hj⟩
    exact ⟨w, hw, hj⟩
  · rintro ⟨w, hw, hj⟩
    exact ⟨y, rfl, w, hw, hj⟩

/-- On the event of Lemma 6.5 every component which crosses the annulus reaches the finite set,
proof of Lemma 6.5. -/
private theorem access_of_good {f : C(Plane, ℝ)} {β M δ κ s s' : ℝ} {N Z : Finset Plane}
    {ρ : ℝ} (hρ : ρ = 1 / 3 ∨ ρ = 1) (hβ : 0 < β) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hMs : M * s ^ β < δ) (hMs' : M * s' ^ β < κ)
    (hdeep : HasDeepComponents (fun x : annulus 0 (1 / 3) 1 => f x.1) (2 / 3) δ)
    (hH : f ∈ holderSet β M (annulus 0 (1 / 3) 1))
    (hN : (N : Set Plane) ⊆ annulus 0 (1 / 3) 1)
    (hnet : ∀ x ∈ annulus 0 (1 / 3) 1, ∃ y ∈ N,
      JoinedIn (annulus 0 (1 / 3) 1 ∩ Metric.closedBall x s) x y)
    (hZ : ∀ x : Plane, ‖x‖ = ρ → ∃ z ∈ Z, JoinedIn {w | ‖w‖ = ρ ∧ ‖w - x‖ ≤ s'} x z)
    (hT : ∀ n ∈ N, ∀ σ : ℤˣ, 3 * κ < |circleThreshold n ρ σ f|)
    (σ : ℤˣ) (h : ℝ) (hh : |h| ≤ κ) (x y : Plane) (hx : ‖x‖ = 1 / 3) (hy : ‖y‖ = 1)
    (hxy : JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y)
    (e : Plane) (he : ‖e‖ = ρ)
    (hxe : JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x e) :
    ∃ z ∈ Z, JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x z ∧
      z ∈ signAbove 0 σ f (2 * κ) := by
  set K := annulus 0 (1 / 3) 1 with hK
  set U := K ∩ signAbove 0 σ f h with hU
  have hh' := abs_le.1 hh
  have hxU := hxy.source_mem
  have hyU := hxy.target_mem
  have hreg : IsRegion K := by
    refine Or.inr (Or.inr ⟨0, 1 / 3, 1, by norm_num, by norm_num, ?_⟩)
    ext w
    simp only [hK, annulus, dist_eq_norm]
  set O : Set K := {v | h < ((σ : ℤ) : ℝ) * (f v.1 - f 0)} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const
    (continuous_const.mul ((f.continuous.comp continuous_subtype_val).sub continuous_const))
  set x' : K := ⟨x, hxU.1⟩ with hx'
  set y' : K := ⟨y, hyU.1⟩ with hy'
  set G := connectedComponentIn O x' with hG
  have hxG : x' ∈ G := mem_connectedComponentIn hxU.2
  have hyG : y' ∈ G := by
    have hmem : ∀ t, hxy.somePath t ∈ K := fun t => (hxy.somePath_mem t).1
    set q : unitInterval → K := fun t => ⟨hxy.somePath t, hmem t⟩ with hq
    have hqc : Continuous q := hxy.somePath.continuous.subtype_mk hmem
    have hsub : range q ⊆ G := by
      refine (isPreconnected_range hqc).subset_connectedComponentIn ⟨0, ?_⟩ ?_
      · exact Subtype.ext hxy.somePath.source
      · rintro _ ⟨t, rfl⟩
        exact (hxy.somePath_mem t).2
    exact hsub ⟨1, Subtype.ext hxy.somePath.target⟩
  -- the component contains a point with a margin, proof of Lemma 6.5
  have hGeq : connectedComponentIn {v : K | f 0 + ((σ : ℤ) : ℝ) * h < f v.1} x' =
        G ∧ ((σ : ℤ) : ℝ) = 1 ∨
      connectedComponentIn {v : K | f v.1 < f 0 + ((σ : ℤ) : ℝ) * h} x' = G ∧
        ((σ : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine Or.inl ⟨?_, by simp⟩
      rw [hG]
      congr 1
      ext v
      simp only [hO, mem_ofPred_eq, Units.val_one, Int.cast_one, one_mul]
      constructor <;> intro hv <;> linarith
    · refine Or.inr ⟨?_, by simp⟩
      rw [hG]
      congr 1
      ext v
      simp only [hO, mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      constructor <;> intro hv <;> linarith
  have hdiam : (2 : ℝ) / 3 ≤ Metric.diam G := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_annulus _ _ _)
    refine le_trans ?_ (Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (subset_univ G)) hxG hyG)
    have := norm_sub_norm_le y x
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    change (2 : ℝ) / 3 ≤ ‖y - x‖
    linarith
  obtain ⟨w, hwG, hwδ⟩ : ∃ w ∈ G, h + δ < ((σ : ℤ) : ℝ) * (f w.1 - f 0) := by
    have hwO : ∀ w ∈ G, h < ((σ : ℤ) : ℝ) * (f w.1 - f 0) := fun w hw =>
      connectedComponentIn_subset O x' hw
    rcases hGeq with ⟨heq, hs1⟩ | ⟨heq, hs1⟩
    · obtain ⟨w, hw, hwd⟩ := (hdeep (f 0 + ((σ : ℤ) : ℝ) * h) x').1 (heq ▸ hdiam)
      rw [heq] at hw
      refine ⟨w, hw, ?_⟩
      have h1 := hwO w hw
      rw [hs1] at h1 hwd ⊢
      rw [one_mul] at h1 hwd ⊢
      rw [abs_of_pos (by linarith)] at hwd
      linarith
    · obtain ⟨w, hw, hwd⟩ := (hdeep (f 0 + ((σ : ℤ) : ℝ) * h) x').2 (heq ▸ hdiam)
      rw [heq] at hw
      refine ⟨w, hw, ?_⟩
      have h1 := hwO w hw
      rw [hs1] at h1 hwd ⊢
      rw [neg_one_mul] at h1 hwd ⊢
      rw [abs_of_neg (by linarith)] at hwd
      linarith
  have hxw : JoinedIn U x w.1 := by
    have h1 := (RegionSpaces.proof.1 K hreg).2 O hOo x' w hwG
    have h2 := h1.map (continuous_subtype_val (p := fun v => v ∈ K)).continuousOn
    refine h2.mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2, connectedComponentIn_subset O x' hv⟩
  -- the net, proof of Lemma 6.5
  obtain ⟨n, hnN, hwn⟩ := hnet w.1 w.2
  have hsign : ∀ u v : Plane, u ∈ K → v ∈ K → ∀ t c : ℝ, ‖v - u‖ ≤ t → 0 ≤ t → M * t ^ β < c →
      ((σ : ℤ) : ℝ) * (f u - f 0) - c < ((σ : ℤ) : ℝ) * (f v - f 0) := by
    intro u v hu hv t c huv ht0 hc
    have h1 : |f v - f u| < c := (hH v hv u hu).trans_lt <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) huv hβ.le) hM) hc
    have h2 : |((σ : ℤ) : ℝ) * (f v - f u)| < c := by rwa [abs_mul, abs_units_cast, one_mul]
    have h3 := (abs_lt.1 h2).1
    rw [mul_sub] at h3 ⊢
    rw [mul_sub ((σ : ℤ) : ℝ) (f v)]
    linarith
  have hs0 : 0 ≤ s := by
    have := hwn.target_mem.2
    rw [Metric.mem_closedBall] at this
    exact dist_nonneg.trans this
  have hwnU : JoinedIn U w.1 n := by
    refine hwn.mono fun v hv => ⟨hv.1, ?_⟩
    have hvn : ‖v - w.1‖ ≤ s := by
      rw [← dist_eq_norm]
      exact hv.2
    have := hsign w.1 v w.2 hv.1 s δ hvn hs0 hMs
    change h < ((σ : ℤ) : ℝ) * (f v - f 0)
    linarith
  have hxn := hxw.trans hwnU
  -- the margin, proof of Lemma 6.5
  have hnK := hN hnN
  have hbig : 3 * κ < circleThreshold n ρ σ f := by
    have h1 : h < circleThreshold n ρ σ f :=
      (circleThreshold_iff hnK hρ σ f h).2 ⟨e, he, hxn.symm.trans hxe⟩
    have h2 := hT n hnN σ
    rcases le_or_gt 0 (circleThreshold n ρ σ f) with h3 | h3
    · rwa [abs_of_nonneg h3] at h2
    · rw [abs_of_neg h3] at h2
      linarith
  obtain ⟨w₁, hw₁, hnw⟩ := (circleThreshold_iff hnK hρ σ f _).1 hbig
  obtain ⟨z, hz, harc⟩ := hZ w₁ hw₁
  have hρK : ∀ v : Plane, ‖v‖ = ρ → v ∈ K := fun v hv => (sphere_sub hρ).2 hv
  have hw₁3 : 3 * κ < ((σ : ℤ) : ℝ) * (f w₁ - f 0) := hnw.target_mem.2
  have hs'0 : 0 ≤ s' := by
    have := harc.source_mem.2
    rwa [sub_self, norm_zero] at this
  have harc2 : ∀ v, ‖v‖ = ρ ∧ ‖v - w₁‖ ≤ s' → 2 * κ < ((σ : ℤ) : ℝ) * (f v - f 0) := by
    intro v hv
    have := hsign w₁ v (hρK _ hw₁) (hρK _ hv.1) s' κ hv.2 hs'0 hMs'
    linarith
  refine ⟨z, hz, hxn.trans ((hnw.mono ?_).trans (harc.mono fun v hv => ?_)),
    harc2 z harc.target_mem⟩
  · exact inter_subset_inter_right _ fun v (hv : 3 * κ < ((σ : ℤ) : ℝ) * (f v - f 0)) => by
      change h < ((σ : ℤ) : ℝ) * (f v - f 0)
      linarith
  · refine ⟨hρK _ hv.1, ?_⟩
    change h < ((σ : ℤ) : ℝ) * (f v - f 0)
    have := harc2 v hv
    linarith

/-- A number `s ∈ (0, 1]` with `M s^β < c`. -/
private theorem exists_small_scale {β M c : ℝ} (hβ : 0 < β) (hM : 0 < M) (hc : 0 < c) :
    ∃ s : ℝ, s ∈ Ioc (0 : ℝ) 1 ∧ M * s ^ β < c := by
  set t : ℝ := min 1 ((c / (2 * M)) ^ β⁻¹) with ht
  have ht0 : 0 < t := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨t, ⟨ht0, min_le_left _ _⟩, ?_⟩
  have h1 : t ^ β ≤ c / (2 * M) := by
    refine (Real.rpow_le_rpow ht0.le (min_le_right _ _) hβ.le).trans_eq ?_
    exact Real.rpow_inv_rpow (by positivity) hβ.ne'
  refine (mul_le_mul_of_nonneg_left h1 hM.le).trans_lt ?_
  rw [show M * (c / (2 * M)) = c / 2 by field_simp]
  exact half_lt_self hc

/-- The level of the Hölder norm which fails with probability at most `ε`. -/
private theorem exists_level {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ), Measurable N →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal C →
      P {ω | M < N ω} ≤ ENNReal.ofReal ε := by
  refine ⟨max 1 (Real.log (C / ε) / c), le_max_left _ _, fun {Ω} _ P N hN hint => ?_⟩
  set M := max 1 (Real.log (C / ε) / c) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hsub : {ω | M < N ω} ⊆
      {ω | ENNReal.ofReal (C / ε) ≤ ENNReal.ofReal (Real.exp (c * N ω ^ 2))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (div_pos hC hε)]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log (C / ε) ≤ M * c := (div_le_iff₀ hc).1 (le_max_right _ _)
    have h2 : M ≤ N ω ^ 2 := by
      have h3 : M < N ω := hω
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  have hmk := mul_meas_ge_le_lintegral (μ := P)
    (f := fun ω => ENNReal.ofReal (Real.exp (c * N ω ^ 2))) (by fun_prop)
    (ENNReal.ofReal (C / ε))
  have h0 : ENNReal.ofReal (C / ε) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hC hε
  refine (measure_mono hsub).trans ?_
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmk.trans (hint.trans ?_))
  rw [← ENNReal.ofReal_mul (div_pos hC hε).le, div_mul_cancel₀ _ hε.ne']

end Compare

open Compare

/-- **Lemma 6.5**, §6.3. -/
theorem AccessList.proof : AccessList.Stmt := by
  intro φ μ _ hφ hμ a b ha hb η hη
  set b₀ : ℝ := min a (1 - b) / 2 with hb₀
  have hb₀0 : 0 < b₀ := by
    have := lt_min ha (sub_pos.mpr hb)
    positivity
  have hreg : IsRegion (annulus 0 (1 / 3) 1) := by
    refine Or.inr (Or.inr ⟨0, 1 / 3, 1, by norm_num, by norm_num, ?_⟩)
    ext w
    simp only [annulus, dist_eq_norm]
  obtain ⟨Cd, hCd, hdeep⟩ := LongExcursions.proof φ μ hφ hμ a b ha hb _ hreg (2 / 3) 1
    (by norm_num)
  obtain ⟨cH, CH, hcH, hhol⟩ := StreamHolder.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨CT, hCT, hdens⟩ := ThresholdDensity.proof φ μ hφ hμ a b ha hb (1 / 3) 1
    (by norm_num) (by norm_num)
  obtain ⟨CN, hCN, hnets⟩ := PathNets.proof _ hreg
  -- the three parameters `δ`, `M`, `s`, proof of Lemma 6.5
  set δ : ℝ := min (1 / 2) (η / (4 * Cd)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM1, hM⟩ := exists_level (C := max CH 1) (ε := η / 4) hcH
    (lt_max_of_lt_right one_pos) (by positivity)
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨s, hs, hMs⟩ := exists_small_scale hb₀0 hM0 hδ0
  obtain ⟨N, hNK, _, hnet⟩ := hnets s hs
  -- the margin `κ`, proof of Lemma 6.5
  set Q : ℝ := 24 * CT * ((N.card : ℝ) + 1) with hQ
  have hQ0 : 0 < Q := by positivity
  set κ : ℝ := min (1 / 2) (η / (2 * Q)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨s', hs', hMs'⟩ := exists_small_scale hb₀0 hM0 hκ0
  obtain ⟨Z, hZ, hZa⟩ := exists_circle_net 1 s' one_pos hs'.1
  obtain ⟨Z', hZ', hZa'⟩ := exists_circle_net (1 / 3) s' (by norm_num) hs'.1
  refine ⟨κ, ⟨hκ0, hκ1⟩, Z, Z', hZ, hZ', fun γ hγ => ?_⟩
  obtain ⟨T, hTm, hTd, hTdeep, hTP⟩ := hdeep γ hγ δ ⟨hδ0, (min_le_left _ _).trans_lt
    (by norm_num)⟩
  set bad : Plane → ℝ → ℤˣ → Set C(Plane, ℝ) :=
    fun n ρ σ => {f | |circleThreshold n ρ σ f| ≤ 3 * κ} with hbad
  set R : Finset (Plane × ℝ × ℤˣ) := N ×ˢ ({1, 1 / 3} ×ˢ {1, -1}) with hR
  set G : Set C(Plane, ℝ) := Tᶜ ∩ holderSet b₀ M (annulus 0 (1 / 3) 1) ∩
    ⋂ p ∈ R, (bad p.1 p.2.1 p.2.2)ᶜ with hG
  have hρ : ∀ p ∈ R, p.1 ∈ annulus 0 (1 / 3) 1 ∧ (p.2.1 = 1 / 3 ∨ p.2.1 = 1) := by
    intro p hp
    simp only [hR, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    exact ⟨hNK hp.1, hp.2.1.symm⟩
  have hbadm : ∀ p ∈ R, MeasurableSet (bad p.1 p.2.1 p.2.2) := fun p hp =>
    measurableSet_le
    (continuous_abs.measurable.comp (measurable_circleThreshold (hρ p hp).1 (hρ p hp).2 _))
    measurable_const
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · exact (hTm.compl.inter (measurableSet_holderSet _ _ _)).inter
      (.biInter R.countable_toSet fun p hp => (hbadm p hp).compl)
  · intro f g hfg
    have h1 : (f ∈ T) = (g ∈ T) := hTd 0 f g hfg
    have h2 : (f ∈ holderSet b₀ M (annulus 0 (1 / 3) 1)) =
        (g ∈ holderSet b₀ M (annulus 0 (1 / 3) 1)) := by
      refine propext (forall₂_congr fun x hx => forall₂_congr fun y hy => ?_)
      rw [show f x - f y = g x - g y by linarith [hfg x hx, hfg y hy]]
    have h3 : ∀ p : Plane × ℝ × ℤˣ, (f ∈ bad p.1 p.2.1 p.2.2) = (g ∈ bad p.1 p.2.1 p.2.2) := by
      intro p
      change (_ ≤ 3 * κ) = (_ ≤ 3 * κ)
      rw [circleThreshold_dependsOn p.1 p.2.1 p.2.2 f g hfg]
    simp only [hG, mem_inter_iff, mem_compl_iff, mem_iInter, h1, h2, h3]
  · intro f hf σ h hh x y hx hy hxy
    have hfT : f ∉ T := hf.1.1
    have hfR : ∀ ρ : ℝ, ρ = 1 ∨ ρ = 1 / 3 → ∀ n ∈ N, ∀ σ : ℤˣ,
        3 * κ < |circleThreshold n ρ σ f| := by
      intro ρ hρ' n hn σ
      have hp : (n, ρ, σ) ∈ R := by
        simp only [hR, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hn, hρ', Int.units_eq_one_or σ⟩
      exact not_le.1 (mem_iInter₂.1 hf.2 _ hp)
    constructor
    · exact access_of_good (Or.inr rfl) hb₀0 hM0.le hκ0 hMs hMs' (hTdeep f hfT) hf.1.2 hNK hnet
        hZa (hfR 1 (Or.inl rfl)) σ h hh x y hx hy hxy y hy hxy
    · obtain ⟨z, hz, hxz, hz2⟩ := access_of_good (Or.inl rfl) hb₀0 hM0.le hκ0 hMs hMs'
        (hTdeep f hfT) hf.1.2 hNK hnet hZa' (hfR _ (Or.inr rfl)) σ h hh x y hx hy hxy x hx
        (.refl hxy.source_mem)
      exact ⟨z, hz, hxz.symm.trans hxy, hz2⟩
  · intro Ω _ P _ ψ hψ
    have hψm : Measurable ψ := by
      obtain ⟨W, _, hfield⟩ := hψ
      exact hfield.measurable
    have hγb : b₀ ≤ b₀ ∧ b₀ + b₀ ≤ γ ∧ γ ≤ 1 - b₀ := by
      have h1 := min_le_left a (1 - b)
      have h2 := min_le_right a (1 - b)
      refine ⟨le_rfl, ?_, ?_⟩
      · rw [hb₀]
        linarith [hγ.1]
      · rw [hb₀]
        linarith [hγ.2]
    -- the deep components
    have h1 : P {ω | ψ ω ∈ T} ≤ ENNReal.ofReal (η / 4) := by
      refine (hTP Ω P ψ hψ).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_one]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hCd.le).trans_eq ?_
      field_simp
    -- the Hölder norm
    have h2 : P {ω | ψ ω ∉ holderSet b₀ M (annulus 0 (1 / 3) 1)} ≤ ENNReal.ofReal (η / 4) := by
      obtain ⟨Nh, hNh, hae, hint⟩ := hhol b₀ γ hγb.1 hγb.2.1 hγb.2.2 Ω P ψ hψ 0 1 one_pos
      refine le_trans (measure_mono_ae ?_) (hM P Nh hNh (hint.trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      filter_upwards [hae] with ω hω
      intro (hbadω : ψ ω ∉ holderSet b₀ M (annulus 0 (1 / 3) 1))
      by_contra hle
      refine hbadω fun x hx y hy => ?_
      have hball : ∀ w ∈ annulus 0 (1 / 3) 1, w ∈ Metric.closedBall (0 : Plane) 1 :=
        fun w hw => by
          rw [mem_closedBall_zero_iff]
          exact (mem_annulus_iff.1 hw).2
      refine (hω x (hball x hx) y (hball y hy)).trans ?_
      rw [Real.one_rpow, mul_one]
      exact mul_le_mul_of_nonneg_right (not_lt.1 hle) (by positivity)
    -- the thresholds
    have h3 : ∀ p ∈ R, P {ω | ψ ω ∈ bad p.1 p.2.1 p.2.2} ≤ ENNReal.ofReal (6 * CT * κ) := by
      intro p hp
      have hs := sphere_sub (hρ p hp).2
      have h := hdens γ hγ Ω P ψ hψ {p.1} {w | ‖w‖ = p.2.1} (singleton_nonempty _) hs.1
        (singleton_subset_iff.2 (hρ p hp).1) hs.2 p.2.2 (Icc (-(3 * κ)) (3 * κ))
        measurableSet_Icc
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul hCT.le,
        show CT * (3 * κ - -(3 * κ)) = 6 * CT * κ by ring] at h
      refine le_trans (measure_mono_ae ?_) h
      filter_upwards [hψ.ae_zero] with ω h0
      intro (hω : |circleThreshold p.1 p.2.1 p.2.2 (ψ ω)| ≤ 3 * κ)
      have : ψ ω - .const _ (ψ ω 0) = ψ ω := by
        ext x
        simp [h0]
      rw [circleThreshold, this] at hω
      exact abs_le.1 hω
    have h4 : P {ω | ∃ p ∈ R, ψ ω ∈ bad p.1 p.2.1 p.2.2} ≤ ENNReal.ofReal (η / 2) := by
      have hsub : {ω | ∃ p ∈ R, ψ ω ∈ bad p.1 p.2.1 p.2.2} =
          ⋃ p ∈ R, {ω | ψ ω ∈ bad p.1 p.2.1 p.2.2} := by
        ext ω
        simp
      rw [hsub]
      refine (measure_biUnion_finset_le R _).trans ((Finset.sum_le_sum h3).trans ?_)
      have hcard : (R.card : ℝ) ≤ 4 * (N.card : ℝ) := by
        have h1 : ({1, 1 / 3} : Finset ℝ).card ≤ 2 := Finset.card_le_two
        have h2 : ({1, -1} : Finset ℤˣ).card ≤ 2 := Finset.card_le_two
        have h3 : R.card ≤ 4 * N.card := by
          rw [hR, Finset.card_product, Finset.card_product, mul_comm 4]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        exact_mod_cast h3
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
      calc (R.card : ℝ) * (6 * CT * κ) ≤ 4 * ((N.card : ℝ) + 1) * (6 * CT * κ) :=
            mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (by positivity)
        _ = Q * κ := by
            rw [hQ]
            ring
        _ ≤ Q * (η / (2 * Q)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hQ0.le
        _ = η / 2 := by field_simp
    have hsub : {ω | ψ ω ∉ G} ⊆ ({ω | ψ ω ∈ T} ∪
        {ω | ψ ω ∉ holderSet b₀ M (annulus 0 (1 / 3) 1)}) ∪
        {ω | ∃ p ∈ R, ψ ω ∈ bad p.1 p.2.1 p.2.2} := by
      intro ω hω
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hc
      exact hω ⟨⟨hc.1.1, hc.1.2⟩, mem_iInter₂.2 fun p hp => hc.2 p hp⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add h1 h2)) h4).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end PlanarASD
