module

public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Insertion.Sites.Shifts

/-! # The Hölder norm for most radii (proof of Lemma 10.5)

Proof of `TypicalHolder.Stmt`. `X_R` is the Hölder constant of `f_{y,R}` on `B̄₂`, and a shift of
the shell `l` changes it by at most `C ‖h_l‖ min(l/R, R/l)^κ`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

/-- A measurable functional which is the best Hölder constant on the disk of radius `2`. -/
private theorem exists_holder {β : ℝ} (hβ : 0 < β) :
    ∃ L : C(Plane, ℝ) → ℝ≥0∞, Measurable L ∧
      (∀ (f : C(Plane, ℝ)) (M : ℝ), 0 ≤ M → (L f ≤ ENNReal.ofReal M ↔
        ∀ x ∈ Metric.closedBall (0 : Plane) 2, ∀ y ∈ Metric.closedBall (0 : Plane) 2,
          |f x - f y| ≤ M * ‖x - y‖ ^ β)) := by
  obtain ⟨D, hDc, hDB, hD⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.closedBall (0 : Plane) 2)
  have := hDc.to_subtype
  have ev : ∀ x : Plane, Measurable fun f : C(Plane, ℝ) => f x :=
    fun x => ContinuousMap.measurable_iff_eval.1 measurable_id x
  refine ⟨fun f => ⨆ q : D × D, ENNReal.ofReal (|f q.1 - f q.2| / ‖(q.1 : Plane) - q.2‖ ^ β),
    ?_, fun f M hM => ⟨fun hf => ?_, fun h => ?_⟩⟩
  · refine Measurable.iSup fun q => ENNReal.measurable_ofReal.comp ?_
    exact (((ev _).sub (ev _)).norm).div_const _
  · have h1 : ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ M * ‖x - y‖ ^ β := by
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hxy
      · simp [Real.zero_rpow hβ.ne']
      have hp : 0 < ‖x - y‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) _
      rw [← div_le_iff₀ hp]
      refine (ENNReal.ofReal_le_ofReal_iff hM).1 (le_trans ?_ hf)
      exact le_iSup (fun q : D × D =>
        ENNReal.ofReal (|f q.1 - f q.2| / ‖(q.1 : Plane) - q.2‖ ^ β)) (⟨x, hx⟩, ⟨y, hy⟩)
    have hc : Continuous fun q : Plane × Plane => M * ‖q.1 - q.2‖ ^ β :=
      continuous_const.mul ((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ => .inr hβ.le)
    have hcl : IsClosed {q : Plane × Plane | |f q.1 - f q.2| ≤ M * ‖q.1 - q.2‖ ^ β} :=
      isClosed_le (by fun_prop) hc
    intro x hx y hy
    have : (x, y) ∈ closure (D ×ˢ D) := by
      rw [closure_prod_eq]; exact ⟨hD hx, hD hy⟩
    exact closure_minimal (fun q hq => h1 _ hq.1 _ hq.2) hcl this
  · refine iSup_le fun q => ENNReal.ofReal_le_ofReal ?_
    exact div_le_of_le_mul₀ (by positivity) hM (h _ (hDB q.1.2) _ (hDB q.2.2))

/-- The elementary inequality of the proof of Lemma 10.5. -/
private theorem holder_factor {γ κ s θ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ γ / 2) (hκ2 : κ ≤ 1 - γ) (hs : 0 < s) (hθ : 0 < θ) (hθ4 : θ ≤ 4) :
    (θ / 2) ^ γ * min ((2 * s / θ) ^ γ) ((θ / (2 * s)) ^ (1 - γ)) ≤
      4 * θ ^ (γ / 2) * min (s ^ κ) (s⁻¹ ^ κ) := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have h1 : (θ / 2) ^ γ * (2 * s / θ) ^ γ = s ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have h2 : (θ / 2) ^ γ * (θ / (2 * s)) ^ (1 - γ) = θ / 2 * s ^ (-(1 - γ)) := by
    have : θ / (2 * s) = θ / 2 * s⁻¹ := by field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one, Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le]
  have hθsplit : θ = θ ^ (γ / 2) * θ ^ (1 - γ / 2) := by
    rw [← Real.rpow_add hθ, add_sub_cancel, Real.rpow_one]
  have hθg : 0 < θ ^ (γ / 2) := Real.rpow_pos_of_pos hθ _
  rcases le_or_gt 1 s with h | h
  · have hmin : min (s ^ κ) (s⁻¹ ^ κ) = s ^ (-κ) := by
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
      exact min_eq_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))
    rw [hmin]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [h2]
    have h3 : θ ^ (1 - γ / 2) ≤ 4 := by
      refine (Real.rpow_le_rpow hθ.le hθ4 (by linarith)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - γ / 2 ≤ 1 by linarith)).trans
        (Real.rpow_one 4).le
    have h4 : s ^ (-(1 - γ)) ≤ s ^ (-κ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h5 : θ / 2 ≤ 4 * θ ^ (γ / 2) := by
      have := mul_le_mul_of_nonneg_left h3 hθg.le
      rw [← hθsplit] at this
      linarith
    exact mul_le_mul h5 h4 (by positivity) (by positivity)
  · have hmin : min (s ^ κ) (s⁻¹ ^ κ) = s ^ κ := by
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
      exact min_eq_left (Real.rpow_le_rpow_of_exponent_ge hs h.le (by linarith))
    rw [hmin]
    have h3 : s ^ (γ / 2) ≤ s ^ κ := Real.rpow_le_rpow_of_exponent_ge hs h.le hκ1
    have h4 : θ ^ (γ / 2) * s ^ (γ / 2) ≤ 4 * θ ^ (γ / 2) * s ^ κ := by
      refine mul_le_mul ?_ h3 (by positivity) (by positivity)
      linarith
    refine le_trans ?_ h4
    rcases le_or_gt s θ with h5 | h5
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
      rw [h1]
      have h6 : s ^ γ = s ^ (γ / 2) * s ^ (γ / 2) := by
        rw [← Real.rpow_add hs, add_halves]
      rw [h6]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le h5 (by linarith)) (by positivity)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [h2]
      have h6 : θ ^ (1 - γ / 2) * s ^ (-(1 - γ)) ≤ s ^ (γ / 2) := by
        have e : s ^ (γ / 2) = s ^ (1 - γ / 2) * s ^ (-(1 - γ)) := by
          rw [← Real.rpow_add hs]; congr 1; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ.le h5.le (by linarith))
          (by positivity)
      have h7 := mul_le_mul_of_nonneg_left h6 hθg.le
      rw [← mul_assoc, ← hθsplit] at h7
      refine le_trans ?_ h7
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The sum over the shells of the increments is continuous. -/
private theorem continuous_of_shells {φ : Plane → ℝ} {μ : Measure ℝ} {γ C : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C) {h : NoiseSpace μ} {F : ℤ → Plane → ℝ}
    (hF : ShellFns γ C φ h F) {G : Plane → ℝ} (hG : ∀ x, HasSum (fun n => F n x - F n 0) (G x)) :
    Continuous G := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  set κ := min γ (1 - γ) with hκ
  have hκ0 : 0 < κ := lt_min hγ.1 (by linarith)
  have hon : ∀ R : ℝ, 0 < R → ContinuousOn G (Metric.closedBall 0 R) := by
    intro R hR
    set M : ℝ := max (R ^ (-γ)) (R ^ (1 - γ)) with hM
    have hb : ∀ n, ∀ x ∈ Metric.closedBall (0 : Plane) R,
        ‖F n x - F n 0‖ ≤ C * ‖h‖ * R ^ γ * M * weight κ n := by
      intro n x hx
      rw [mem_closedBall_zero_iff] at hx
      rw [Real.norm_eq_abs]
      refine (hF.incr n R hR x 0 (by rw [sub_zero]; linarith)).trans ?_
      have h1 : min (((3 : ℝ) ^ n / R) ^ γ) ((R / (3 : ℝ) ^ n) ^ (1 - γ)) ≤ M * weight κ n := by
        have h3 : (0 : ℝ) < 3 ^ n := by positivity
        have e3 : ∀ a : ℝ, ((3 : ℝ) ^ n) ^ a = (3 : ℝ) ^ ((n : ℝ) * a) := fun a => by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
        rcases le_or_gt 0 n with hn | hn
        · refine (min_le_right _ _).trans ?_
          rw [Real.div_rpow hR.le h3.le, div_eq_mul_inv, ← Real.rpow_neg h3.le, e3]
          refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
          rw [abs_of_nonneg hn']
          nlinarith [min_le_right γ (1 - γ)]
        · refine (min_le_left _ _).trans ?_
          rw [Real.div_rpow h3.le hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le, e3, mul_comm]
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
          rw [abs_of_neg hn']
          nlinarith [min_le_left γ (1 - γ)]
      have h2 : C * shellNorm h n * R ^ γ ≤ C * ‖h‖ * R ^ γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shellNorm_le h n) hC)
          (by positivity)
      refine (mul_le_mul h2 h1 (le_min (by positivity) (by positivity))
        (by positivity)).trans_eq (by ring)
    have hc := continuousOn_tsum (u := fun n => C * ‖h‖ * R ^ γ * M * weight κ n)
      (f := fun n x => F n x - F n 0) (s := Metric.closedBall (0 : Plane) R)
      (fun n => ((hF.smooth n).continuous.sub continuous_const).continuousOn)
      ((summable_weight' hκ0).mul_left _) hb
    exact hc.congr fun x _ => (hG x).tsum_eq.symm
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (hon (‖x‖ + 1) (by positivity)).continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
  rw [mem_ball_zero_iff]
  linarith

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- Step `u.typ.holder`, proof of Lemma 10.5. -/
theorem TypicalHolder.proof : TypicalHolder.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  set κ := min (γ / 2) (1 - γ) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
  obtain ⟨T, hT, hMR⟩ := exists_mostRadii hκ0
  obtain ⟨C, hC, hshell⟩ := exists_shellFns hφ hμ hγ
  obtain ⟨c, C₁, hc, hSH⟩ := StreamHolder.proof φ μ hφ hμ κ hκ0
  obtain ⟨H, hHm, hHle⟩ := exists_holder (show 0 < γ / 2 by linarith)
  set E : ℝ := 2 ^ (γ / 2) * max 1 (1 / c) * max C₁ 1 with hE
  set A₁ : ℝ := max (4 * C) E with hA₁
  have hA₁0 : 0 < A₁ := lt_max_of_lt_left (by positivity)
  set M₀ : ℝ := max 1 (T * A₁) with hM₀
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  refine ⟨M₀, hM₀1, (3 : ℝ) ^ (-(20 : ℕ) : ℤ), by positivity, ?_⟩
  intro Ω _ P _ ψ hψ L hL hLle y
  obtain ⟨N, hN, rfl⟩ := exists_nat_of_triadic hL hLle
  have hψ' := hψ
  obtain ⟨W, hW, hfield⟩ := hψ'
  have hψm : Measurable ψ := hfield.measurable
  -- the mean
  have hmean : ∫⁻ ω, H (ψ ω) ∂P ≤ ENNReal.ofReal E := by
    obtain ⟨Nr, hNm, hae, hexp⟩ := hSH (γ / 2) γ (min_le_left _ _)
      (by linarith [min_le_left (γ / 2) (1 - γ)])
      (by linarith [min_le_right (γ / 2) (1 - γ)]) Ω P ψ hψ 0 2 two_pos
    have h1 : ∀ᵐ ω ∂P, H (ψ ω) ≤
        ENNReal.ofReal (2 ^ (γ / 2) * max 1 (1 / c)) *
          ENNReal.ofReal (Real.exp (c * Nr ω ^ 2)) := by
      filter_upwards [hae] with ω hω
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h2 : |Nr ω| ≤ max 1 (1 / c) * Real.exp (c * Nr ω ^ 2) := by
        have h3 := Real.add_one_le_exp (c * Nr ω ^ 2)
        have h4 : 1 ≤ max 1 (1 / c) := le_max_left _ _
        have h5 : 1 ≤ max 1 (1 / c) * c := by
          have := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / c)) hc.le
          rwa [div_mul_cancel₀ _ hc.ne'] at this
        have h6 : |Nr ω| ≤ 1 + Nr ω ^ 2 := by
          nlinarith [sq_nonneg (|Nr ω| - 1), sq_abs (Nr ω), abs_nonneg (Nr ω)]
        refine h6.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity)))
        have := mul_le_mul_of_nonneg_right h5 (sq_nonneg (Nr ω))
        nlinarith
      refine (hHle (ψ ω) _ (by positivity)).2 fun x hx z hz => ?_
      refine (hω x hx z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [show γ - γ / 2 = γ / 2 by ring, mul_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (by positivity)
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (γ / 2) * max 1 (1 / c) by positivity)]
    exact mul_le_mul_right (hexp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  have hreb : ∀ r : ℝ, Measurable fun f : C(Plane, ℝ) => rebase γ y r f := by
    intro r
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    change Measurable fun f : C(Plane, ℝ) => r ^ (-γ) * (f (y + r • x) - f y)
    exact (((continuous_eval_const (y + r • x)).measurable.sub
      (continuous_eval_const y).measurable).const_mul _)
  have hmeanR : ∀ m : ℤ, ∫⁻ ω, H (rebase γ y ((3 : ℝ) ^ m) (ψ ω)) ∂P ≤ ENNReal.ofReal E := by
    intro m
    have h1 := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 y m
    have h2 := lintegral_map (μ := P) hHm ((hreb ((3 : ℝ) ^ m)).comp hψm)
    have h3 := lintegral_map (μ := P) hHm hψm
    change ∫⁻ a, H a ∂(P.map fun ω => rebase γ y ((3 : ℝ) ^ m) (ψ ω)) = _ at h2
    rw [h1, h3] at h2
    exact (h2.symm.trans_le hmean)
  have hfin : ∀ᵐ ω ∂P, ∀ m : ℤ, H (rebase γ y ((3 : ℝ) ^ m) (ψ ω)) ≠ ∞ := by
    refine ae_all_iff.2 fun m => ?_
    refine (ae_lt_top (hHm.comp ((hreb _).comp hψm))
      ((hmeanR m).trans_lt ENNReal.ofReal_lt_top).ne).mono fun ω h => h.ne
  set Φ : ℤ → (Unit → C(Plane, ℝ)) → ℝ := fun m f =>
    (H (rebase γ y ((3 : ℝ) ^ m) (f ()))).toReal with hΦ
  refine hMR μ Ω P W hW Unit (fun _ => streamKernel γ φ) (fun _ => ψ) (fun _ => hfield) N hN Φ A₁
    hA₁0 (fun m _ => ⟨?_, fun _ => ENNReal.toReal_nonneg, ?_⟩) (fun h => ?_) _ ?_
  · exact ((hHm.comp (hreb _)).comp (measurable_pi_apply ())).ennreal_toReal
  · refine (lintegral_mono fun ω => ENNReal.ofReal_toReal_le).trans ((hmeanR m).trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · obtain ⟨F, hF⟩ := hshell h
    set G : Plane → ℝ := fun x => ∫ p, streamKernel γ φ x p * h p ∂noiseMeasure μ with hG
    have hsum : ∀ x, HasSum (fun n => F n x - F n 0) (G x) := by
      intro x
      have := hasSum_shellPart (hfield.memLp x) h
      simpa only [hF.stream] using this
    have hGc : Continuous G := continuous_of_shells hγ hC.le hF hsum
    refine ⟨fun _ => ⟨G, hGc⟩, fun _ x => rfl, ?_⟩
    filter_upwards [hfin] with ω hω m _
    set r : ℝ := (3 : ℝ) ^ m with hr
    have hr0 : 0 < r := by positivity
    set S : ℝ := ∑' n, shellNorm h n * weight κ (n - m) with hS
    have hS0 : 0 ≤ S := tsum_nonneg fun n =>
      mul_nonneg (shellNorm_nonneg h n) (weight_pos _ _).le
    have hGH : H (rebase γ y r ⟨G, hGc⟩) ≤ ENNReal.ofReal (4 * C * S) := by
      refine (hHle _ _ (by positivity)).2 fun x hx x' hx' => ?_
      rcases eq_or_ne x x' with rfl | hxx
      · simp [Real.zero_rpow (show γ / 2 ≠ 0 by linarith)]
      rw [mem_closedBall_zero_iff] at hx hx'
      set θ : ℝ := ‖x - x'‖ with hθ
      have hθ0 : 0 < θ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
      have hθ4 : θ ≤ 4 := (norm_sub_le _ _).trans (by linarith)
      change |r ^ (-γ) * (G (y + r • x) - G y) - r ^ (-γ) * (G (y + r • x') - G y)| ≤ _
      have e : r ^ (-γ) * (G (y + r • x) - G y) - r ^ (-γ) * (G (y + r • x') - G y) =
          r ^ (-γ) * (G (y + r • x) - G (y + r • x')) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      have hd : HasSum (fun n => F n (y + r • x) - F n (y + r • x'))
          (G (y + r • x) - G (y + r • x')) := by
        have h1 := (hsum (y + r • x)).sub (hsum (y + r • x'))
        have e1 : (fun n => F n (y + r • x) - F n 0 - (F n (y + r • x') - F n 0)) =
            fun n => F n (y + r • x) - F n (y + r • x') := by funext n; ring
        rwa [e1] at h1
      set ρ : ℝ := r * θ / 2 with hρ
      have hρ0 : 0 < ρ := by positivity
      have hdist : ‖(y + r • x) - (y + r • x')‖ ≤ 2 * ρ := by
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le, ← hθ, hρ]
        linarith
      have hterm : ∀ n, |F n (y + r • x) - F n (y + r • x')| ≤
          r ^ γ * (4 * C * θ ^ (γ / 2)) * (shellNorm h n * weight κ (n - m)) := by
        intro n
        refine (hF.incr n ρ hρ0 _ _ hdist).trans ?_
        set s : ℝ := (3 : ℝ) ^ (n - m) with hs
        have hs0 : 0 < s := by positivity
        have h3n : (3 : ℝ) ^ n = s * r := by
          rw [hs, hr, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
        have e1 : (3 : ℝ) ^ n / ρ = 2 * s / θ := by rw [h3n, hρ]; field_simp
        have e2 : ρ / (3 : ℝ) ^ n = θ / (2 * s) := by rw [h3n, hρ]; field_simp
        have e3 : ρ ^ γ = r ^ γ * (θ / 2) ^ γ := by
          rw [← Real.mul_rpow hr0.le (by positivity)]
          congr 1; rw [hρ]; ring
        have e4 : weight κ (n - m) = min (s ^ κ) (s⁻¹ ^ κ) := by
          have e5 : ∀ a : ℝ, s ^ a = (3 : ℝ) ^ (((n - m : ℤ) : ℝ) * a) := fun a => by
            rw [hs, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, e5, e5, weight]
          rcases le_or_gt (0 : ℝ) ((n - m : ℤ) : ℝ) with h | h
          · rw [abs_of_nonneg h, min_eq_right]
            · congr 1; ring
            · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          · rw [abs_of_neg h, min_eq_left]
            · congr 1; ring
            · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        rw [e1, e2, e3, e4]
        have := holder_factor hγ hκ0 (min_le_left _ _) (min_le_right _ _) hs0 hθ0 hθ4
        have h5 : 0 ≤ C * shellNorm h n * r ^ γ :=
          mul_nonneg (mul_nonneg hC.le (shellNorm_nonneg h n)) (by positivity)
        have h6 := mul_le_mul_of_nonneg_left this h5
        refine le_trans (le_of_eq (by ring)) (h6.trans_eq (by ring))
      have hb : |G (y + r • x) - G (y + r • x')| ≤ r ^ γ * (4 * C * θ ^ (γ / 2)) * S := by
        rw [← hd.tsum_eq, ← Real.norm_eq_abs]
        refine tsum_of_norm_bounded ?_ fun n => hterm n
        exact ((summable_shellNorm_mul h hκ0 m).hasSum).mul_left _
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      have e6 : r ^ (-γ) * r ^ γ = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      linear_combination (4 * C * θ ^ (γ / 2) * S) * e6
    have hadd : ∀ f g : C(Plane, ℝ), H g ≠ ∞ → H f ≠ ∞ →
        H (f + g) ≤ ENNReal.ofReal ((H f).toReal + (H g).toReal) ∧
        H f ≤ ENNReal.ofReal ((H (f + g)).toReal + (H g).toReal) ∨ H (f + g) = ∞ := by
      intro f g hg hf
      by_cases hfg : H (f + g) = ∞
      · exact Or.inr hfg
      have hb : ∀ u : C(Plane, ℝ), H u ≠ ∞ → ∀ x ∈ Metric.closedBall (0 : Plane) 2,
          ∀ z ∈ Metric.closedBall (0 : Plane) 2, |u x - u z| ≤ (H u).toReal * ‖x - z‖ ^ (γ / 2) :=
        fun u hu => (hHle u _ ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal hu).ge
      refine Or.inl ⟨(hHle _ _ (by positivity)).2 fun x hx z hz => ?_,
        (hHle _ _ (by positivity)).2 fun x hx z hz => ?_⟩
      · rw [add_mul]
        have h1 := hb f hf x hx z hz
        have h2 := hb g hg x hx z hz
        change |(f x + g x) - (f z + g z)| ≤ _
        refine le_trans (le_of_eq (by ring_nf)) ((abs_add_le (f x - f z) (g x - g z)).trans
          (add_le_add h1 h2))
      · rw [add_mul]
        have h1 := hb (f + g) hfg x hx z hz
        have h2 := hb g hg x hx z hz
        have e : f x - f z = ((f + g) x - (f + g) z) - (g x - g z) := by
          simp only [ContinuousMap.add_apply]; ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hrebadd : rebase γ y r (ψ ω + ⟨G, hGc⟩) =
        rebase γ y r (ψ ω) + rebase γ y r ⟨G, hGc⟩ := by
      ext x
      change r ^ (-γ) * ((ψ ω (y + r • x) + G (y + r • x)) - (ψ ω y + G y)) =
        r ^ (-γ) * (ψ ω (y + r • x) - ψ ω y) + r ^ (-γ) * (G (y + r • x) - G y)
      ring
    have hGfin : H (rebase γ y r ⟨G, hGc⟩) ≠ ∞ := (hGH.trans_lt ENNReal.ofReal_lt_top).ne
    have hsumfin : H (rebase γ y r (ψ ω) + rebase γ y r ⟨G, hGc⟩) ≠ ∞ := by
      refine (((hHle _ _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).2
        fun x hx z hz => ?_).trans_lt (ENNReal.ofReal_lt_top
          (r := (H (rebase γ y r (ψ ω))).toReal + (H (rebase γ y r ⟨G, hGc⟩)).toReal))).ne
      rw [add_mul]
      have h1 := (hHle (rebase γ y r (ψ ω)) _ ENNReal.toReal_nonneg).1
        (ENNReal.ofReal_toReal (hω m)).ge x hx z hz
      have h2 := (hHle (rebase γ y r ⟨G, hGc⟩) _ ENNReal.toReal_nonneg).1
        (ENNReal.ofReal_toReal hGfin).ge x hx z hz
      simp only [ContinuousMap.add_apply]
      refine le_trans (le_of_eq (by ring_nf)) ((abs_add_le
        (rebase γ y r (ψ ω) x - rebase γ y r (ψ ω) z)
        (rebase γ y r ⟨G, hGc⟩ x - rebase γ y r ⟨G, hGc⟩ z)).trans (add_le_add h1 h2))
    obtain ⟨h1, h2⟩ := (hadd _ _ hGfin (hω m)).resolve_right hsumfin
    have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have h5 := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ 4 * C * S by positivity) hGH
    change |(H (rebase γ y r (ψ ω + ⟨G, hGc⟩))).toReal - (H (rebase γ y r (ψ ω))).toReal| ≤ A₁ * S
    rw [hrebadd]
    have h6 : 4 * C * S ≤ A₁ * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · filter_upwards [hfin] with ω hω m _ hbad
    by_contra hle
    rw [not_lt] at hle
    refine hbad fun x hx x' hx' => ?_
    refine (hHle _ M₀ (by linarith)).1 ?_ x hx x' hx'
    rw [← ENNReal.ofReal_toReal (hω m)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))

end PlanarASD
