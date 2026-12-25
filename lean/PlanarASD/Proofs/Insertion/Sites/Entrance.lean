module

public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Insertion.Sites.EntranceOne
import PlanarASD.Proofs.Insertion.Sites.Radii

/-! # The entrance at many radii (proof of Lemma 10.5)

Proof of `TypicalEntrance.Stmt`. The bad events at the radii `R = 3 ^ m` depend on the increments
in annuli around `y`, so `ProductAnnuli` applies, and there are at most `2 ^ n` sets of radii. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

open Sites in
/-- Steps `u.entrance` and `u.entrance.many`, proof of Lemma 10.5. -/
theorem TypicalEntrance.proof : TypicalEntrance.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  set b : ℝ := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨q, hq, hPA⟩ := ProductAnnuli.proof φ μ hφ hμ b hb0 2
  have hq0 : 0 < q := by linarith
  set e : ℝ := ((3 : ℝ) ^ (1000 : ℕ))⁻¹ with he
  have he0 : 0 < e := by positivity
  set p : ℝ := e ^ q with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos he0 q
  have hpq : ENNReal.ofReal p ^ (1 / q) = ENNReal.ofReal e := by
    rw [ENNReal.ofReal_rpow_of_pos hp0, hp, ← Real.rpow_mul he0.le, mul_one_div_cancel hq0.ne',
      Real.rpow_one]
  obtain ⟨Ω₀, _, P₀, ψ₀, hP₀, hψ₀⟩ := (StreamExists.proof φ μ hφ hμ γ hγ).1
  obtain ⟨ζ, hζ, T, hTm, hTA, hTp, hTgood⟩ := exists_entrance_set hφ hμ hγ hψ₀ hp0
  refine ⟨ζ, hζ, (3 : ℝ) ^ (-(40 : ℕ) : ℤ), by positivity, ?_⟩
  intro Ω _ P _ ψ hψ L hL hLle y
  obtain ⟨N, hN, rfl⟩ := exists_nat_of_triadic hL hLle
  refine mostRadii_of_index
    (Good := fun R ω => EntersDisk ζ (rebase γ y R (ψ ω)) ∧
      EntersDisk ζ (-rebase γ y R (ψ ω))) ?_
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hψ₀m : Measurable ψ₀ := by obtain ⟨W, -, h⟩ := hψ₀; exact h.measurable
  have hlaw : P.map ψ = P₀.map ψ₀ :=
    (StreamExists.proof φ μ hφ hμ γ hγ).2 Ω Ω₀ P P₀ ψ ψ₀ hψ hψ₀
  have hreb : ∀ r : ℝ, Measurable fun f : C(Plane, ℝ) => rebase γ y r f := by
    intro r
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    change Measurable fun f : C(Plane, ℝ) => r ^ (-γ) * (f (y + r • x) - f y)
    exact (((continuous_eval_const (y + r • x)).measurable.sub
      (continuous_eval_const y).measurable).const_mul _)
  -- one bad radius
  have hone : ∀ m : ℤ, P {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} ≤ ENNReal.ofReal p := by
    intro m
    have h1 := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 y m
    have h2 : P {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} = P₀ {ω | ψ₀ ω ∈ T} := by
      have h3 : (P.map fun ω => rebase γ y ((3 : ℝ) ^ m) (ψ ω)) T = (P₀.map ψ₀) T := by
        rw [h1, hlaw]
      rw [Measure.map_apply (show Measurable fun ω => rebase γ y ((3 : ℝ) ^ m) (ψ ω) from
          (hreb _).comp hψm) hTm, Measure.map_apply hψ₀m hTm] at h3
      exact h3
    rw [h2]; exact hTp
  set F : ℤ → C(Plane, ℝ) → ℝ≥0∞ := fun m g =>
    T.indicator 1 (rebase γ y ((3 : ℝ) ^ m) g) with hF
  have hFm : ∀ m, Measurable (F m) := fun m =>
    (measurable_one.indicator hTm).comp (hreb _)
  have hFinc : ∀ m : ℤ, DependsOnInc y
      {x | (3 : ℝ) ^ m ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (3 : ℝ) ^ (m + (2 : ℕ))} (F m) := by
    intro m f g hfg
    have h1 : ∀ x ∈ entranceRing,
        rebase γ y ((3 : ℝ) ^ m) f x = rebase γ y ((3 : ℝ) ^ m) g x := by
      intro x hx
      have h3 : (0 : ℝ) < 3 ^ m := by positivity
      have hn : ‖y + (3 : ℝ) ^ m • x - y‖ = (3 : ℝ) ^ m * ‖x‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h3.le]
      have hx1 := hx.1
      have hx2 := hx.2
      rw [dist_zero_right] at hx1 hx2
      have h4 := hfg (y + (3 : ℝ) ^ m • x) (by
        rw [mem_ofPred_eq, hn]
        refine ⟨?_, ?_⟩
        · exact le_mul_of_one_le_right h3.le (by linarith)
        · rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
          refine mul_le_mul_of_nonneg_left ?_ h3.le
          rw [zpow_natCast]; linarith)
      change _ * (f (y + _) - f y) = _ * (g (y + _) - g y)
      rw [h4]
    have h2 := hTA _ _ h1
    change T.indicator 1 _ = T.indicator 1 _
    by_cases h : rebase γ y ((3 : ℝ) ^ m) f ∈ T
    · rw [indicator_of_mem h, indicator_of_mem (h2.1 h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h2.2 h')]
  -- a set of bad radii
  have hJ : ∀ J : Finset ℤ, P {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} ≤
      ENNReal.ofReal e ^ J.card := by
    intro J
    have h1 := hPA γ hγb Ω P ψ hψ y J F (fun m _ => hFm m) fun m _ => hFinc m
    have hset : ∀ m : ℤ, MeasurableSet {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := fun m =>
      (show Measurable fun ω => rebase γ y ((3 : ℝ) ^ m) (ψ ω) from (hreb _).comp hψm) hTm
    have hind : ∀ (m : ℤ) ω, F m (ψ ω) =
        {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}.indicator 1 ω := fun m ω => rfl
    have h2 : ∫⁻ ω, ∏ m ∈ J, F m (ψ ω) ∂P =
        P {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := by
      have hI : MeasurableSet {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := by
        have : {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} =
            ⋂ m ∈ J, {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := by
          ext ω; simp
        rw [this]
        exact J.measurableSet_biInter fun m _ => hset m
      rw [← lintegral_indicator_one hI]
      refine lintegral_congr fun ω => ?_
      by_cases h : ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T
      · rw [indicator_of_mem (s := {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}) h]
        refine Finset.prod_eq_one fun m hm => ?_
        rw [hind, indicator_of_mem (s := {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}) (h m hm),
          Pi.one_apply]
      · rw [indicator_of_notMem (s := {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}) h]
        push Not at h
        obtain ⟨m, hm, hm'⟩ := h
        refine Finset.prod_eq_zero hm ?_
        rw [hind, indicator_of_notMem (s := {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}) hm']
    rw [h2] at h1
    refine h1.trans ((Finset.prod_le_prod fun m _ => ?_).trans_eq (Finset.prod_const _))
    have h3 : ∫⁻ ω, F m (ψ ω) ^ q ∂P = P {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := by
      rw [← lintegral_indicator_one (hset m)]
      refine lintegral_congr fun ω => ?_
      rw [hind]
      by_cases h : ω ∈ {ω | rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T}
      · rw [indicator_of_mem h, Pi.one_apply, ENNReal.one_rpow]
      · rw [indicator_of_notMem h, ENNReal.zero_rpow_of_pos hq0]
    rw [h3, ← hpq]
    exact ENNReal.rpow_le_rpow (hone m) (by positivity)
  -- the union over the sets of radii
  classical
  set Θ := radiusIndex N with hΘ
  set 𝒥 := Θ.powerset.filter fun J => Θ.card ≤ 4 * J.card with h𝒥
  have hsub : {ω | Θ.card ≤ 4 * {m ∈ (Θ : Set ℤ) | ¬ (EntersDisk ζ
        (rebase γ y ((3 : ℝ) ^ m) (ψ ω)) ∧ EntersDisk ζ (-rebase γ y ((3 : ℝ) ^ m) (ψ ω)))}.ncard} ⊆
      ⋃ J ∈ 𝒥, {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} := by
    intro ω hω
    set J := Θ.filter fun m => ¬ (EntersDisk ζ (rebase γ y ((3 : ℝ) ^ m) (ψ ω)) ∧
      EntersDisk ζ (-rebase γ y ((3 : ℝ) ^ m) (ψ ω))) with hJdef
    have hc : {m ∈ (Θ : Set ℤ) | ¬ (EntersDisk ζ (rebase γ y ((3 : ℝ) ^ m) (ψ ω)) ∧
        EntersDisk ζ (-rebase γ y ((3 : ℝ) ^ m) (ψ ω)))}.ncard = J.card := by
      rw [← ncard_coe_finset, hJdef, Finset.coe_filter]
      rfl
    rw [mem_ofPred_eq, hc] at hω
    refine mem_iUnion₂.2 ⟨J, ?_, fun m hm => ?_⟩
    · rw [h𝒥, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, hω⟩
    · by_contra hmT
      exact (Finset.mem_filter.1 hm).2 (hTgood _ hmT)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hcard : N ≤ 40 * Θ.card := card_radiusIndex (by omega)
  set k : ℕ := (Θ.card + 3) / 4 with hk
  have h1 : ∀ J ∈ 𝒥, P {ω | ∀ m ∈ J, rebase γ y ((3 : ℝ) ^ m) (ψ ω) ∈ T} ≤
      ENNReal.ofReal (e ^ k) := by
    intro J hJJ
    have h2 := (Finset.mem_filter.1 hJJ).2
    refine (hJ J).trans ?_
    rw [← ENNReal.ofReal_pow he0.le]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one he0.le ?_ (by omega))
    rw [he]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine (Finset.sum_le_card_nsmul 𝒥 _ _ h1).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h𝒥c : 𝒥.card ≤ 2 ^ Θ.card := by
    refine (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset _)
  have h2 : ((𝒥.card : ℕ) : ℝ) * e ^ k ≤ ((3 : ℝ) ^ (6 * N))⁻¹ := by
    have h3 : ((𝒥.card : ℕ) : ℝ) ≤ 3 ^ (4 * k) := by
      refine (Nat.cast_le.2 (h𝒥c.trans (Nat.pow_le_pow_right two_pos
        (show Θ.card ≤ 4 * k by omega)))).trans ?_
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4 : (3 : ℝ) ^ (4 * k) * e ^ k = ((3 : ℝ) ^ (996 * k))⁻¹ := by
      rw [he, inv_pow, ← pow_mul, show 1000 * k = 4 * k + 996 * k by omega, pow_add, mul_inv,
        mul_inv_cancel_left₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [h4]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine h2.trans ?_
  have e1 : ((3 : ℝ) ^ (-(N : ℤ))) ^ 4 / 4 = ((3 : ℝ) ^ (4 * N) * 4)⁻¹ := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm N, mul_inv, div_eq_mul_inv]
  rw [e1]
  refine inv_anti₀ (by positivity) ?_
  rw [show 6 * N = 4 * N + 2 * N by omega, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 2 ≤ 2 * N by omega))
  norm_num

end PlanarASD
