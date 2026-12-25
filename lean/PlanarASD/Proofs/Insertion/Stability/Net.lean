module

public import PlanarASD.Statements.Insertion.Squares
import PlanarASD.Proofs.Insertion.Stability.Squares
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Closing.Close4
import PlanarASD.Proofs.Field.AssemblyBasic

/-!
# The first condition of a stable square holds for all small squares

Proof of `StableNet.Stmt` (`u.stable.net`, proof of Lemma 10.4): `LongExcursions` in the annulus
`{3 ≤ |x| ≤ 5}` for the rescaled stream, the Borel-Cantelli lemma over the squares and the triadic
scales, and the Hölder continuity of the stream on the short path to the net.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

open Stability

/-- The annulus `{3 ≤ |x| ≤ 5}` of the proof of Lemma 10.4. -/
private def unitAnnulus : Set Plane := {x | 3 ≤ dist x 0 ∧ dist x 0 ≤ 5}

private theorem isRegion_unitAnnulus : IsRegion unitAnnulus :=
  Or.inr (Or.inr ⟨0, 3, 5, by norm_num, by norm_num, rfl⟩)

private theorem deep_neg {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {d δ : ℝ}
    (h : HasDeepComponents f d δ) : HasDeepComponents (fun x => -f x) d δ := by
  intro b x
  have e1 : {y | b < -f y} = {y | f y < -b} := by ext y; simp [lt_neg]
  have e2 : {y | -f y < b} = {y | -b < f y} := by ext y; simp [neg_lt]
  have e3 : ∀ y, |-f y - b| = |f y - -b| := fun y => by
    rw [← abs_neg]; congr 1; ring
  simp only [e1, e2, e3]
  exact ⟨(h (-b) x).2, (h (-b) x).1⟩

/-- The deterministic step of the proof of Lemma 10.4: if the components of the rescaled function
are deep, and the function varies little on the short paths to the net, then every crossing
component of `A_S` contains a point of the net. -/
private theorem netMeets_of_deep {Λ : Set Plane} {z : Plane} {L γ δ C : ℝ} (hL : 0 < L)
    {f g : Plane → ℝ} (hg : ∀ x, g x = L ^ (-γ) * (f (z + L • x) - f z))
    (hdeep : HasDeepComponents (fun x : unitAnnulus => g x.1) 2 δ)
    (hnet : ∀ x ∈ siteAnnulus 0 L, ∃ y ∈ Λ,
      JoinedIn (siteAnnulus 0 L ∩ Metric.closedBall x (L ^ (1 + γ / 200))) x y)
    (hC : ∀ p q : Plane, p - z ∈ siteAnnulus 0 L → q - z ∈ siteAnnulus 0 L →
      dist p q ≤ L ^ (1 + γ / 200) → |f p - f q| ≤ C) (hCδ : C < L ^ γ * δ) :
    NetMeetsCrossings ((fun x => z + x) '' Λ) z L f := by
  intro b' x hx y hy hx3 hy5 hxy
  set F : Set Plane := siteAnnulus z L ∩ {y | b' < f y} with hF
  -- rescaled coordinates
  set ρ : Plane → Plane := fun w => L⁻¹ • (w - z) with hρ
  have hρc : Continuous ρ := by
    simp only [hρ]
    fun_prop
  have hρinv : ∀ w, z + L • ρ w = w := fun w => by
    simp only [hρ, smul_inv_smul₀ hL.ne', add_sub_cancel]
  have hρdist : ∀ w, dist (ρ w) 0 = L⁻¹ * dist w z := fun w => by
    rw [dist_zero_right, hρ, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, dist_eq_norm]
  have hρA : ∀ w ∈ siteAnnulus z L, ρ w ∈ unitAnnulus := by
    intro w hw
    change 3 ≤ dist (ρ w) 0 ∧ dist (ρ w) 0 ≤ 5
    rw [hρdist, inv_mul_eq_div, le_div_iff₀ hL, div_le_iff₀ hL]
    exact hw
  set b'' := L ^ (-γ) * (b' - f z) with hb''
  have hLγ : 0 < L ^ (-γ) := Real.rpow_pos_of_pos hL _
  have hgρ : ∀ w, g (ρ w) = L ^ (-γ) * (f w - f z) := fun w => by rw [hg, hρinv]
  set G : Set unitAnnulus := {u | b'' < g u.1} with hG
  have hxF : x ∈ F := hx
  set Cx := connectedComponentIn F x with hCx
  have hCxF : Cx ⊆ F := connectedComponentIn_subset _ _
  set xs : unitAnnulus := ⟨ρ x, hρA x hx.1⟩ with hxs
  set ys : unitAnnulus := ⟨ρ y, hρA y hy.1⟩ with hys
  set D : Set unitAnnulus := Subtype.val ⁻¹' (ρ '' Cx) with hD
  have hDc : IsPreconnected D := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have h : Subtype.val '' D = ρ '' Cx := by
      rw [hD, Subtype.image_preimage_coe, inter_eq_right]
      rintro _ ⟨w, hw, rfl⟩
      exact hρA w (hCxF hw).1
    rw [h]
    exact isPreconnected_connectedComponentIn.image _ hρc.continuousOn
  have hDG : D ⊆ G := by
    rintro u ⟨w, hw, hwu⟩
    change b'' < g u.1
    rw [← hwu, hgρ, hb'']
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hCxF hw).2 _) hLγ
  have hxD : xs ∈ D := ⟨x, mem_connectedComponentIn hxF, rfl⟩
  have hyD : ys ∈ D := ⟨y, hxy, rfl⟩
  have hsub : D ⊆ connectedComponentIn G xs := hDc.subset_connectedComponentIn hxD hDG
  have hbdd : Bornology.IsBounded (connectedComponentIn G xs) := by
    have hA : Bornology.IsBounded unitAnnulus :=
      Metric.isBounded_closedBall.subset (fun w hw => Metric.mem_closedBall.2 hw.2)
    refine Metric.isBounded_iff.2 ?_
    obtain ⟨c, hc⟩ := Metric.isBounded_iff.1 hA
    exact ⟨c, fun p _ q _ => hc p.2 q.2⟩
  have hdiam : (2 : ℝ) ≤ Metric.diam (connectedComponentIn G xs) := by
    refine le_trans ?_ (Metric.dist_le_diam_of_mem hbdd (hsub hxD) (hsub hyD))
    change 2 ≤ dist (ρ x) (ρ y)
    have h1 := dist_triangle (ρ y) (ρ x) 0
    rw [hρdist, hρdist, hx3, hy5, dist_comm (ρ y)] at h1
    have e1 : L⁻¹ * (5 * L) = 5 := by field_simp
    have e2 : L⁻¹ * (3 * L) = 3 := by field_simp
    linarith
  obtain ⟨w, hw, hwδ⟩ := (hdeep b'' xs).1 hdiam
  have hwG : b'' < g w.1 := connectedComponentIn_subset G xs hw
  have hwg : b'' + δ < g w.1 := by
    rw [abs_of_pos (sub_pos.2 hwG)] at hwδ
    linarith
  -- back in the physical coordinates
  set σ : Plane → Plane := fun u => z + L • u with hσ
  have hσc : Continuous σ := by
    simp only [hσ]
    fun_prop
  have hρσ : ∀ u, ρ (σ u) = u := fun u => by
    simp only [hρ, hσ, add_sub_cancel_left, inv_smul_smul₀ hL.ne']
  have hσρ : ∀ u, σ (ρ u) = u := hρinv
  have hσdist : ∀ u, dist (σ u) z = L * dist u 0 := fun u => by
    rw [dist_zero_right, hσ, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hL.le]
  have hσsub : σ '' (Subtype.val '' connectedComponentIn G xs) ⊆ Cx := by
    have h1 : IsPreconnected (σ '' (Subtype.val '' connectedComponentIn G xs)) :=
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn).image _
        hσc.continuousOn
    refine h1.subset_connectedComponentIn (x := x) ?_ ?_
    · exact ⟨ρ x, ⟨xs, hsub hxD, rfl⟩, hσρ x⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change 3 * L ≤ dist (σ u.1) z ∧ dist (σ u.1) z ≤ 5 * L
        rw [hσdist]
        have h2 : 3 ≤ dist u.1 0 ∧ dist u.1 0 ≤ 5 := u.2
        constructor <;> nlinarith [h2.1, h2.2]
      · have h2 : b'' < g u.1 := connectedComponentIn_subset G xs hu
        rw [hg, hb''] at h2
        have h3 := lt_of_mul_lt_mul_left h2 hLγ.le
        change b' < f (σ u.1)
        simp only [hσ]
        linarith
  set X := σ w.1 with hX
  have hXC : X ∈ Cx := hσsub ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
  have hXA : X ∈ siteAnnulus z L := (hCxF hXC).1
  have hXf : b' + L ^ γ * δ < f X := by
    have h1 : L ^ γ * L ^ (-γ) = 1 := by
      rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
    have h2 := mul_lt_mul_of_pos_left hwg (Real.rpow_pos_of_pos hL γ)
    rw [hg, hb'', mul_add, ← mul_assoc, ← mul_assoc, h1, one_mul, one_mul] at h2
    have e : z + L • (w.1 : Plane) = X := rfl
    rw [e] at h2
    linarith
  have htr : ∀ u : Plane, u - z ∈ siteAnnulus 0 L ↔ u ∈ siteAnnulus z L := fun u => by
    change 3 * L ≤ dist (u - z) 0 ∧ dist (u - z) 0 ≤ 5 * L ↔ 3 * L ≤ dist u z ∧ dist u z ≤ 5 * L
    rw [dist_zero_right, dist_eq_norm]
  obtain ⟨y', hy', hjoin⟩ := hnet (X - z) ((htr X).2 hXA)
  obtain ⟨c, hc⟩ := hjoin
  set τ : Set Plane := range fun t => z + c t with hτ
  have hτc : IsPreconnected τ := isPreconnected_range (continuous_const.add c.continuous)
  have hXτ : X ∈ τ := ⟨0, by simp [c.source]⟩
  have hyτ : z + y' ∈ τ := ⟨1, by simp [c.target]⟩
  have hτF : τ ⊆ F := by
    rintro _ ⟨t, rfl⟩
    have h1 := hc t
    have hA : z + c t ∈ siteAnnulus z L := (htr _).1 (by rw [add_sub_cancel_left]; exact h1.1)
    refine ⟨hA, ?_⟩
    have hd : dist X (z + c t) ≤ L ^ (1 + γ / 200) := by
      have h2 := Metric.mem_closedBall.1 h1.2
      rw [dist_comm]
      have e : dist (z + c t) X = dist (c t) (X - z) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rwa [e]
    have h3 := (abs_le.1 (hC X (z + c t) ((htr X).2 hXA) ((htr _).2 hA) hd)).2
    change b' < f (z + c t)
    linarith
  have hunion : IsPreconnected (Cx ∪ τ) :=
    isPreconnected_connectedComponentIn.union X hXC hXτ hτc
  have hfin : Cx ∪ τ ⊆ Cx :=
    hunion.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hxF))
      (union_subset hCxF hτF)
  exact ⟨z + y', hfin (Or.inr hyτ), y', hy', rfl⟩

/-- Step `u.stable.net`, proof of Lemma 10.4. -/
theorem StableNet.proof : StableNet.Stmt := by
  intro φ μ _ hφ hμ γ hγ C Λ hΛ V hV Ω _ P _ W ψ hW hψ
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  -- the exponents of the proof of Lemma 10.4
  set β := γ - γ ^ 2 / 1000 with hβ
  set ε := γ ^ 2 / 1000 with hε
  have hε0 : 0 < ε := by positivity
  have hβ0 : 0 < β := by rw [hβ]; nlinarith
  have hexp : 0 < (1 + γ / 200) * β - γ - ε := by
    have e : (1 + γ / 200) * β - γ - ε = γ ^ 2 * (3 / 1000 - γ / 200000) := by
      rw [hβ, hε]; ring
    rw [e]
    exact mul_pos (by positivity) (by linarith)
  -- the stream
  set ψ₀ : Ω → C(Plane, ℝ) := fun ω => ψ ω - .const _ (ψ ω 0) with hψ₀
  have hstream : IsStream φ μ γ P ψ₀ := ⟨W, hW, hψ.stream_of_tilde hW⟩
  have hψ₀m : Measurable ψ₀ := (hψ.stream_of_tilde hW).measurable
  obtain ⟨R₀, hR₀, hVR⟩ := exists_radius hV
  -- Hölder continuity
  set b := min (min β ε) (1 - γ) with hb
  have hb0 : 0 < b := lt_min (lt_min hβ0 hε0) (by linarith)
  obtain ⟨cH, CH, -, hH⟩ := StreamHolder.proof φ μ hφ hμ b hb0
  obtain ⟨N, -, hN, -⟩ := hH β γ ((min_le_left _ _).trans (min_le_left _ _))
    (by
      have : b ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
      linarith)
    (by
      have : b ≤ 1 - γ := min_le_right _ _
      linarith) Ω P ψ₀ hstream 0 (R₀ + 10) (by linarith)
  -- Proposition 6.2 in the annulus
  obtain ⟨n, hn⟩ := exists_nat_ge (4 / ε)
  have hεn : 4 ≤ ε * n := by
    rw [div_le_iff₀ hε0] at hn
    linarith
  obtain ⟨K, hK, hT⟩ := LongExcursions.proof φ μ hφ hμ γ γ hγ0 hγ1 unitAnnulus
    isRegion_unitAnnulus 2 n two_pos
  set L : ℕ → ℝ := fun m => ((3 : ℝ)⁻¹) ^ m with hLdef
  have hL0 : ∀ m, 0 < L m := fun m => by positivity
  have hL1 : ∀ m, L m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hL1' : ∀ m, 1 ≤ m → L m < 1 := fun m hm =>
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hchoose : ∀ m : ℕ, ∃ T : Set C(Plane, ℝ), 1 ≤ m → MeasurableSet T ∧
      (∀ f ∉ T, HasDeepComponents (fun x : unitAnnulus => f x.1) 2 (L m ^ ε)) ∧
      P {ω | ψ₀ ω ∈ T} ≤ ENNReal.ofReal (K * (L m ^ ε) ^ n) := by
    intro m
    by_cases hm : 1 ≤ m
    swap
    · exact ⟨∅, fun h => absurd h hm⟩
    obtain ⟨T, h1, -, h2, h3⟩ := hT γ ⟨le_rfl, le_rfl⟩ (L m ^ ε)
      ⟨Real.rpow_pos_of_pos (hL0 m) _, Real.rpow_lt_one (hL0 m).le (hL1' m hm) hε0⟩
    exact ⟨T, fun _ => ⟨h1, h2, h3 Ω P ψ₀ hstream⟩⟩
  choose T hT using hchoose
  choose S hSmem hScard using fun m => exists_index_finset hR₀ (hL0 m) (hL1 m)
  -- the rescaled streams
  set g : ℕ → (Fin 2 → ℤ) → Ω → C(Plane, ℝ) := fun m k ω =>
    rebase γ (meshCentre (L m) k) (L m) (ψ₀ ω) with hg
  have hlaw : ∀ (m : ℕ) (k), 1 ≤ m →
      P {ω | g m k ω ∈ T m} ≤ ENNReal.ofReal (K * (L m ^ ε) ^ n) := by
    intro m k hm
    have hinv := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ₀ hstream).1
      (meshCentre (L m) k) (-(m : ℤ))
    have e : ((3 : ℝ) ^ (-(m : ℤ))) = L m := by
      simp only [hLdef]
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e] at hinv
    have hgm : Measurable (g m k) := by
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      have h1 := ContinuousMap.measurable_iff_eval.1 hψ₀m
      exact ((h1 (meshCentre (L m) k + L m • x)).sub (h1 (meshCentre (L m) k))).const_mul _
    have h2 : P {ω | g m k ω ∈ T m} = P {ω | ψ₀ ω ∈ T m} := by
      have h3 := congrArg (fun ν : Measure C(Plane, ℝ) => ν (T m)) hinv
      rwa [Measure.map_apply hgm (hT m hm).1, Measure.map_apply hψ₀m (hT m hm).1] at h3
    rw [h2]
    exact (hT m hm).2.2
  -- Borel-Cantelli
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ ⋃ k ∈ S m, {ω | g m k ω ∈ T m} := by
    refine ae_eventually_notMem ?_
    set c := K * (2 * R₀ + 5) ^ 2 with hc
    have hc0 : 0 ≤ c := by positivity
    have hbound : ∀ m, P (⋃ k ∈ S m, {ω | g m k ω ∈ T m}) ≤
        (if m = 0 then 1 else 0) + ENNReal.ofReal c * (ENNReal.ofReal (9⁻¹)) ^ m := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact prob_le_one.trans (by simp)
      rw [ite_eq_right (by omega), zero_add]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ =>
        hlaw m k hm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (L m ^ ε) ^ n ≤ L m ^ 4 := by
        rw [← Real.rpow_mul_natCast (hL0 m).le, ← Real.rpow_natCast (L m) 4]
        exact Real.rpow_le_rpow_of_exponent_ge (hL0 m) (hL1 m) (by exact_mod_cast hεn)
      have h2 : (9⁻¹ : ℝ) ^ m = L m ^ 2 := by
        rw [hLdef, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h2]
      have hLm := hL0 m
      calc ((S m).card : ℝ) * (K * (L m ^ ε) ^ n)
          ≤ (2 * R₀ + 5) ^ 2 / L m ^ 2 * (K * L m ^ 4) :=
            mul_le_mul (hScard m) (mul_le_mul_of_nonneg_left h1 hK.le)
              (mul_nonneg hK.le (pow_nonneg (Real.rpow_nonneg hLm.le _) _)) (by positivity)
        _ = c * L m ^ 2 := by rw [hc]; field_simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne')⟩
    exact ENNReal.ofReal_lt_one.2 (by norm_num)
  filter_upwards [hBC, hN] with ω h1 h2
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h1
  -- the Hölder bound is small on the short paths
  have hsmall : ∀ᶠ m in atTop, N ω * (R₀ + 10) ^ (γ - β) * (L m ^ (1 + γ / 200)) ^ β <
      L m ^ γ * L m ^ ε := by
    have hLt : Tendsto L atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun m => N ω * (R₀ + 10) ^ (γ - β) *
        L m ^ ((1 + γ / 200) * β - γ - ε)) atTop (𝓝 0) := by
      have h4 := (hLt.rpow_const (Or.inr hexp.le)).const_mul (N ω * (R₀ + 10) ^ (γ - β))
      rwa [Real.zero_rpow hexp.ne', mul_zero] at h4
    filter_upwards [h3.eventually (gt_mem_nhds one_pos)] with m hm
    have hLm := hL0 m
    have e : (L m ^ (1 + γ / 200)) ^ β =
        L m ^ ((1 + γ / 200) * β - γ - ε) * (L m ^ γ * L m ^ ε) := by
      rw [← Real.rpow_mul hLm.le, ← Real.rpow_add hLm, ← Real.rpow_add hLm]
      congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_lt_of_lt_one_left
      (mul_pos (Real.rpow_pos_of_pos hLm _) (Real.rpow_pos_of_pos hLm _)) hm
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hsmall
  refine ⟨L (max (max m₀ m₁) 1), hL0 _, fun l hl hle k hk => ?_⟩
  obtain ⟨m, hm, rfl⟩ := exists_eq_of_triadic hl hle
  have e : ((3 : ℝ)⁻¹) ^ m = L m := rfl
  rw [e] at hk ⊢
  simp only [max_le_iff] at hm
  obtain ⟨⟨hm0, hm1⟩, hm2⟩ := hm
  have hLm := hL0 m
  have hkS : k ∈ S m := hSmem m k (hk.mono (inter_subset_inter_right _ hVR))
  have hgT : g m k ω ∉ T m := fun h => hm₀ m hm0 (mem_biUnion hkS h)
  have hdeep := (hT m hm2).2.1 _ hgT
  set z := meshCentre (L m) k with hz
  have hzR : ‖z‖ ≤ R₀ + 2 := by
    obtain ⟨x, hx, hxV⟩ := hk
    have h3 := mem_closedBall_zero_iff.1 (hVR hxV)
    have h4 : dist x z ≤ 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have h5 : ∀ i, dist (x i) (z i) ^ 2 ≤ (1 / 2) ^ 2 := fun i => by
        rw [Real.dist_eq]
        refine pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans ?_) 2
        have := hL1 m
        linarith
      nlinarith [h5 0, h5 1]
    have h6 := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm, dist_comm] at h6
    linarith
  have hball : ∀ p : Plane, p - z ∈ siteAnnulus 0 (L m) →
      p ∈ Metric.closedBall (0 : Plane) (R₀ + 10) := by
    intro p hp
    have h3 : dist (p - z) 0 ≤ 5 * L m := hp.2
    rw [dist_zero_right] at h3
    have h4 := norm_le_norm_add_norm_sub' p z
    have := hL1 m
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hNpos : 0 ≤ N ω * (R₀ + 10) ^ (γ - β) := by
    have h3 := h2 0 (Metric.mem_closedBall_self (by linarith))
      (EuclideanSpace.single 0 1) (mem_closedBall_zero_iff.2 (by simp; linarith))
    have h4 : ‖(0 : Plane) - EuclideanSpace.single 0 1‖ = 1 := by simp
    rw [h4, Real.one_rpow, mul_one] at h3
    exact (abs_nonneg _).trans h3
  have hC : ∀ p q : Plane, p - z ∈ siteAnnulus 0 (L m) → q - z ∈ siteAnnulus 0 (L m) →
      dist p q ≤ L m ^ (1 + γ / 200) → |ψ ω p - ψ ω q| ≤
        N ω * (R₀ + 10) ^ (γ - β) * (L m ^ (1 + γ / 200)) ^ β := by
    intro p q hp hq hpq
    have h3 := h2 p (hball p hp) q (hball q hq)
    have e : ψ₀ ω p - ψ₀ ω q = ψ ω p - ψ ω q := by
      simp only [hψ₀, ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
    rw [e] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hNpos)
    rw [← dist_eq_norm]
    exact Real.rpow_le_rpow dist_nonneg hpq hβ0.le
  have hgeq : ∀ x, g m k ω x = L m ^ (-γ) * (ψ ω (z + L m • x) - ψ ω z) := fun x => by
    change L m ^ (-γ) * (ψ₀ ω (z + L m • x) - ψ₀ ω z) = _
    simp only [hψ₀, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    ring
  have hnet := (hΛ (L m) ⟨hLm, hL1 m⟩).joined
  refine ⟨netMeets_of_deep hLm hgeq hdeep hnet hC (hm₁ m hm1), ?_⟩
  refine netMeets_of_deep (f := fun x => -ψ ω x) (g := fun x => -g m k ω x) hLm
    (fun x => by rw [hgeq]; ring) (deep_neg hdeep) hnet
    (fun p q hp hq hpq => ?_) (hm₁ m hm1)
  have e : -ψ ω p - -ψ ω q = -(ψ ω p - ψ ω q) := by ring
  rw [e, abs_neg]
  exact hC p q hp hq hpq

end PlanarASD
