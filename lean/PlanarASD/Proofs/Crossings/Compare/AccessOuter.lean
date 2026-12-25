module

public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Crossings.Ratio
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.AssemblyRatio
import PlanarASD.Proofs.Crossings.Compare.Access
import PlanarASD.Proofs.Crossings.Compare.EndField
import PlanarASD.Proofs.Crossings.Compare.Holder
import PlanarASD.Proofs.Topology.Thresholds

/-! # Access to the outer circle

Proof of `AccessOuter.Stmt`, Lemma 6.12. `CrossRatio.Stmt` (Proposition 6.8) and
`QuasiHeights.Stmt` (Proposition 6.1 (ii), for the margin) are hypotheses. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

namespace Compare

/-- A path which crosses the longer annulus has a last part which crosses `K(1/3, 1)`, §6.3. -/
theorem exists_inner_point {V : Set Plane} {r : ℝ} (hr : r ≤ 1 / 3) {u y : Plane} (hu : ‖u‖ = r)
    (hy : ‖y‖ = 1) (h : JoinedIn (annulus 0 r 1 ∩ V) u y) :
    ∃ x : Plane, ‖x‖ = 1 / 3 ∧ JoinedIn (annulus 0 r 1 ∩ V) u x ∧
      JoinedIn (annulus 0 (1 / 3) 1 ∩ V) x y := by
  set g : C(ℝ, Plane) := h.somePath.extend with hg
  have hgc : Continuous g := g.continuous
  have hgU : ∀ t, g t ∈ annulus 0 r 1 ∩ V := fun t => by
    have : g t ∈ range h.somePath := by
      rw [← Path.extend_range]
      exact mem_range_self t
    obtain ⟨s, hs⟩ := this
    exact hs ▸ h.somePath_mem s
  set S : Set ℝ := Icc 0 1 ∩ {t | ‖g t‖ ≤ 1 / 3} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hgc.norm continuous_const)
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.2 zero_le_one, ?_⟩
    change ‖g 0‖ ≤ 1 / 3
    rw [show g 0 = u from h.somePath.extend_zero, hu]
    exact hr
  set t₀ := sSup S with ht₀
  have ht : t₀ ∈ S := hSc.sSup_mem ⟨0, h0S⟩
  have hg1 : g 1 = y := h.somePath.extend_one
  have ht1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht.1.2 fun h1 => ?_
    have h2 : ‖g t₀‖ ≤ 1 / 3 := ht.2
    rw [h1, hg1, hy] at h2
    norm_num at h2
  have hout : ∀ t ∈ Ioc t₀ 1, 1 / 3 < ‖g t‖ := fun t ht' => by
    by_contra hle
    exact absurd (le_csSup hSc.bddAbove
      (show t ∈ S from ⟨⟨ht.1.1.trans ht'.1.le, ht'.2⟩, not_lt.1 hle⟩)) (not_le.2 ht'.1)
  have hge : ∀ t ∈ Icc t₀ 1, 1 / 3 ≤ ‖g t‖ := by
    have hcl : Icc t₀ 1 ⊆ {t | 1 / 3 ≤ ‖g t‖} := by
      rw [← closure_Ioc ht1.ne]
      exact closure_minimal (fun t ht' => (hout t ht').le)
        (isClosed_le continuous_const hgc.norm)
    exact hcl
  have heq : ‖g t₀‖ = 1 / 3 := le_antisymm ht.2 (hge t₀ (left_mem_Icc.2 ht1.le))
  have hpath : ∀ s t : ℝ, s ≤ t → JoinedIn (g '' Icc s t) (g s) (g t) := fun s t hst =>
    (((convex_Icc s t).isPathConnected (nonempty_Icc.2 hst)).image hgc).joinedIn _
      (mem_image_of_mem _ (left_mem_Icc.2 hst)) _ (mem_image_of_mem _ (right_mem_Icc.2 hst))
  refine ⟨g t₀, heq, ?_, ?_⟩
  · have h1 := hpath 0 t₀ ht.1.1
    rw [show g 0 = u from h.somePath.extend_zero] at h1
    exact h1.mono (image_subset_iff.2 fun t _ => hgU t)
  · have h1 := hpath t₀ 1 ht1.le
    rw [hg1] at h1
    refine h1.mono (image_subset_iff.2 fun t ht' => ⟨⟨?_, ?_⟩, (hgU t).2⟩)
    · rw [sub_zero]
      exact hge t ht'
    · exact (hgU t).1.2

/-- The events `accessTo` are Borel sets. -/
theorem measurableSet_accessTo (γ κ : ℝ) (n : ℕ) (ζ : ℤˣ → Plane) :
    MeasurableSet (accessTo γ κ n ζ) := by
  have hc : ∀ σ : ℤˣ, Continuous fun f : C(Plane, ℝ) =>
      ((σ : ℤ) : ℝ) • (f - .const _ (f 0)) := fun σ =>
    (continuous_id.sub ((ContinuousMap.continuous_const' (X := Plane)).comp
      (continuous_eval_const 0))).const_smul ((σ : ℤ) : ℝ)
  have h : accessTo γ κ n ζ = (⋂ σ : ℤˣ,
      {f : C(Plane, ℝ) | ∃ x ∈ {x : Plane | ‖x‖ = ((3 : ℝ) ^ n)⁻¹}, ∃ y ∈ ({ζ σ} : Set Plane),
        JoinedIn (annulus 0 ((3 : ℝ) ^ n)⁻¹ 1 ∩
          signAbove 0 σ f (κ * ((3 : ℝ) ^ n)⁻¹ ^ γ)) x y} ∩
      {f : C(Plane, ℝ) | κ < ((σ : ℤ) : ℝ) * (f (ζ σ) - f 0)}) ∩
      {f : C(Plane, ℝ) | holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => f x - f 0) ≤
        ENNReal.ofReal κ⁻¹} := by
    ext f
    simp only [accessTo, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_singleton_iff,
      exists_eq_left]
    rfl
  rw [h]
  refine (MeasurableSet.iInter fun σ => ?_).inter (measurableSet_holderNorm_le _ _ _)
  refine (IsOpen.measurableSet ?_).inter (isOpen_lt continuous_const (continuous_const.mul
    ((continuous_eval_const (F := C(Plane, ℝ)) (ζ σ)).sub
      (continuous_eval_const 0)))).measurableSet
  exact (PathEventsOpen.proof (annulus 0 ((3 : ℝ) ^ n)⁻¹ 1) {x : Plane | ‖x‖ = ((3 : ℝ) ^ n)⁻¹}
    {ζ σ}).preimage ((hc σ).prodMk (continuous_const (y := κ * ((3 : ℝ) ^ n)⁻¹ ^ γ)))

end Compare

open Compare

/-- **Lemma 6.12**. -/
theorem AccessOuter.proof_of (hR : CrossRatio.Stmt) (hQ : QuasiHeights.Stmt) :
    AccessOuter.Stmt := by
  intro φ μ _ hφ hμ a b ha hb η hη
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  obtain ⟨C, hC, hend⟩ := EndField.proof φ μ hφ hμ a b ha hb A hA
  obtain ⟨b₁, Cq, hb₁, _, hCq, hQ⟩ := hQ φ μ hφ hμ a b ha hb
  set η' : ℝ := (η / (3 * C)) ^ 2 with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨κ₁, hκ₁, Z, _, hZ, _, hacc⟩ := AccessList.proof φ μ hφ hμ a b ha hb η' hη'0
  obtain ⟨M, hM0, hhol⟩ := exists_holder_level φ μ hφ hμ a b ha hb η' hη'0
  set κ : ℝ := min κ₁ (min M⁻¹ (min b₁ (η / (3 * Cq)))) with hκ
  have hκ0 : 0 < κ := lt_min hκ₁.1 (lt_min (inv_pos.2 hM0) (lt_min hb₁ (by positivity)))
  have hκκ₁ : κ ≤ κ₁ := min_le_left _ _
  have hκM : κ ≤ M⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hκb : κ ≤ b₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκQ : κ ≤ η / (3 * Cq) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ, ⟨hκ0, hκκ₁.trans_lt hκ₁.2⟩, Z, hZ, fun γ hγ =>
    ⟨fun n ζ => measurableSet_accessTo _ _ _ _, fun Ω _ P _ ψ hψ n hn => ?_⟩⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  obtain ⟨G, hGm, hGd, hGacc, hGP⟩ := hacc γ hγ
  set r : ℝ := ((3 : ℝ) ^ n)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr3 : r ≤ 1 / 3 := by
    rw [hr, one_div]
    refine inv_anti₀ (by norm_num) ?_
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hn
  have hr1 : r ≤ 1 := hr3.trans (by norm_num)
  have hrγ : r ^ γ ≤ 1 := Real.rpow_le_one hr0.le hr1 hγ'.1.le
  have hrγ0 : 0 ≤ r ^ γ := Real.rpow_nonneg hr0.le _
  have h3r : 3 ^ n * r = 1 := by
    rw [hr]
    exact mul_inv_cancel₀ (by positivity)
  set B₁ : Set C(Plane, ℝ) := Gᶜ with hB₁
  set B₂ : Set C(Plane, ℝ) := {f | ¬ holderNorm (γ / 2) (annulus 0 (1 / 3) 4)
    (fun x => f x - f 0) ≤ ENNReal.ofReal M} with hB₂
  have hE := CrossingEvents.proof 0 r 1
  set A₀ : Set Ω := {ω | ψ ω ∈ crossingAt 0 r 1 0} with hA₀
  set A₁ : Set Ω := {ω | ψ ω ∈ crossingAt 0 r 1 (r ^ γ * κ)} with hA₁
  have hψm : Measurable ψ := by
    obtain ⟨W, _, hfield⟩ := hψ
    exact hfield.measurable
  have hsub : {ω | ψ ω ∈ crossingAt 0 r 1 0 ∧ ∀ ζ : ℤˣ → Plane, (∀ σ, ζ σ ∈ Z) →
      ψ ω ∉ accessTo γ κ n ζ} ⊆
      ({ω | ψ ω ∈ B₁ ∩ crossingAt 0 r 1 0} ∪ {ω | ψ ω ∈ B₂ ∩ crossingAt 0 r 1 0}) ∪
        (A₀ \ A₁) := by
    rintro ω ⟨h0, hbad⟩
    by_cases hG : ψ ω ∈ G
    swap
    · exact Or.inl (Or.inl ⟨hG, h0⟩)
    by_cases hH : holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => ψ ω x - ψ ω 0) ≤
        ENNReal.ofReal M
    swap
    · exact Or.inl (Or.inr ⟨hH, h0⟩)
    by_cases h1 : ψ ω ∈ crossingAt 0 r 1 (r ^ γ * κ)
    swap
    · exact Or.inr ⟨h0, h1⟩
    exfalso
    have hcross := ((hE (r ^ γ * κ) hr0 hr1).1 (ψ ω)).1 h1
    have hlevel : |r ^ γ * κ| ≤ κ₁ := by
      rw [abs_of_nonneg (mul_nonneg hrγ0 hκ0.le)]
      exact (mul_le_of_le_one_left hκ0.le hrγ).trans hκκ₁
    have key : ∀ σ : ℤˣ, ∃ z ∈ Z, (∃ x, ‖x‖ = r ∧ JoinedIn (annulus 0 r 1 ∩
        signAbove 0 σ (ψ ω) (κ * r ^ γ)) x z) ∧ z ∈ signAbove 0 σ (ψ ω) κ := by
      intro σ
      obtain ⟨u, y, hu, hy, hj⟩ := hcross σ
      rw [sub_zero] at hu hy
      obtain ⟨x', hx', hux, hxy⟩ := exists_inner_point hr3 hu hy hj
      obtain ⟨⟨z, hz, hxz, hz2⟩, _⟩ := hGacc (ψ ω) hG σ _ hlevel x' y hx' hy hxy
      refine ⟨z, hz, ⟨u, hu, ?_⟩, ?_⟩
      · rw [mul_comm κ]
        exact hux.trans (hxz.mono (inter_subset_inter_left _ fun v hv =>
          ⟨(by simpa using hr3.trans (by simpa using hv.1)), hv.2⟩))
      · exact lt_of_le_of_lt (by linarith [hκ₁.1]) (show 2 * κ₁ < _ from hz2)
    choose ζ hζZ hζx hζs using key
    refine hbad ζ hζZ ⟨fun σ => ⟨hζx σ, hζs σ⟩, hH.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact (le_inv_comm₀ hM0 hκ0).2 hκM
  have hratio := hR γ hγ Ω P ψ hψ
  have hp := crossProb_nonneg P ψ n 0
  have hend' : ∀ B : Set C(Plane, ℝ), MeasurableSet B →
      DependsOnInc 0 {x | 1 / 3 ≤ ‖x‖} (· ∈ B) → P {ω | ψ ω ∈ B} ≤ ENNReal.ofReal η' →
      P.real {ω | ψ ω ∈ B ∩ crossingAt 0 r 1 0} ≤ η / 3 * crossProb P ψ n 0 := by
    intro B hBm hBd hBP
    refine (hend γ hγ Ω P ψ hψ n hn (hratio n hn) B hBm hBd).trans
      (mul_le_mul_of_nonneg_right ?_ hp)
    have h1 : P.real {ω | ψ ω ∈ B} ≤ η' := ENNReal.toReal_le_of_le_ofReal hη'0.le hBP
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hC.le).trans_eq ?_
    rw [hη', Real.sqrt_sq (by positivity)]
    field_simp
  have h1 : P.real {ω | ψ ω ∈ B₁ ∩ crossingAt 0 r 1 0} ≤ η / 3 * crossProb P ψ n 0 := by
    refine hend' B₁ hGm.compl (fun f g hfg => ?_) (hGP Ω P ψ hψ)
    have h := hGd f g fun x hx => hfg x (by
      change 1 / 3 ≤ ‖x‖
      simpa using hx.1)
    exact congrArg Not h
  have h2 : P.real {ω | ψ ω ∈ B₂ ∩ crossingAt 0 r 1 0} ≤ η / 3 * crossProb P ψ n 0 := by
    refine hend' B₂ (measurableSet_holderNorm_le _ _ _).compl (fun f g hfg => ?_)
      (hhol γ hγ Ω P ψ hψ)
    have h : ∀ x ∈ annulus (0 : Plane) (1 / 3) 4, f x - f 0 = g x - g 0 := fun x hx =>
      hfg x (by
        change 1 / 3 ≤ ‖x‖
        simpa using hx.1)
    have hN : holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => f x - f 0) =
        holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => g x - g 0) := by
      unfold holderNorm
      congr 1
      · exact iSup_congr fun x => iSup_congr fun hx => by simp only [h x hx]
      · exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
          simp only [h x hx, h y hy]
    exact congrArg (fun t => ¬ t ≤ ENNReal.ofReal M) hN
  have h3 : P.real (A₀ \ A₁) ≤ η / 3 * crossProb P ψ n 0 := by
    have hmono : A₁ ⊆ A₀ := fun ω hω =>
      (hE (r ^ γ * κ) hr0 hr1).2.2.2 r 1 0 le_rfl hr1 le_rfl (mul_nonneg hrγ0 hκ0.le) hω
    have hA₁m : MeasurableSet A₁ := hψm (hE (r ^ γ * κ) hr0 hr1).2.1
    have hs := CrossScaling.proof φ μ hφ hμ γ hγ' Ω P ψ hψ 0 r n
    have ht : IsTriadic r := ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast]⟩
    have h0 := hs 0 ht hn
    have h1 := hs κ ht hn
    rw [h3r, mul_zero] at h0
    rw [h3r] at h1
    rw [measureReal_sdiff hmono hA₁m, hA₀, hA₁, h0, h1]
    have h2 := (hQ γ hγ Ω P ψ hψ n hn).1 κ ⟨hκ0.le, hκb⟩
    have h3 : crossProb P ψ n 0 ≤ crossProb P ψ n (-κ) :=
      crossProb_anti CrossingEvents.proof P ψ le_rfl (by linarith)
    have h4 : Cq * κ ≤ η / 3 := by
      refine (mul_le_mul_of_nonneg_left hκQ hCq.le).trans_eq ?_
      field_simp
    linarith [mul_le_mul_of_nonneg_right h4 hp]
  have htot : P.real {ω | ψ ω ∈ crossingAt 0 r 1 0 ∧ ∀ ζ : ℤˣ → Plane, (∀ σ, ζ σ ∈ Z) →
      ψ ω ∉ accessTo γ κ n ζ} ≤ η * crossProb P ψ n 0 := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_))
    linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_nonneg hη.le hp)).2 htot

end PlanarASD
