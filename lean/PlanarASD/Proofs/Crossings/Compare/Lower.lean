module

public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Statements.Crossings.Ratio
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.AssemblyMult
import PlanarASD.Proofs.Crossings.AssemblyRatio
import PlanarASD.Proofs.Crossings.Compare.Access
import PlanarASD.Proofs.Crossings.Compare.AccessOuter
import PlanarASD.Proofs.Crossings.Compare.Concentric
import PlanarASD.Proofs.Crossings.Compare.EndField
import PlanarASD.Proofs.Crossings.Compare.Join
import PlanarASD.Proofs.Crossings.Ratio.CurveShift
import PlanarASD.Proofs.Crossings.Ratio.Norms

/-! # The lower bound of the product formula

Proof of `QuasiLower.Stmt`, proof of Proposition 6.1: two crossings with good ends are joined by a
shift. `CrossRatio.Stmt` (Proposition 6.8) is a hypothesis. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarASD

namespace Compare

/-- A crossing of `K(3^s, 3^{s+k})`, and the sure event if `k = 0`. -/
private def shortCross (s k : ℕ) : Set C(Plane, ℝ) :=
  if 0 < k then crossingAt 0 (3 ^ s) (3 ^ k * 3 ^ s) 0 else univ

private theorem isTriadic_pow (s : ℕ) : IsTriadic ((3 : ℝ) ^ s) := ⟨s, by simp⟩

private theorem isLayered_shortCross {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) {A : ℝ} (hA : 0 ≤ A)
    (hR : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      crossProb P ψ (m - j) 0 ≤ Real.exp (A * (1 + j)) * crossProb P ψ m 0)
    (s k p q : ℕ) (hpq : p + q = 1) :
    IsLayered P ψ 0 (annulusLayers 0 (3 ^ s) k p q) (2 * A) (shortCross s k) := by
  unfold shortCross
  split
  · exact layered_of_ratio CrossLayered.proof hφ hμ hγ hψ hA hR 0 (isTriadic_pow s)
      (by lia) hpq
  · have h : annulusLayers 0 ((3 : ℝ) ^ s) k p q = fun _ => ∅ := by
      funext i
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := hx.2.2
      lia
    rw [h]
    exact isLayered_univ P ψ 0 _

private theorem measureReal_shortCross {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) (s k : ℕ) :
    P.real {ω | ψ ω ∈ shortCross s k} = crossProb P ψ k 0 := by
  unfold shortCross
  split
  case isTrue hk =>
    have h := CrossScaling.proof φ μ hφ hμ γ hγ Ω P ψ hψ 0 (3 ^ s) k 0 (isTriadic_pow s)
      (by lia)
    rwa [mul_zero] at h
  case isFalse hk =>
    rw [show k = 0 by lia, crossProb_zero]
    simp

/-- The event `𝒲` of the proof of Proposition 6.1: the events of Lemma 6.5 for the inner and the
outer circle, and the bounds of the norms `X_j` in between. -/
private def goodW (γ M : ℝ) (G : Set C(Plane, ℝ)) (m g : ℕ) : Set C(Plane, ℝ) :=
  {f | rebase γ 0 (3 ^ m) f ∈ G ∧ rebase γ 0 (3 ^ (m + g + 1)) f ∈ G ∧
    ∀ j ∈ Finset.Ioc m (m + g), annulusNorm γ j f ≤ ENNReal.ofReal M}

private theorem measurableSet_goodW {γ M : ℝ} (hγ : 0 < γ) {G : Set C(Plane, ℝ)}
    (hG : MeasurableSet G) (m g : ℕ) : MeasurableSet (goodW γ M G m g) := by
  have h : goodW γ M G m g = rebase γ 0 (3 ^ m) ⁻¹' G ∩
      (rebase γ 0 (3 ^ (m + g + 1)) ⁻¹' G ∩
        ⋂ j ∈ Finset.Ioc m (m + g), {f | annulusNorm γ j f ≤ ENNReal.ofReal M}) := by
    ext f
    simp only [goodW, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [h]
  exact ((continuous_rebase _ _ _).measurable hG).inter
    (((continuous_rebase _ _ _).measurable hG).inter (.biInter (Finset.countable_toSet _)
      fun j _ => (AnnulusNormFacts.proof γ j hγ).1 measurableSet_Iic))

private theorem goodW_dependsOn {γ M : ℝ} (hγ : 0 < γ) {G : Set C(Plane, ℝ)}
    (hG : DependsOnInc 0 (annulus 0 (1 / 3) 1) (· ∈ G)) (m g : ℕ) :
    DependsOnInc 0 (annulus 0 (3 ^ m / 3) (3 * 3 ^ (m + g))) (· ∈ goodW γ M G m g) := by
  intro f f' h
  have hreb : ∀ ρ : ℝ, 0 < ρ → 3 ^ m / 3 ≤ ρ * (1 / 3) → ρ ≤ 3 * 3 ^ (m + g) →
      (rebase γ 0 ρ f ∈ G) = (rebase γ 0 ρ f' ∈ G) := by
    intro ρ hρ h1 h2
    refine hG _ _ fun x hx => ?_
    have hx1 : 1 / 3 ≤ ‖x‖ := by simpa using hx.1
    have hx2 : ‖x‖ ≤ 1 := by simpa using hx.2
    have hmem : ρ • x ∈ annulus 0 ((3 : ℝ) ^ m / 3) (3 * 3 ^ (m + g)) := by
      simp only [annulus, mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact ⟨h1.trans (mul_le_mul_of_nonneg_left hx1 hρ.le),
        (mul_le_of_le_one_right hρ.le hx2).trans h2⟩
    have := h _ hmem
    change ρ ^ (-γ) * (f (0 + ρ • x) - f 0) - ρ ^ (-γ) * (f (0 + ρ • (0 : Plane)) - f 0) =
      ρ ^ (-γ) * (f' (0 + ρ • x) - f' 0) - ρ ^ (-γ) * (f' (0 + ρ • (0 : Plane)) - f' 0)
    rw [smul_zero, add_zero, zero_add, this, sub_self, sub_self]
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hmg : (3 : ℝ) ^ (m + g) = 3 ^ m * 3 ^ g := pow_add _ _ _
  have h1 : (rebase γ 0 (3 ^ m) f ∈ G) = (rebase γ 0 (3 ^ m) f' ∈ G) := by
    refine hreb _ (by positivity) (le_of_eq (by ring)) ?_
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 ^ m by positivity) (h3 g)
    have h0 : (0 : ℝ) ≤ 3 ^ (m + g) := by positivity
    rw [hmg] at h0 ⊢
    linarith
  have h2 : (rebase γ 0 (3 ^ (m + g + 1)) f ∈ G) = (rebase γ 0 (3 ^ (m + g + 1)) f' ∈ G) := by
    refine hreb _ (by positivity) ?_ (le_of_eq (by rw [pow_succ]; ring))
    rw [pow_succ, hmg]
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 ^ m by positivity) (h3 g)
    linarith [show (0 : ℝ) ≤ 3 ^ m by positivity]
  have h4 : ∀ j ∈ Finset.Ioc m (m + g), annulusNorm γ j f = annulusNorm γ j f' := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.1 hj
    refine (AnnulusNormFacts.proof γ j hγ).2.1 f f' fun x hx => h x ?_
    have e : (3 : ℝ) ^ ((j : ℤ) - 1) = 3 ^ (j - 1) := by
      rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by lia, zpow_natCast]
    have hx1 := hx.1
    have hx2 := hx.2
    rw [e] at hx1
    rw [zpow_natCast] at hx2
    refine ⟨le_trans ?_ hx1, hx2.trans ?_⟩
    · rw [div_le_iff₀ (by norm_num), ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by lia)
    · have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hj2
      linarith [show (0 : ℝ) ≤ 3 ^ (m + g) by positivity]
  change (_ ∧ _ ∧ _) = (_ ∧ _ ∧ _)
  rw [h1, h2]
  refine congrArg _ (congrArg _ (propext (forall₂_congr fun j hj => ?_)))
  rw [h4 j hj]

/-- The probability that `𝒲` fails. -/
private theorem measureReal_compl_goodW {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) {G : Set C(Plane, ℝ)} (hG : MeasurableSet G) {η M : ℝ}
    (hη : 0 ≤ η) (hGP : P {ω | ψ ω ∉ G} ≤ ENNReal.ofReal η) (m g : ℕ) (hg : 0 < g)
    (hX : ∀ j : ℕ, P {ω | ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} ≤
      ENNReal.ofReal (η / g)) :
    P.real {ω | ψ ω ∈ (goodW γ M G m g)ᶜ} ≤ 3 * η := by
  have hψm : Measurable ψ := by
    obtain ⟨W, _, hfield⟩ := hψ
    exact hfield.measurable
  have hreb : ∀ k : ℕ, P {ω | rebase γ 0 (3 ^ k) (ψ ω) ∉ G} ≤ ENNReal.ofReal η := by
    intro k
    have h := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 (k : ℤ)
    rw [zpow_natCast] at h
    have hm : Measurable fun ω => rebase γ 0 (3 ^ k) (ψ ω) :=
      (continuous_rebase _ _ _).measurable.comp hψm
    have h1 := congrArg (fun ν : Measure C(Plane, ℝ) => ν Gᶜ) h
    simp only [Measure.map_apply hm hG.compl, Measure.map_apply hψm hG.compl] at h1
    exact h1.trans_le hGP
  have hsum : P {ω | ∃ j ∈ Finset.Ioc m (m + g),
      ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} ≤ ENNReal.ofReal η := by
    have hsub : {ω | ∃ j ∈ Finset.Ioc m (m + g), ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} =
        ⋃ j ∈ Finset.Ioc m (m + g), {ω | ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} := by
      ext ω
      simp
    rw [hsub]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hX j).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [mul_div_cancel₀ _ this]
  have hsub : {ω | ψ ω ∈ (goodW γ M G m g)ᶜ} ⊆
      ({ω | rebase γ 0 (3 ^ m) (ψ ω) ∉ G} ∪ {ω | rebase γ 0 (3 ^ (m + g + 1)) (ψ ω) ∉ G}) ∪
        {ω | ∃ j ∈ Finset.Ioc m (m + g), ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hc
    exact hω ⟨hc.1.1, hc.1.2, hc.2⟩
  have htot : P {ω | ψ ω ∈ (goodW γ M G m g)ᶜ} ≤ ENNReal.ofReal (3 * η) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add (hreb _) (hreb _))) hsum).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add hη hη, ← ENNReal.ofReal_add (by positivity) hη]
    congr 1
    ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

/-- On `ℰ ∩ 𝒲` the paths can be moved to points of the finite sets, proof of Proposition 6.1. -/
private theorem exists_good_ends {γ κ : ℝ} (hγ : 0 ≤ γ) (hκ : 0 < κ) {G : Set C(Plane, ℝ)}
    {Z Z' : Finset Plane}
    (hacc : ∀ f ∈ G, ∀ (σ : ℤˣ) (h : ℝ), |h| ≤ κ → ∀ x y : Plane, ‖x‖ = 1 / 3 → ‖y‖ = 1 →
      JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y →
      (∃ y' ∈ Z, JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y' ∧
        y' ∈ signAbove 0 σ f (2 * κ)) ∧
      ∃ x' ∈ Z', JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x' y ∧
        x' ∈ signAbove 0 σ f (2 * κ))
    {m g n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f : C(Plane, ℝ)}
    (h1 : f ∈ crossingAt 0 1 (3 ^ m) 0)
    (h2 : f ∈ crossingAt 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0)
    (hG1 : rebase γ 0 (3 ^ m) f ∈ G) (hG2 : rebase γ 0 (3 ^ (m + g + 1)) f ∈ G) (σ : ℤˣ) :
    ∃ x ∈ Z, ∃ y ∈ Z', GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) (3 ^ (m + g + n)) σ f
      ((3 : ℝ) ^ m • x) ((3 : ℝ) ^ (m + g + 1) • y) := by
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hκ0 : |(0 : ℝ)| ≤ κ := by simpa using hκ.le
  -- the inner annulus
  set R : ℝ := 3 ^ m with hR
  have hR0 : 0 < R := by positivity
  have hR3 : R⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hm
  obtain ⟨u, v, hu, hv, huv⟩ :=
    ((CrossingEvents.proof 0 1 R 0 one_pos (h3 m)).1 f).1 h1 σ
  rw [sub_zero] at hu hv
  have huv' : JoinedIn (annulus 0 R⁻¹ 1 ∩ signAbove 0 σ (rebase γ 0 R f) 0) (R⁻¹ • u)
      (R⁻¹ • v) := by
    refine joinedIn_rebase hR0 ?_
    rwa [mul_inv_cancel₀ hR0.ne', mul_one, mul_zero]
  have hnu : ‖R⁻¹ • u‖ = R⁻¹ := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
  have hnv : ‖R⁻¹ • v‖ = 1 := by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0), inv_mul_cancel₀ hR0.ne']
  obtain ⟨x', hx', hux, hxv⟩ := exists_inner_point hR3 hnu hnv huv'
  obtain ⟨⟨z, hz, hxz, hzv⟩, _⟩ := hacc _ hG1 σ 0 hκ0 x' _ hx' hnv hxv
  have hsub : annulus (0 : Plane) (1 / 3) 1 ⊆ annulus 0 R⁻¹ 1 := fun w hw =>
    ⟨hR3.trans hw.1, hw.2⟩
  have hin := joinedIn_of_rebase hR0 (hux.trans (hxz.mono (inter_subset_inter_left _ hsub)))
  rw [mul_inv_cancel₀ hR0.ne', mul_one, mul_zero, smul_inv_smul₀ hR0.ne'] at hin
  have hinv := rebase_signAbove hR0 hzv
  -- the outer annulus
  set S : ℝ := 3 ^ (m + g + 1) with hS
  have hS0 : 0 < S := by positivity
  have hSR : S * (1 / 3) = 3 ^ (m + g) := by
    rw [hS, pow_succ]
    ring
  have hST : S * (3 ^ n / 3) = 3 ^ n * 3 ^ (m + g) := by
    rw [hS, pow_succ]
    ring
  have h3n : (1 : ℝ) ≤ 3 ^ n / 3 := by
    rw [le_div_iff₀ (by norm_num), one_mul]
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hn
  obtain ⟨p, q, hp, hq, hpq⟩ := ((CrossingEvents.proof 0 (3 ^ (m + g))
    (3 ^ n * 3 ^ (m + g)) 0 (by positivity)
    (le_mul_of_one_le_left (by positivity) (h3 n))).1 f).1 h2 σ
  rw [sub_zero] at hp hq
  have hpq' : JoinedIn (annulus 0 (1 / 3) (3 ^ n / 3) ∩ signAbove 0 σ (rebase γ 0 S f) 0)
      (S⁻¹ • p) (S⁻¹ • q) := by
    refine joinedIn_rebase hS0 ?_
    rwa [hSR, hST, mul_zero]
  have hnp : ‖S⁻¹ • p‖ = 1 / 3 := by
    rw [norm_smul, hp, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS0), ← hSR, inv_mul_cancel_left₀
      hS0.ne']
  have hnq : ‖S⁻¹ • q‖ = 3 ^ n / 3 := by
    rw [norm_smul, hq, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS0), ← hST, inv_mul_cancel_left₀
      hS0.ne']
  obtain ⟨w, hw, hpw, hwq⟩ := exists_first_point (s := 1) (by norm_num) hnp (hnq.symm ▸ h3n) hpq'
  obtain ⟨_, ⟨z', hz', hzw, hzv'⟩⟩ := hacc _ hG2 σ 0 hκ0 _ w hnp hw hpw
  have hsub' : annulus (0 : Plane) (1 / 3) 1 ⊆ annulus 0 (1 / 3) (3 ^ n / 3) := fun w hw =>
    ⟨hw.1, hw.2.trans h3n⟩
  have hout := joinedIn_of_rebase hS0 ((hzw.mono (inter_subset_inter_left _ hsub')).trans hwq)
  rw [hSR, hST, mul_zero, smul_inv_smul₀ hS0.ne'] at hout
  have houtv := rebase_signAbove hS0 hzv'
  refine ⟨z, hz, z', hz', ⟨u, hu, hin⟩, ?_, ⟨q, ?_, ?_⟩, ?_⟩
  · rwa [mul_comm (R ^ γ)] at hinv
  · rw [hq, ← pow_add]
    congr 1
    lia
  · rwa [show (3 : ℝ) ^ (m + g + n) = 3 ^ n * 3 ^ (m + g) by
      rw [← pow_add]
      congr 1
      lia]
  · refine lt_of_le_of_lt ?_ houtv
    rw [mul_comm (S ^ γ)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hγ) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by lia)

/-- The conclusion of `ConcentricComparison.Stmt` for one stream and the centre `0`. -/
private def Compares {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (g : ℕ) (A C : ℝ) : Prop :=
  ∀ (K K' : ℕ → Set Plane) (M : Set Plane),
    (∀ i j, ∀ x ∈ K i, ∀ y ∈ K' j, (3 : ℝ) ^ (g + i + j) * ‖x - 0‖ ≤ ‖y - 0‖) →
    (∀ i, ∀ x ∈ K i, ∀ y ∈ M, (3 : ℝ) ^ (g + i) * ‖x - 0‖ ≤ ‖y - 0‖) →
    (∀ j, ∀ x ∈ M, ∀ y ∈ K' j, (3 : ℝ) ^ (g + j) * ‖x - 0‖ ≤ ‖y - 0‖) →
    ∀ E E' B : Set C(Plane, ℝ), IsLayered P ψ 0 K A E → IsLayered P ψ 0 K' A E' →
    MeasurableSet B → DependsOnInc 0 M (· ∈ B) →
      P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ E'} ≤ C * P.real {ω | ψ ω ∈ E ∩ E'} ∧
      P.real {ω | ψ ω ∈ E ∩ E' ∩ B} ≤
        C * P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ E'} * √(P.real {ω | ψ ω ∈ B})

/-- (6.20), proof of Proposition 6.1: the probability of both crossings is comparable to the product
of the probabilities of the two crossings. -/
private theorem both_events {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} {g' m n : ℕ} {A' C : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hcomp : Compares P ψ g' A' C)
    (hlay : ∀ s k p q : ℕ, p + q = 1 →
      IsLayered P ψ 0 (annulusLayers 0 (3 ^ s) k p q) A' (shortCross s k))
    (hPs : ∀ s k : ℕ, P.real {ω | ψ ω ∈ shortCross s k} = crossProb P ψ k 0) :
    crossProb P ψ m 0 * crossProb P ψ n 0 ≤
        C * P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
          crossingAt 0 (3 ^ (m + g' + 1)) (3 ^ n * 3 ^ (m + g' + 1)) 0} ∧
      P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
          crossingAt 0 (3 ^ (m + g' + 1)) (3 ^ n * 3 ^ (m + g' + 1)) 0} ≤
        C * crossProb P ψ m 0 * crossProb P ψ n 0 := by
  have hF1 : shortCross 0 m = crossingAt 0 1 (3 ^ m) 0 := by
    rw [shortCross, ite_eq_left (show 0 < m by lia), pow_zero, mul_one]
  have hF2 : shortCross (m + g' + 1) n =
      crossingAt 0 (3 ^ (m + g' + 1)) (3 ^ n * 3 ^ (m + g' + 1)) 0 := by
    rw [shortCross, ite_eq_left (show 0 < n by lia)]
  have hsep : ∀ i j, ∀ x ∈ annulusLayers 0 (3 ^ 0) m 0 1 i,
      ∀ y ∈ annulusLayers 0 (3 ^ (m + g' + 1)) n 1 0 j,
      (3 : ℝ) ^ (g' + i + j) * ‖x - 0‖ ≤ ‖y - 0‖ := by
    intro i j x hx y hy
    have hx' := hx.2.1
    have hy' := hy.1
    rw [one_mul, pow_zero, mul_one] at hx'
    rw [one_mul] at hy'
    refine le_trans ?_ hy'
    rw [show g' + i + j = g' + j + i by lia, pow_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hx' (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by lia)
  have h := hcomp _ _ ∅ hsep (fun _ _ _ y hy => absurd hy (notMem_empty y))
    (fun _ x hx => absurd hx (notMem_empty x)) _ _ univ (hlay 0 m 0 1 rfl)
    (hlay (m + g' + 1) n 1 0 rfl) .univ (fun _ _ _ => rfl)
  have hu : P.real {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1 := by simp
  rw [hPs, hPs, hF1, hF2, hu, Real.sqrt_one, mul_one] at h
  refine ⟨h.1, le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h.2⟩
  exact ⟨hω, mem_univ _⟩

/-- (6.21), proof of Proposition 6.1: the shorter annuli and the region of `𝒲` are compared. -/
private theorem bad_ends {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} {g' m n : ℕ} {A' C : ℝ}
    (hcomp : Compares P ψ g' A' C)
    (hlay : ∀ s k p q : ℕ, p + q = 1 →
      IsLayered P ψ 0 (annulusLayers 0 (3 ^ s) k p q) A' (shortCross s k))
    (hPs : ∀ s k : ℕ, P.real {ω | ψ ω ∈ shortCross s k} = crossProb P ψ k 0)
    {W : Set C(Plane, ℝ)} (hWm : MeasurableSet W)
    (hWd : DependsOnInc 0 (annulus 0 (3 ^ m / 3) (3 * 3 ^ (m + g' + 1))) (· ∈ W)) :
    P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
        crossingAt 0 (3 ^ (m + g' + 1)) (3 ^ n * 3 ^ (m + g' + 1)) 0 ∩ Wᶜ} ≤
      C * crossProb P ψ (m - (g' + 1)) 0 * crossProb P ψ (n - (g' + 1)) 0 *
        √(P.real {ω | ψ ω ∈ Wᶜ}) := by
  set g : ℕ := g' + 1 with hg
  rw [show m + g' + 1 = m + g by lia] at hWd ⊢
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hsep : ∀ i j, ∀ x ∈ annulusLayers 0 (3 ^ 0) (m - g) 0 1 i,
      ∀ y ∈ annulusLayers 0 (3 ^ (m + g + g)) (n - g) 1 0 j,
      (3 : ℝ) ^ (g' + i + j) * ‖x - 0‖ ≤ ‖y - 0‖ := by
    intro i j x hx y hy
    have hx' := hx.2.1
    have hy' := hy.1
    have hi := hx.2.2
    rw [one_mul, pow_zero, mul_one] at hx'
    rw [one_mul] at hy'
    refine le_trans ?_ hy'
    rw [show g' + i + j = g' + j + i by lia, pow_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hx' (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by lia)
  have hsepK : ∀ i, ∀ x ∈ annulusLayers 0 (3 ^ 0) (m - g) 0 1 i,
      ∀ y ∈ annulus (0 : Plane) (3 ^ m / 3) (3 * 3 ^ (m + g)),
      (3 : ℝ) ^ (g' + i) * ‖x - 0‖ ≤ ‖y - 0‖ := by
    intro i x hx y hy
    have hx' := hx.2.1
    have hi := hx.2.2
    rw [one_mul, pow_zero, mul_one] at hx'
    refine le_trans ?_ hy.1
    rw [pow_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hx' (by positivity)).trans ?_
    rw [← pow_add, le_div_iff₀ (by norm_num), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by lia)
  have hsepK' : ∀ j, ∀ x ∈ annulus (0 : Plane) (3 ^ m / 3) (3 * 3 ^ (m + g)),
      ∀ y ∈ annulusLayers 0 (3 ^ (m + g + g)) (n - g) 1 0 j,
      (3 : ℝ) ^ (g' + j) * ‖x - 0‖ ≤ ‖y - 0‖ := by
    intro j x hx y hy
    have hy' := hy.1
    rw [one_mul] at hy'
    refine le_trans ?_ hy'
    refine (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans (le_of_eq ?_)
    rw [← pow_succ', ← pow_add, ← pow_add]
    congr 1
    lia
  have h := (hcomp _ _ _ hsep hsepK hsepK' _ _ Wᶜ (hlay 0 (m - g) 0 1 rfl)
    (hlay (m + g + g) (n - g) 1 0 rfl) hWm.compl
    (fun f f' hff => congrArg Not (hWd f f' hff))).2
  rw [hPs, hPs] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  rintro ω ⟨⟨h1, h2⟩, h3'⟩
  refine ⟨⟨?_, ?_⟩, h3'⟩
  · unfold shortCross
    split
    · rw [pow_zero, mul_one]
      exact (CrossingEvents.proof 0 1 (3 ^ m) 0 one_pos (h3 m)).2.2.2 1 (3 ^ (m - g)) 0
        le_rfl (h3 _) (pow_le_pow_right₀ (by norm_num) (by lia)) le_rfl h1
    · exact mem_univ _
  · unfold shortCross
    split
    case isTrue hk =>
      have e : (3 : ℝ) ^ (n - g) * 3 ^ (m + g + g) = 3 ^ n * 3 ^ (m + g) := by
        rw [← pow_add, ← pow_add]
        congr 1
        lia
      exact (CrossingEvents.proof 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0 (by positivity)
        (le_mul_of_one_le_left (by positivity) (h3 n))).2.2.2 (3 ^ (m + g + g))
        (3 ^ (n - g) * 3 ^ (m + g + g)) 0 (pow_le_pow_right₀ (by norm_num) (by lia))
        (le_mul_of_one_le_left (by positivity) (h3 _)) e.le le_rfl h2
    case isFalse hk => exact mem_univ _

/-- The event with fixed end points, proof of Proposition 6.1. -/
private def fixedEnds (γ κ : ℝ) (m g n : ℕ) (p : (ℤˣ → Plane) × (ℤˣ → Plane))
    (W : Set C(Plane, ℝ)) : Set C(Plane, ℝ) :=
  {f | ∀ σ, GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) (3 ^ (m + g + n)) σ f
      ((3 : ℝ) ^ m • p.1 σ) ((3 : ℝ) ^ (m + g + 1) • p.2 σ)} ∩
    (W ∩ (crossingAt 0 1 (3 ^ m) 0 ∩ crossingAt 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0))

private theorem measurableSet_fixedEnds (γ κ : ℝ) (m g n : ℕ)
    (p : (ℤˣ → Plane) × (ℤˣ → Plane)) {W : Set C(Plane, ℝ)} (hW : MeasurableSet W) :
    MeasurableSet (fixedEnds γ κ m g n p W) := by
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  refine MeasurableSet.inter ?_ (hW.inter
    ((CrossingEvents.proof 0 1 (3 ^ m) 0 one_pos (h3 m)).2.1.inter
      (CrossingEvents.proof 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0 (by positivity)
        (le_mul_of_one_le_left (by positivity) (h3 n))).2.1))
  have h : {f : C(Plane, ℝ) | ∀ σ, GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) (3 ^ (m + g + n)) σ f
      ((3 : ℝ) ^ m • p.1 σ) ((3 : ℝ) ^ (m + g + 1) • p.2 σ)} =
      ⋂ σ, {f : C(Plane, ℝ) | GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) (3 ^ (m + g + n)) σ f
        ((3 : ℝ) ^ m • p.1 σ) ((3 : ℝ) ^ (m + g + 1) • p.2 σ)} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter]
  rw [h]
  exact .iInter fun σ => measurableSet_goodEnds _ _ _ _ _ _ _ _

/-- The joining shift, proof of Proposition 6.1: the inequality of Lemma 4.5 for the event with
fixed end points. -/
private theorem shift_bound {γ κ M ρ a Cs K : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (ha : 0 < a) (haγ : a ≤ γ) (hγ1 : γ ≤ 1) (hκ : 0 < κ)
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (hρκ : 3 * M * ρ ^ (a / 2) ≤ κ)
    (hshift : ∀ (F : C(Plane, ℝ)) (L : ℝ≥0), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      homSobolevSq (1 + γ) F ≤ L → ∀ B E T : Set C(Plane, ℝ), MeasurableSet B →
      MeasurableSet E → (∀ f, f + (F - .const _ (F 0)) ∈ E ↔ f ∈ E) → B ⊆ E →
      (∀ f ∈ B, f + (F - .const _ (F 0)) ∈ T) →
      P {ω | ψ ω ∈ B} ^ 2 ≤ ENNReal.ofReal (Real.exp (Cs * L)) *
        P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ T})
    {m g n : ℕ} (hg : 2 ≤ g)
    (hcurve : ∀ x y : ℤˣ → Plane, (∀ σ, ‖x σ‖ = 3 ^ m ∧ ‖y σ‖ = 3 ^ g * 3 ^ m) →
      ρ * 3 ^ m ≤ ‖x 1 - x (-1)‖ → ρ * (3 ^ g * 3 ^ m) ≤ ‖y 1 - y (-1)‖ →
      ∃ (H : C(Plane, ℝ)) (Γ : ℤˣ → ℝ → Plane), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        (∀ z, ‖z‖ ≤ 3 ^ m ∨ 3 ^ g * 3 ^ m ≤ ‖z‖ → H z = 0) ∧
        homSobolevSq (1 + γ) H ≤ ENNReal.ofReal K ∧
        ∀ σ, ContinuousOn (Γ σ) (Icc (3 ^ m) (3 ^ g * 3 ^ m)) ∧ Γ σ (3 ^ m) = x σ ∧
          Γ σ (3 ^ g * 3 ^ m) = y σ ∧ ∀ s ∈ Icc (3 ^ m : ℝ) (3 ^ g * 3 ^ m), ‖Γ σ s‖ = s ∧
            0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧ ∀ j ∈ Finset.Icc 1 g, 3 ^ (j - 1) * 3 ^ m ≤ s →
              s ≤ 3 ^ j * 3 ^ m → ρ * 3 ^ m ≤ ‖Γ σ s - x σ‖ →
              ρ * (3 ^ g * 3 ^ m) ≤ ‖Γ σ s - y σ‖ →
              2 * max M 1 * (3 ^ j * 3 ^ m) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s))
    {p : (ℤˣ → Plane) × (ℤˣ → Plane)} (hp1 : ∀ σ, ‖p.1 σ‖ = 1) (hp2 : ∀ σ, ‖p.2 σ‖ = 1 / 3)
    {G : Set C(Plane, ℝ)}
    (hBm : MeasurableSet (fixedEnds γ κ m g n p (goodW γ M G m g)))
    (hne : {ω | ψ ω ∈ fixedEnds γ κ m g n p (goodW γ M G m g)}.Nonempty) :
    P.real {ω | ψ ω ∈ fixedEnds γ κ m g n p (goodW γ M G m g)} ^ 2 ≤
      Real.exp (Cs * (K.toNNReal : ℝ)) *
        P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
          crossingAt 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0} *
        P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ (m + g + n)) 0} := by
  have hγ0 : 0 < γ := ha.trans_le haγ
  have hM0 : 0 < M := one_pos.trans_le hM
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hR' : (3 : ℝ) ^ g * 3 ^ m = 3 ^ (m + g) := by rw [← pow_add, add_comm]
  set B := fixedEnds γ κ m g n p (goodW γ M G m g) with hB
  set x : ℤˣ → Plane := fun σ => (3 : ℝ) ^ m • p.1 σ with hx
  set y : ℤˣ → Plane := fun σ => (3 : ℝ) ^ (m + g + 1) • p.2 σ with hy
  have h3norm : ∀ k : ℕ, ‖(3 : ℝ) ^ k‖ = 3 ^ k := fun k => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnx : ∀ σ, ‖x σ‖ = 3 ^ m := fun σ => by
    change ‖(3 : ℝ) ^ m • p.1 σ‖ = 3 ^ m
    rw [norm_smul, h3norm, hp1, mul_one]
  have hny : ∀ σ, ‖y σ‖ = 3 ^ (m + g) := fun σ => by
    change ‖(3 : ℝ) ^ (m + g + 1) • p.2 σ‖ = 3 ^ (m + g)
    rw [norm_smul, h3norm, hp2, pow_succ]
    ring
  have hfacts := fun (f : C(Plane, ℝ)) (hf : f ∈ B) =>
    ends_facts AnnulusNormFacts.proof ha haγ hγ1 hκ hM0 hρ hρ4 hρκ
      (m := m) (g := g) (by lia) hf.2.1.2.2 hnx hny hf.1
  obtain ⟨ω₀, hω₀⟩ := hne
  obtain ⟨_, _, hsepx, hsepy⟩ := hfacts _ hω₀
  obtain ⟨H, Γ, hHs, hHc, hH0, hHn, hΓ⟩ := hcurve x y (fun σ => ⟨hnx σ, hR'.symm ▸ hny σ⟩)
    hsepx (by rwa [hR'])
  have hH00 : H 0 = 0 := hH0 0 (Or.inl (by simp))
  have hadd : ∀ f : C(Plane, ℝ), f + (H - .const _ (H 0)) = f + H := fun f => by
    ext z
    simp [hH00]
  have hinc : ∀ (f : C(Plane, ℝ)) (z : Plane), ‖z‖ ≤ 3 ^ m ∨ 3 ^ g * 3 ^ m ≤ ‖z‖ →
      (f + H) z - (f + H) 0 = f z - f 0 := fun f z hz => by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hH0 z hz, hH00, add_zero, add_zero]
  have hE₁e := CrossingEvents.proof 0 1 (3 ^ m) 0 one_pos (h3 m)
  have hE₂e := CrossingEvents.proof 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0 (by positivity)
    (le_mul_of_one_le_left (by positivity) (h3 n))
  have hinv : ∀ f : C(Plane, ℝ), f + (H - .const _ (H 0)) ∈ crossingAt 0 1 (3 ^ m) 0 ∩
        crossingAt 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0 ↔
      f ∈ crossingAt 0 1 (3 ^ m) 0 ∩ crossingAt 0 (3 ^ (m + g)) (3 ^ n * 3 ^ (m + g)) 0 := by
    intro f
    rw [hadd]
    have h1 := hE₁e.2.2.1 (f + H) f fun z hz => hinc f z (Or.inl (by simpa using hz.2))
    have h2 := hE₂e.2.2.1 (f + H) f fun z hz =>
      hinc f z (Or.inr (hR'.symm ▸ by simpa using hz.1))
    exact and_congr (Iff.of_eq h1) (Iff.of_eq h2)
  have hjoin : ∀ f ∈ B, f + (H - .const _ (H 0)) ∈ crossingAt 0 1 (3 ^ (m + g + n)) 0 := by
    intro f hf
    rw [hadd]
    obtain ⟨hbx, hby, _, _⟩ := hfacts f hf
    exact join_crossings AnnulusNormFacts.proof hγ0 hM0 (n := n) hf.2.1.2.2 hf.1 hbx hby
      hH0 hΓ (by lia)
  have h := hshift H K.toNNReal hHs hHc hHn B _ (crossingAt 0 1 (3 ^ (m + g + n)) 0) hBm
    (hE₁e.2.1.inter hE₂e.2.1) hinv (fun f hf => hf.2.2) hjoin
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)) h
  rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1

end Compare

open Compare

/-- The lower bound of Proposition 6.1 (i). -/
theorem QuasiLower.proof_of (hR : CrossRatio.Stmt) : QuasiLower.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  obtain ⟨ξ, c, C, hξ, hc, hC, hcomp⟩ := ConcentricComparison.proof φ μ hφ hμ a b ha hb
  obtain ⟨g', hg', hgc⟩ := exists_separation hξ hc (2 * A) 3
  obtain ⟨D, hD0, hDdef⟩ : ∃ D : ℝ, 0 < D ∧ D = Real.exp (A * (1 + (g' + 1 : ℕ))) :=
    ⟨_, Real.exp_pos _, rfl⟩
  -- the number `η`, the finite sets and the bound `M`
  obtain ⟨η, hη0, hηdef⟩ : ∃ η : ℝ, 0 < η ∧ η = (2 * C ^ 2 * D ^ 2)⁻¹ ^ 2 / 3 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨κ, hκ, Z, Z', hZ, hZ', hacc⟩ := AccessList.proof φ μ hφ hμ a b ha hb η hη0
  obtain ⟨cN, CN, hcN, _, htail⟩ := NormTail.proof φ μ hφ hμ a b ha hb
  obtain ⟨v, hv0, hvlog⟩ : ∃ v : ℝ, 0 ≤ v ∧ Real.log ((g' + 1 : ℕ) / η) ≤ cN * v := by
    refine ⟨max 0 (Real.log ((g' + 1 : ℕ) / η) / cN), le_max_left _ _, ?_⟩
    rw [mul_comm]
    exact (div_le_iff₀ hcN).1 (le_max_right _ _)
  obtain ⟨M, hM1, hMv⟩ : ∃ M : ℝ, 1 ≤ M ∧ CN + v ≤ M :=
    ⟨max 1 (CN + v), le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨ρ, hρ0, hρ4, hρκ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 3 * M * ρ ^ (a / 2) ≤ κ := by
    have hq : 0 < κ / (3 * M) := div_pos hκ.1 (by positivity)
    have h0 : 0 < min (1 / 4) ((κ / (3 * M)) ^ (2 / a)) :=
      lt_min (by norm_num) (Real.rpow_pos_of_pos hq _)
    refine ⟨_, h0, min_le_left _ _, ?_⟩
    have h1 : min (1 / 4) ((κ / (3 * M)) ^ (2 / a)) ^ (a / 2) ≤ κ / (3 * M) := by
      refine (Real.rpow_le_rpow h0.le (min_le_right _ _) (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul hq.le, show 2 / a * (a / 2) = 1 by field_simp, Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨Cc, _, hcurve⟩ := CurveShift.proof a b ha hb
  obtain ⟨C', _, hcurve⟩ := hcurve ρ ⟨hρ0, hρ4⟩
  set b₀ : ℝ := min a (1 - b) with hb₀
  have hb₀0 : 0 < b₀ := lt_min ha (sub_pos.mpr hb)
  obtain ⟨Cs, hshift⟩ := StreamShift.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = C' * (max M 1 ^ 2 + max M 1 ^ 2) +
      Cc * ∑ _j ∈ Finset.Ioo 1 (g' + 1), max M 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ((ℤˣ → Plane) × (ℤˣ → Plane)),
      S = (Fintype.piFinset fun _ => Z) ×ˢ (Fintype.piFinset fun _ => Z') := ⟨_, rfl⟩
  obtain ⟨Q, hQ0, hQS⟩ : ∃ Q : ℝ, 0 < Q ∧ (S.card : ℝ) ≤ Q :=
    ⟨(S.card : ℝ) + 1, by positivity, by linarith⟩
  obtain ⟨E₀, hE₀0, hE₀⟩ : ∃ E₀ : ℝ, 0 < E₀ ∧ E₀ = Real.exp (Cs * (K₀.toNNReal : ℝ)) :=
    ⟨_, Real.exp_pos _, rfl⟩
  have hCf : 0 < 4 * Q ^ 2 * E₀ * C := by positivity
  refine ⟨4 * Q ^ 2 * E₀ * C, hCf, fun γ hγ Ω _ P _ ψ hψ m n hm hn => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨(min_le_left _ _).trans hγ.1, hγ.2.trans (by linarith [min_le_right a (1 - b)])⟩
  have hp := fun k => crossProb_nonneg P ψ k 0
  have hratio := hR γ hγ Ω P ψ hψ
  rcases eq_or_lt_of_le (mul_nonneg (hp m) (hp n)) with h0 | h0
  · rw [← h0]
    exact mul_nonneg hCf.le (hp _)
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  obtain ⟨G, hGm, hGd, hGacc, hGP⟩ := hacc γ hγ
  have hcomp' : Compares P ψ g' (2 * A) C :=
    hcomp γ hγ Ω P ψ hψ (2 * A) g' (by linarith) hg' hgc 0
  have hlay := isLayered_shortCross hφ hμ hγ' hψ (by linarith : 0 ≤ A) hratio
  have hPs := measureReal_shortCross hφ hμ hγ' hψ
  obtain ⟨hlow, hupp⟩ := both_events (m := m) (n := n) hm hn hcomp' hlay hPs
  -- (6.21)
  have hWm : MeasurableSet (goodW γ M G m (g' + 1)) := measurableSet_goodW hγ'.1 hGm m _
  have hX : ∀ j : ℕ, P {ω | ¬ annulusNorm γ j (ψ ω) ≤ ENNReal.ofReal M} ≤
      ENNReal.ofReal (η / (g' + 1 : ℕ)) := by
    intro j
    have h := htail γ hγ Ω P ψ hψ {(j : ℤ)} v hv0
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
    refine le_trans (measure_mono fun ω hω => ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · change ENNReal.ofReal (CN + v) < ∑ i ∈ {(j : ℤ)}, (1 + annulusNorm γ i (ψ ω)) ^ 2
      rw [Finset.sum_singleton]
      refine (ENNReal.ofReal_le_ofReal hMv).trans_lt ((not_le.1 hω).trans_le ?_)
      exact le_add_self.trans (le_self_pow₀ le_self_add two_ne_zero)
    · have hg0 : (0 : ℝ) < (g' + 1 : ℕ) / η := div_pos (by positivity) hη0
      refine (Real.exp_le_exp.2 (neg_le_neg hvlog)).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log hg0, inv_div]
  have hPW : P.real {ω | ψ ω ∈ (goodW γ M G m (g' + 1))ᶜ} ≤ 3 * η :=
    measureReal_compl_goodW hφ hμ hγ' hψ hGm hη0.le (hGP Ω P ψ hψ) m _ (Nat.succ_pos _) hX
  have hshort : ∀ k : ℕ, 1 ≤ k → crossProb P ψ (k - (g' + 1)) 0 ≤ D * crossProb P ψ k 0 := by
    intro k hk
    rw [hDdef]
    rcases le_or_gt (g' + 1) k with h | h
    · exact hratio k hk _ h
    rw [Nat.sub_eq_zero_of_le h.le, crossProb_zero]
    have h1 := hratio k hk k le_rfl
    rw [Nat.sub_self, crossProb_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hp k))
    have : (k : ℝ) ≤ (g' + 1 : ℕ) := by exact_mod_cast h.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hbad := bad_ends (m := m) (n := n) hcomp' hlay hPs hWm
    (goodW_dependsOn hγ'.1 hGd m (g' + 1))
  have hbad' : P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
      crossingAt 0 (3 ^ (m + g' + 1)) (3 ^ n * 3 ^ (m + g' + 1)) 0 ∩
        (goodW γ M G m (g' + 1))ᶜ} ≤
      crossProb P ψ m 0 * crossProb P ψ n 0 / (2 * C) := by
    have hsq : √(P.real {ω | ψ ω ∈ (goodW γ M G m (g' + 1))ᶜ}) ≤ (2 * C ^ 2 * D ^ 2)⁻¹ := by
      refine (Real.sqrt_le_sqrt hPW).trans_eq ?_
      rw [hηdef, mul_div_cancel₀ _ three_ne_zero, Real.sqrt_sq (by positivity)]
    have h1 : C * crossProb P ψ (m - (g' + 1)) 0 * crossProb P ψ (n - (g' + 1)) 0 ≤
        C * (D * crossProb P ψ m 0) * (D * crossProb P ψ n 0) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hshort m hm) hC.le) (hshort n hn) (hp _)
        (mul_nonneg hC.le (mul_nonneg hD0.le (hp m)))
    refine hbad.trans ((mul_le_mul h1 hsq (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hC.le (mul_nonneg hD0.le (hp m)))
        (mul_nonneg hD0.le (hp n)))).trans_eq ?_)
    have hC0 : C ≠ 0 := hC.ne'
    have hD' : D ≠ 0 := hD0.ne'
    field_simp
  -- the event `ℰ ∩ 𝒲` has at least half of the probability of `ℰ`
  rw [show m + g' + 1 = m + (g' + 1) by lia] at hlow hupp hbad'
  obtain ⟨PE, hPE⟩ : ∃ PE : ℝ, PE = P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
      crossingAt 0 (3 ^ (m + (g' + 1))) (3 ^ n * 3 ^ (m + (g' + 1))) 0} := ⟨_, rfl⟩
  rw [← hPE] at hlow hupp
  have hPE0 : 0 < PE := pos_of_mul_pos_right (h0.trans_le hlow) hC.le
  have hgood : PE / 2 ≤ P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
      crossingAt 0 (3 ^ (m + (g' + 1))) (3 ^ n * 3 ^ (m + (g' + 1))) 0 ∩
        goodW γ M G m (g' + 1)} := by
    have h1 : PE ≤ P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
          crossingAt 0 (3 ^ (m + (g' + 1))) (3 ^ n * 3 ^ (m + (g' + 1))) 0 ∩
            goodW γ M G m (g' + 1)} +
        P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
          crossingAt 0 (3 ^ (m + (g' + 1))) (3 ^ n * 3 ^ (m + (g' + 1))) 0 ∩
            (goodW γ M G m (g' + 1))ᶜ} := by
      rw [hPE]
      refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      by_cases h : ψ ω ∈ goodW γ M G m (g' + 1)
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    have h2 : crossProb P ψ m 0 * crossProb P ψ n 0 / (2 * C) ≤ PE / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- the end points are fixed
  have hcover : {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0 ∩
        crossingAt 0 (3 ^ (m + (g' + 1))) (3 ^ n * 3 ^ (m + (g' + 1))) 0 ∩
          goodW γ M G m (g' + 1)} ⊆
      ⋃ p ∈ S, {ω | ψ ω ∈ fixedEnds γ κ m (g' + 1) n p (goodW γ M G m (g' + 1))} := by
    rintro ω ⟨hE, hWω⟩
    have h := fun σ => exists_good_ends hγ'.1.le hκ.1 hGacc hm hn hE.1 hE.2 hWω.1 hWω.2.1 σ
    choose x hx y hy hxy using h
    refine mem_iUnion₂.2 ⟨(x, y), ?_, hxy, hWω, hE⟩
    rw [hSdef]
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 hx, Fintype.mem_piFinset.2 hy⟩
  have hsum := (hgood.trans (measureReal_mono hcover (measure_ne_top _ _))).trans
    (measureReal_biUnion_finset_le _ _)
  have hSne : S.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, Finset.sum_empty] at hsum
    linarith
  obtain ⟨p, hpS, hpB⟩ : ∃ p ∈ S, PE / (2 * Q) ≤
      P.real {ω | ψ ω ∈ fixedEnds γ κ m (g' + 1) n p (goodW γ M G m (g' + 1))} := by
    refine Finset.exists_le_of_sum_le hSne ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans ?_ hsum
    calc (S.card : ℝ) * (PE / (2 * Q)) ≤ Q * (PE / (2 * Q)) :=
          mul_le_mul_of_nonneg_right hQS (by positivity)
      _ = PE / 2 := by field_simp
  rw [hSdef] at hpS
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpS
  -- the shift which joins the two crossings
  have hreal := shift_bound (ρ := ρ) (a := a) (Cs := Cs) (K := K₀) (n := n) (G := G) (ψ := ψ) ha
    hγ.1 hγ'.2.le hκ.1 hM1 hρ0 hρ4 hρκ (hshift γ hγb Ω P ψ hψ) (g := g' + 1) (m := m)
    (by lia) (fun x y hxy hsx hsy => by
      rw [hK₀]
      obtain ⟨H, Γ, h1, h2, h3', h4, h5⟩ := hcurve γ hγ (g' + 1) (3 ^ m) (fun _ => max M 1)
        x y (by lia) (by positivity) (fun _ _ => le_max_right _ _) hxy hsx hsy
      exact ⟨H, Γ, h1, h2, h3', h4, fun σ => ⟨(h5 σ).1, (h5 σ).2.1, (h5 σ).2.2.1, fun s hs =>
        ⟨((h5 σ).2.2.2 s hs).1, ((h5 σ).2.2.2 s hs).2.1, fun j hj =>
          ((h5 σ).2.2.2 s hs).2.2 j (Finset.mem_Icc.1 hj)⟩⟩⟩)
    (p := p) (fun σ => hZ _ (Fintype.mem_piFinset.1 hp1 σ))
    (fun σ => hZ' _ (Fintype.mem_piFinset.1 hp2 σ))
    (measurableSet_fixedEnds _ _ _ _ _ _ hWm)
    (nonempty_of_measureReal_ne_zero
      ((show (0 : ℝ) < PE / (2 * Q) by positivity).trans_le hpB).ne')
  rw [← hE₀, ← hPE] at hreal
  have hTp : P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ (m + (g' + 1) + n)) 0} ≤
      crossProb P ψ (m + n) 0 := by
    have h1 : crossProb P ψ (m + (g' + 1) + n) 0 ≤ crossProb P ψ (m + n) 0 :=
      crossProb_anti CrossingEvents.proof P ψ (by lia) le_rfl
    refine le_of_eq_of_le ?_ h1
    rw [crossProb, ite_eq_right (by lia)]
  have hfin : PE ≤ 4 * Q ^ 2 * E₀ * crossProb P ψ (m + n) 0 := by
    have h1 : (PE / (2 * Q)) ^ 2 ≤ E₀ * PE * crossProb P ψ (m + n) 0 :=
      (pow_le_pow_left₀ (by positivity) hpB 2).trans (hreal.trans
        (mul_le_mul_of_nonneg_left hTp (mul_nonneg hE₀0.le hPE0.le)))
    rw [div_pow, div_le_iff₀ (by positivity), sq] at h1
    refine le_of_mul_le_mul_left ?_ hPE0
    linarith
  refine hlow.trans ((mul_le_mul_of_nonneg_left hfin hC.le).trans_eq ?_)
  ring

end PlanarASD
