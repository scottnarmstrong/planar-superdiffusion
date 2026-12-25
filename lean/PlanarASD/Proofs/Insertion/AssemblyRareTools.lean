module

public import PlanarASD.Defs.Sites
public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Topology.Paths
import PlanarASD.Proofs.Field.AssemblyBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tools for the assembly of Proposition 10.1: the scale `L`, the fields `Y_{y,R}`, the nets `Λ_S`
(§10.3), and the Borel-Cantelli lemma over the triadic numbers `a`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

theorem siteScale_spec {ω a : ℝ} (ha : 0 < a) : IsTriadic (siteScale ω a) ∧
    siteScale ω a ≤ a ^ (ω / 4) ∧ a ^ (ω / 4) < 3 * siteScale ω a :=
  triadicFloor_spec (Real.rpow_pos_of_pos ha _)

/-- `L` is small if `a` is small. -/
theorem exists_siteScale_le {ω : ℝ} (hω : 0 < ω) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → siteScale ω a ≤ L₀ := by
  refine ⟨L₀ ^ (4 / ω), by positivity, fun a ha h => (siteScale_spec ha).2.1.trans ?_⟩
  refine (Real.rpow_le_rpow ha.le h (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hL₀.le]
  have : 4 / ω * (ω / 4) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- A positive power of `a` is small if `a` is small. -/
theorem exists_rpow_le {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → a ^ s ≤ ε := by
  refine ⟨ε ^ s⁻¹, by positivity, fun a ha h => ?_⟩
  refine (Real.rpow_le_rpow ha.le h hs.le).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]

theorem measurableSet_replacedNoise (lam ρ₀ : ℝ) (y : Plane) (R : ℝ) :
    MeasurableSet (replacedNoise lam ρ₀ y R) := by
  have h1 : Measurable fun p : NoisePoint => (3 : ℝ) ^ p.1 :=
    (measurable_from_top (f := fun n : ℤ => (3 : ℝ) ^ n)).comp measurable_fst
  have h2 : Measurable physicalPoint :=
    (h1.mul (measurable_fst.comp measurable_snd)).smul (measurable_snd.comp measurable_snd)
  exact (measurableSet_le h1 measurable_const).inter (h2 measurableSet_ball)

/-- The fields of §10.4 exist for every noise. -/
theorem IsSiteModel.exists_of (hF : PartFieldExists.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NoiseSpace μ → Ω → ℝ} {ψ : Ω → C(Plane, ℝ)} (hW : IsIsonormal W P)
    (hψ : IsFieldOf (tildeKernel γ φ) W P ψ) (lam ρ₀ : ℝ) :
    ∃ Y : Plane → ℝ → Ω → C(Plane, ℝ), IsSiteModel φ μ γ lam ρ₀ P W ψ Y := by
  have h : ∀ y R, ∃ Y : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (replacedNoise lam ρ₀ y R) (shellKernel γ φ)) W P Y := fun y R => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (lam * R) (by norm_num : (1 : ℝ) < 3)
    refine (hF φ μ hφ hμ Ω P W hW γ hγ _ (measurableSet_replacedNoise lam ρ₀ y R)).2.2 n
      fun p hp => ?_
    have h1 : (3 : ℝ) ^ p.1 < (3 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]; exact hp.1.trans_lt hn
    exact ((zpow_lt_zpow_iff_right₀ (by norm_num)).1 h1).le
  choose Y hY using h
  exact ⟨Y, hW, hψ, hY⟩

/-- The nets of §10.3 exist, with one constant for all `L ≤ 1`. -/
theorem IsSiteNet.exists_of (hN : PathNets.Stmt) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (C : ℝ) (Λ : ℝ → Set Plane), ∀ L ∈ Ioc (0 : ℝ) 1, IsSiteNet γ C L (Λ L) := by
  obtain ⟨C, -, h⟩ := hN {x | 3 ≤ dist x (0 : Plane) ∧ dist x 0 ≤ 5}
    (Or.inr (Or.inr ⟨0, 3, 5, by norm_num, by norm_num, rfl⟩))
  have key : ∀ L : ℝ, ∃ Λ : Set Plane, L ∈ Ioc (0 : ℝ) 1 → IsSiteNet γ C L Λ := fun L => by
    by_cases hL : L ∈ Ioc (0 : ℝ) 1
    swap
    · exact ⟨∅, fun h => absurd h hL⟩
    have hL0 := hL.1
    have hdist : ∀ x y : Plane, dist (L • x) (L • y) = L * dist x y := fun x y => by
      rw [dist_smul₀, Real.norm_of_nonneg hL0.le]
    have hmem : ∀ x : Plane, x ∈ {x | 3 ≤ dist x (0 : Plane) ∧ dist x 0 ≤ 5} →
        L • x ∈ siteAnnulus 0 L := fun x hx => by
      have := hdist x 0
      rw [smul_zero] at this
      simp only [siteAnnulus, mem_ofPred_eq, this] at hx ⊢
      constructor <;> nlinarith [hx.1, hx.2]
    obtain ⟨N, hN1, hN2, hN3⟩ := h (L ^ (γ / 200))
      ⟨by positivity, Real.rpow_le_one hL0.le hL.2 (by positivity)⟩
    refine ⟨(fun x => L • x) '' (N : Set Plane), fun _ => ⟨N.finite_toSet.image _, ?_, ?_, ?_⟩⟩
    · have e : (L ^ (γ / 200))⁻¹ ^ 2 = L ^ (-(γ / 100)) := by
        rw [← Real.rpow_neg hL0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1; push_cast; ring
      rw [← e]
      refine le_trans ?_ hN2
      have := ncard_image_le (f := fun x : Plane => L • x) N.finite_toSet
      rw [ncard_coe_finset] at this
      exact_mod_cast this
    · rintro _ ⟨x, hx, rfl⟩
      exact hmem x (hN1 hx)
    · intro x hx
      have hx' : L⁻¹ • x ∈ {x | 3 ≤ dist x (0 : Plane) ∧ dist x 0 ≤ 5} := by
        have e := hdist (L⁻¹ • x) 0
        rw [smul_zero, smul_inv_smul₀ hL0.ne'] at e
        simp only [siteAnnulus, mem_ofPred_eq, e] at hx ⊢
        constructor
        · nlinarith [hx.1]
        · nlinarith [hx.2]
      obtain ⟨y, hy, c, hc⟩ := hN3 _ hx'
      refine ⟨L • y, ⟨y, hy, rfl⟩, (c.map (continuous_const_smul L)).cast
        (smul_inv_smul₀ hL0.ne' x).symm rfl, fun t => ?_⟩
      obtain ⟨hz1, hz2⟩ := hc t
      set z := c t with hz
      change L • z ∈ _
      refine ⟨hmem z hz1, ?_⟩
      have e := hdist z (L⁻¹ • x)
      rw [smul_inv_smul₀ hL0.ne'] at e
      rw [Metric.mem_closedBall] at hz2 ⊢
      change dist (L • z) x ≤ _
      rw [e, Real.rpow_add hL0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hz2 hL0.le
  choose Λ hΛ using key
  exact ⟨C, Λ, hΛ⟩

/-- The Borel-Cantelli lemma over the triadic `a`, with outer measures. -/
theorem ae_forall_small_triadic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Bad : ℝ → Set Ω) {C s a₁ : ℝ} (hs : 0 < s) (ha₁ : 0 < a₁)
    (h : ∀ a, IsTriadic a → a ≤ a₁ → P (Bad a) ≤ ENNReal.ofReal (C * a ^ s)) :
    ∀ᵐ ω ∂P, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, IsTriadic a → a ≤ a₀ → ω ∉ Bad a := by
  let u : ℕ → ℝ := fun n => (3 : ℝ) ^ (-(n : ℤ))
  let q : ℝ := (3 : ℝ) ^ (-s)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hu : ∀ n, u n ^ s = q ^ n := fun n => by
    simp only [u, q]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  let S : ℕ → Set Ω := fun n => {ω | u n ≤ a₁ ∧ ω ∈ Bad (u n)}
  have hS : ∀ n, P (S n) ≤ ENNReal.ofReal (|C| * q ^ n) := fun n => by
    by_cases hn : u n ≤ a₁
    · refine (measure_mono fun ω hω => hω.2).trans ((h _ ⟨_, rfl⟩ hn).trans ?_)
      rw [hu]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    · have : S n = ∅ := eq_empty_of_forall_notMem fun ω hω => hn hω.1
      simp [this]
  have hsum : ∑' n, P (S n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
    exact ((summable_geometric_of_lt_one hq0.le hq1).mul_left |C|).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨min (u N) (min 1 a₁), by positivity, ?_⟩
  rintro a ⟨m, rfl⟩ ham hbad
  have h1 : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (-(N : ℤ)) := ham.trans (min_le_left _ _)
  have h2 : (3 : ℝ) ^ m ≤ a₁ := ham.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  have e : u m.natAbs = (3 : ℝ) ^ m := by
    simp only [u]; congr 1; omega
  exact hN m.natAbs (by omega) ⟨by rw [e]; exact h2, by rw [e]; exact hbad⟩

end PlanarASD
