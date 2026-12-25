module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Topology.Families
public import PlanarASD.Statements.Background.Topology.Paths
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Field.Stream
public import PlanarASD.Statements.Insertion.Sites
public import PlanarASD.Statements.Insertion.Squares
public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Insertion.AssemblyTypical
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Assembly of Proposition 10.1. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

private theorem IsTriadic.pos {r : ℝ} (h : IsTriadic r) : 0 < r := by
  obtain ⟨n, rfl⟩ := h; positivity

/-- (b) of the proof of Proposition 10.1: almost surely, for all small `a`, every lattice point of
every square that meets `V` has a typical radius. -/
theorem ae_typical (hS : SiteNumber.Stmt) {γ : ℝ} {d : SiteData} {V : Set Plane}
    (hV : Bornology.IsBounded V) {ω : ℝ} (hω : 0 < ω) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} {Y : Plane → ℝ → Ω → C(Plane, ℝ)} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (h : ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ y : Plane,
      P {ω | ¬ ∃ R ∈ siteRadii L, IsTypical d γ (rebase γ y R (ψ ω)) (zoom γ y R (Y y R ω))} ≤
        ENNReal.ofReal (L ^ 4)) :
    ∀ᵐ ω' ∂P, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, IsTriadic a → a ≤ a₀ →
      ∀ k : Fin 2 → ℤ, (meshSquare (siteScale ω a) k ∩ V).Nonempty →
      ∀ y ∈ meshSquare (siteScale ω a) k ∩ siteLattice (siteScale ω a),
        ∃ R ∈ siteRadii (siteScale ω a),
          IsTypical d γ (rebase γ y R (ψ ω')) (zoom γ y R (Y y R ω')) := by
  obtain ⟨L₁, hL₁, hN⟩ := hS V hV
  obtain ⟨a₁, ha₁, hsmall⟩ := exists_siteScale_le hω (lt_min hL₀ hL₁.1)
  let Bad : ℝ → Set Ω := fun a => ⋃ y ∈ (fun i : Site => i.2.1) '' sites V (siteScale ω a),
    {ω' | ¬ ∃ R ∈ siteRadii (siteScale ω a),
      IsTypical d γ (rebase γ y R (ψ ω')) (zoom γ y R (Y y R ω'))}
  have hB := ae_forall_small_triadic (P := P) Bad (C := 1) (s := ω / 4) (by positivity) ha₁
    fun a ha haa => by
      have hs := siteScale_spec (ω := ω) ha.pos
      set L := siteScale ω a with hL
      have hLpos : 0 < L := hs.1.pos
      have hle := hsmall a ha.pos haa
      obtain ⟨-, -, -, hcard⟩ := hN L hs.1 (hle.trans (min_le_right _ _))
      have hfin : (sites V L).Finite := by
        rw [← encard_ne_top_iff]
        intro htop
        rw [htop] at hcard
        exact absurd hcard (by simp)
      set F := (hfin.image fun i : Site => i.2.1).toFinset with hF
      have hFc : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (L ^ (-3 : ℝ)) := by
        refine le_trans ?_ hcard
        have h1 : ((fun i : Site => i.2.1) '' sites V L).encard ≤ (sites V L).encard :=
          encard_image_le _ _
        rw [(hfin.image _).encard_eq_coe_toFinset_card] at h1
        exact_mod_cast h1
      have e : Bad a = ⋃ y ∈ F, {ω' | ¬ ∃ R ∈ siteRadii L,
          IsTypical d γ (rebase γ y R (ψ ω')) (zoom γ y R (Y y R ω'))} := by
        simp only [Bad, hF, Finite.mem_toFinset, hL]
      rw [e]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ =>
        h L hs.1 (hle.trans (min_le_left _ _)) y).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_left hFc _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : L ^ (-3 : ℝ) * L ^ 4 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
        norm_num
      rw [this, one_mul]
      exact hs.2.1
  filter_upwards [hB] with ω' ⟨a₀, ha₀, hω'⟩
  -- `Θ_L` is not empty, so every lattice point belongs to a site
  refine ⟨min a₀ a₁, lt_min ha₀ ha₁, fun a ha haa k hk y hy => ?_⟩
  by_contra hno
  have hs := siteScale_spec (ω := ω) ha.pos
  have hle := hsmall a ha.pos (haa.trans (min_le_right _ _))
  obtain ⟨-, ⟨R, hR⟩, -, -⟩ := hN _ hs.1 (hle.trans (min_le_right _ _))
  refine hω' a ha (haa.trans (min_le_left _ _)) (mem_biUnion (x := y) ⟨(k, y, R), ⟨hk, hy, hR⟩, rfl⟩
    hno)

/-- The number of integers `n` with `|n w| ≤ N`, proof of Proposition 10.1. -/
theorem exists_heights {w N : ℝ} (hw : 0 < w) (hN : 0 ≤ N) :
    ∃ F : Finset ℤ, (∀ n : ℤ, |n * w| ≤ N → n ∈ F) ∧ (F.card : ℝ) ≤ 2 * (N / w) + 1 := by
  refine ⟨Finset.Icc (-⌊N / w⌋) ⌊N / w⌋, fun n hn => ?_, ?_⟩
  · rw [abs_le] at hn
    rw [Finset.mem_Icc]
    constructor
    · rw [neg_le, Int.le_floor]; push_cast
      rw [le_div_iff₀ hw]; linarith [hn.1]
    · rw [Int.le_floor, le_div_iff₀ hw]; exact hn.2
  · have h0 : 0 ≤ ⌊N / w⌋ := Int.floor_nonneg.2 (by positivity)
    have h1 := Int.floor_le (N / w)
    rw [Int.card_Icc]
    have e : ((⌊N / w⌋ + 1 - -⌊N / w⌋).toNat : ℤ) = 2 * ⌊N / w⌋ + 1 := by omega
    have e' : ((⌊N / w⌋ + 1 - -⌊N / w⌋).toNat : ℝ) = 2 * (⌊N / w⌋ : ℝ) + 1 := by exact_mod_cast e
    rw [e']; linarith

/-- (c) of the proof of Proposition 10.1: almost surely, for all small `a`, the event of Lemma 10.8
occurs for none of the heights `b ∈ w ℤ ∩ [-N, N]`. `Ev a b` is the event. -/
theorem ae_fewSites {γ ω c₁ N C a₁ : ℝ} {k : ℕ} (hγ : 0 < γ) (hω : 0 < ω) (hc₁ : 0 < c₁)
    (hN : 0 ≤ N) (hC : 0 < C) (ha₁ : 0 < a₁) (hk : 4 * γ / ω + 1 ≤ 3 * k / 10) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (Ev : ℝ → ℝ → Set Ω)
    (h : ∀ a, IsTriadic a → a ≤ a₁ → ∀ b,
      P (Ev a b) ≤ ENNReal.ofReal (C * siteScale ω a ^ (3 * k / 10 : ℝ))) :
    ∀ᵐ ω' ∂P, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, IsTriadic a → a ≤ a₀ →
      ∀ n : ℤ, |n * (c₁ * a ^ γ)| ≤ N → ω' ∉ Ev a (n * (c₁ * a ^ γ)) := by
  have hB := ae_forall_small_triadic (P := P)
    (fun a => ⋃ n ∈ {n : ℤ | |n * (c₁ * a ^ γ)| ≤ N}, Ev a (n * (c₁ * a ^ γ)))
    (C := (2 * (N / c₁) + 1) * C) (s := ω / 4) (by positivity) (lt_min ha₁ one_pos)
    fun a ha haa => by
      have ha0 := ha.pos
      have ha1 : a ≤ 1 := haa.trans (min_le_right _ _)
      have hs := siteScale_spec (ω := ω) ha0
      obtain ⟨F, hF, hFc⟩ := exists_heights (w := c₁ * a ^ γ) (by positivity) hN
      refine (measure_mono (biUnion_subset_biUnion_left
        (show {n : ℤ | |n * (c₁ * a ^ γ)| ≤ N} ⊆ (F : Set ℤ) from fun n hn => hF n hn))).trans ?_
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ =>
        h a ha (haa.trans (min_le_left _ _)) _).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hL : siteScale ω a ^ (3 * k / 10 : ℝ) ≤ a ^ (γ + ω / 4) := by
        refine (Real.rpow_le_rpow hs.1.pos.le hs.2.1 (by positivity)).trans ?_
        rw [← Real.rpow_mul ha0.le]
        refine Real.rpow_le_rpow_of_exponent_ge ha0 ha1 ?_
        have : ω / 4 * (4 * γ / ω + 1) = γ + ω / 4 := by field_simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      have hcard : (F.card : ℝ) ≤ (2 * (N / c₁) + 1) * a ^ (-γ) := by
        refine hFc.trans ?_
        have h1 : 1 ≤ a ^ (-γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha0 ha1
          (by linarith)
        have h2 : N / (c₁ * a ^ γ) = N / c₁ * a ^ (-γ) := by
          rw [Real.rpow_neg ha0.le]; field_simp
        rw [h2]; linarith
      have hLp := hs.1.pos
      calc (F.card : ℝ) * (C * siteScale ω a ^ (3 * k / 10 : ℝ))
          ≤ ((2 * (N / c₁) + 1) * a ^ (-γ)) * (C * a ^ (γ + ω / 4)) := by gcongr
        _ = (2 * (N / c₁) + 1) * C * (a ^ (-γ) * a ^ (γ + ω / 4)) := by ring
        _ = (2 * (N / c₁) + 1) * C * a ^ (ω / 4) := by
          rw [← Real.rpow_add ha0]; congr 2; ring
  filter_upwards [hB] with ω' ⟨a₀, ha₀, hω'⟩
  exact ⟨a₀, ha₀, fun a ha haa n hn hmem => hω' a ha haa (mem_biUnion (x := n) hn hmem)⟩

/-- `m / 2 ≥ a^(-D+ω)` for small `a`, where `D = 2 - γ - α ∈ [0, 2]`, proof of Proposition 10.1. -/
theorem exists_siteCount_ge {γ α ω c₁ : ℝ} (hD0 : 0 ≤ 2 - γ - α) (hD2 : 2 - γ - α ≤ 2)
    (hω : 0 < ω) (hc₁ : 0 < c₁) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      a ^ (-(2 - γ - α) + ω) ≤ siteCount c₁ γ α (siteScale ω a) a / 2 := by
  set D := 2 - γ - α with hD
  let κ : ℝ := (1 / 3) ^ (6 / 5 : ℝ) / 27
  have hκ : 0 < κ := by positivity
  obtain ⟨a₀, ha₀, h⟩ := exists_rpow_le (s := ω * (1 - 3 * D / 10)) (by nlinarith)
    (ε := c₁ / 2 * κ ^ D) (by positivity)
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  have hs := siteScale_spec (ω := ω) ha
  have h1 : κ * a ^ (3 * ω / 10 - 1) ≤ siteScale ω a ^ (6 / 5 : ℝ) / (27 * a) := by
    have h2 : (1 / 3 * a ^ (ω / 4)) ^ (6 / 5 : ℝ) ≤ siteScale ω a ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hs.2.2]) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha.le] at h2
    rw [le_div_iff₀ (by positivity), Real.rpow_sub ha, Real.rpow_one,
      show 3 * ω / 10 = ω / 4 * (6 / 5) by ring]
    refine le_trans (le_of_eq ?_) h2
    simp only [κ]; field_simp
  have h3 := Real.rpow_le_rpow (by positivity) h1 hD0
  rw [Real.mul_rpow hκ.le (by positivity), ← Real.rpow_mul ha.le] at h3
  have h4 : a ^ (-D + ω) = a ^ (ω * (1 - 3 * D / 10)) * a ^ ((3 * ω / 10 - 1) * D) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [h4, siteCount, ← hD]
  calc _ ≤ (c₁ / 2 * κ ^ D) * a ^ ((3 * ω / 10 - 1) * D) := by gcongr; exact h a ha haa
    _ = c₁ / 2 * (κ ^ D * a ^ ((3 * ω / 10 - 1) * D)) := by ring
    _ ≤ c₁ / 2 * (siteScale ω a ^ (6 / 5 : ℝ) / (27 * a)) ^ D := by gcongr
    _ = _ := by ring

/-- There are at most `2 L^(-3) ≤ a^(-ω)` intervals, proof of Proposition 10.1. -/
theorem exists_card_le {ω : ℝ} (hω : 0 < ω) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    2 * siteScale ω a ^ (-3 : ℝ) ≤ a ^ (-ω) := by
  obtain ⟨a₀, ha₀, h⟩ := exists_rpow_le (s := ω / 4) (by positivity) (ε := 1 / 54) (by norm_num)
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  have hs := siteScale_spec (ω := ω) ha
  have h1 : siteScale ω a ^ (-3 : ℝ) ≤ (1 / 3 * a ^ (ω / 4)) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2.2]) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha.le] at h1
  have e : (1 / 3 : ℝ) ^ (-3 : ℝ) = 27 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  rw [e] at h1
  have h2 : a ^ (ω / 4 * -3) = a ^ (ω / 4) * a ^ (-ω) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right (h a ha haa) (by positivity : 0 ≤ a ^ (-ω))
  linarith

/-- A crossing exponent is not negative, since `p_n ≤ 1`. -/
theorem IsCrossingExponent.nonneg {φ : Plane → ℝ} {μ : Measure ℝ} {γ α : ℝ}
    (h : IsCrossingExponent φ μ γ α) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) : 0 ≤ α := by
  obtain ⟨C, hC, h⟩ := h
  by_contra hα
  push Not at hα
  have hb : 1 < (3 : ℝ) ^ (-α) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hb
  have h1 := (h Ω P ψ hψ (n + 1) (by omega)).1.trans prob_le_one
  rw [ENNReal.ofReal_le_one] at h1
  have e : (3 : ℝ) ^ (-(α * ((n + 1 : ℕ) : ℝ))) = ((3 : ℝ) ^ (-α)) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [e, inv_mul_le_iff₀ hC, mul_one] at h1
  have := pow_le_pow_right₀ hb.le (Nat.le_succ n)
  rw [Nat.succ_eq_add_one] at this
  linarith

/-- A closed rectangle is bounded. -/
theorem closedRect_subset_closedBall (a b : Plane) :
    ∃ R : ℝ, 0 < R ∧ closedRect a b ⊆ Metric.closedBall 0 R := by
  have hc : Bornology.IsBounded (closedRect a b) := by
    refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : Plane))
      (r := √(∑ i, (|a i| + |b i|) ^ 2))) fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2
    · linarith [(hx i).1, neg_abs_le (a i), abs_nonneg (b i)]
    · linarith [(hx i).2, le_abs_self (b i), abs_nonneg (a i)]
  obtain ⟨R, hR⟩ := hc.subset_closedBall 0
  exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-- From the family `T` of the squares that meet `Γ`, at least half of which have the property `G`,
to at least `c₄ / L` separated squares with this property, proof of Proposition 10.1. -/
theorem exists_separated (hSep : SeparatedFamilies.Stmt) {L d₀ : ℝ} (hL : 0 < L)
    {T : Finset (Fin 2 → ℤ)} (hT : d₀ / (2 * L) ≤ T.card) {G : (Fin 2 → ℤ) → Prop}
    (hG : T.card ≤ 2 * {k ∈ (T : Set (Fin 2 → ℤ)) | G k}.ncard) :
    ∃ T' : Finset (Fin 2 → ℤ), IsSeparatedFamily L (T' : Set (Fin 2 → ℤ)) ∧
      d₀ / (4 * 81 ^ 2) / L ≤ T'.card ∧ ∀ k ∈ T', k ∈ T ∧ G k := by
  classical
  have e : {k ∈ (T : Set (Fin 2 → ℤ)) | G k} = ((T.filter G : Finset _) : Set (Fin 2 → ℤ)) := by
    ext k; simp
  rw [e, ncard_coe_finset] at hG
  obtain ⟨T', hT', hc, hs⟩ := hSep L hL (T.filter G)
  refine ⟨T', hs, ?_, fun k hk => Finset.mem_filter.1 (hT' hk)⟩
  have h1 : (T.card : ℝ) ≤ 2 * (81 ^ 2 * T'.card) := by exact_mod_cast hG.trans (by omega)
  have h2 : d₀ / (4 * 81 ^ 2) / L = d₀ / (2 * L) / (2 * 81 ^ 2) := by field_simp; ring
  rw [h2, div_le_iff₀ (by norm_num)]
  linarith

/-- **Assembly of Proposition 10.1**. -/
theorem RareHeights.proof_of (hTyp : TypicalRadius.Stmt) (hStab : StableSquares.Stmt)
    (hFew : FewSites.Stmt) (hNum : SiteNumber.Stmt) (hReady : ReadySite.Stmt)
    (hMeet : MeetingSquares.Stmt) (hSep : SeparatedFamilies.Stmt) (hNet : PathNets.Stmt)
    (hHol : StreamHolder.Stmt) (hPart : PartFieldExists.Stmt) (hDim : DimensionGtOne.Stmt) :
    RareHeights.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα c₁ hc₁ D hD d₀ hd₀ ω hω M Ω _ P _ ψ hψ
  have hα0 : 0 ≤ α := hα.nonneg hψ
  have hα1 : α < 1 - γ := hDim φ μ hφ hμ γ hγ α hα
  have hγ0 := hγ.1
  have hω0 := hω.1
  have hc0 := hc₁.1
  obtain ⟨W, hW, hψ⟩ := hψ
  -- the field `ψ̃` of the same noise
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Ω → C(Plane, ℝ), IsFieldOf (tildeKernel γ φ) W P ψ' := by
    obtain ⟨-, ⟨ψ', h⟩, -⟩ := hPart φ μ hφ hμ Ω P W hW γ hγ univ MeasurableSet.univ
    have e : partKernel univ (tildeKernel γ φ) = tildeKernel γ φ := by
      funext x; exact indicator_univ _
    exact ⟨ψ', e ▸ h⟩
  have hψψ' := hψ.ae_eqOn (hψ'.stream_of_tilde hW) (K := univ) fun _ _ => .rfl
  obtain ⟨A₀, hA₀, hsupp⟩ := hφ.exists_support_radius
  obtain ⟨d, -, hd, L₀, hL₀, hT⟩ := hTyp φ μ hφ hμ A₀ hA₀ hsupp γ hγ
  obtain ⟨Y, hY⟩ := IsSiteModel.exists_of hPart hφ hμ hγ hW hψ' d.lam d.ρ₀
  obtain ⟨C, Λ, hΛ⟩ := IsSiteNet.exists_of hNet hγ0
  have hV : Bornology.IsBounded D.V := hD.isCompact.isBounded
  -- (a), (b), (c) of the proof of Proposition 10.1, for all bounds `N` of the heights
  have hA : ∀ N : ℕ, _ := fun N =>
    hStab φ μ hφ hμ γ hγ C Λ hΛ D.V hV d₀ hd₀ ω hω c₁ N hc0 Ω P W ψ' hW hψ'
  have hB := ae_typical hNum hV hω0 hL₀ (hT Ω P W ψ' Y hY)
  obtain ⟨k, hk⟩ := exists_nat_ge ((4 * γ / ω + 1) * 10 / 3)
  obtain ⟨C', a₁, hC', ha₁, hF⟩ := hFew φ μ hφ hμ γ hγ α hα c₁ hc₁ d hd D hD ω hω
    (d₀ / (4 * 81 ^ 2)) k (div_pos hd₀.1 (by norm_num))
  have hC : ∀ N : ℕ, _ := fun N => ae_fewSites (N := N) hγ0 hω0 hc0 N.cast_nonneg hC' ha₁
    (by linarith) _ fun a ha haa b => hF Ω P W ψ' Y hY a ha haa (Λ (siteScale ω a)) b
  -- the Hoelder constant on `B`
  obtain ⟨R, hR, hBR⟩ := closedRect_subset_closedBall D.lo D.hi
  let ε : ℝ := min (γ / 100) (1 - γ)
  have hε : 0 < ε := lt_min (by positivity) (by linarith [hγ.2])
  have hε1 : ε ≤ γ / 100 := min_le_left _ _
  have hε2 : ε ≤ 1 - γ := min_le_right _ _
  obtain ⟨_, _, -, hH⟩ := hHol φ μ hφ hμ ε hε
  obtain ⟨H, -, hH, -⟩ := hH (γ - ε) γ (by linarith) (by linarith) (by linarith) Ω P ψ
    ⟨W, hW, hψ⟩ 0 R hR
  filter_upwards [hψψ', ae_all_iff.2 hA, hB, ae_all_iff.2 hC, hH] with ω' e1 e2 e3 e4 e5
  set s := ψ' ω' 0 with hs
  have hval : ∀ x, ψ ω' x = ψ' ω' x - s := fun x => e1 x (mem_univ x)
  obtain ⟨N, hN⟩ := exists_nat_ge (M + |s| + 1)
  obtain ⟨b1, hb1, e2⟩ := e2 N
  obtain ⟨b2, hb2, e3⟩ := e3
  obtain ⟨b3, hb3, e4⟩ := e4 N
  obtain ⟨b4, hb4, e6⟩ := hReady φ μ hφ hμ γ hγ c₁ hc0 d hd D hD ω hω (γ - ε)
    (H ω' * R ^ (γ - (γ - ε))) (by linarith) (by linarith)
  obtain ⟨b5, hb5, e7⟩ := exists_siteCount_ge (γ := γ) (α := α) (by linarith) (by linarith) hω0 hc0
  obtain ⟨b6, hb6, e8⟩ := exists_card_le hω0
  obtain ⟨L₁, hL₁, hN'⟩ := hNum D.V hV
  obtain ⟨b7, hb7, e9⟩ := exists_siteScale_le hω0 hL₁.1
  obtain ⟨b8, hb8, e10⟩ := exists_rpow_le hγ0 (ε := 1 / c₁) (by positivity)
  refine ⟨min (min (min b1 b2) (min b3 b4)) (min (min b5 b6) (min b7 b8)), by positivity,
    fun a ha haa => ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7, l8⟩ := haa
  have ha0 := ha.pos
  have hsc := siteScale_spec (ω := ω) ha0
  have hw : 0 < c₁ * a ^ γ := by positivity
  have hw1 : c₁ * a ^ γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (e10 a ha0 l8) hc0.le
    rwa [mul_one_div_cancel hc0.ne'] at this
  obtain ⟨-, -, -, hcard⟩ := hN' _ hsc.1 (e9 a ha0 l7)
  have hfin : (sites D.V (siteScale ω a)).Finite := by
    rw [← encard_ne_top_iff]
    intro htop
    rw [htop] at hcard
    exact absurd hcard (by simp)
  -- the exceptional heights, proof of Proposition 10.1
  classical
  let t₁ : Site → ℝ := fun i =>
    threshold D.B {D.p} (Metric.closedBall i.2.1 i.2.2) (ψ' ω') - s
  let t₂ : Site → ℝ := fun i =>
    thresholdBelow D.B {D.q} (Metric.closedBall i.2.1 i.2.2) (ψ' ω') - s
  refine ⟨hfin.toFinset.image t₁ ∪ hfin.toFinset.image t₂, ?_, ?_⟩
  · refine le_trans ?_ (e8 a ha0 l6)
    have h1 : (hfin.toFinset.card : ℝ) ≤ siteScale ω a ^ (-3 : ℝ) := by
      rw [hfin.encard_eq_coe_toFinset_card] at hcard
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsc.1.pos.le _), ENNReal.ofReal_natCast]
      exact_mod_cast hcard
    have h2 := (Finset.card_union_le (hfin.toFinset.image t₁) (hfin.toFinset.image t₂)).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
    have h3 : ((hfin.toFinset.image t₁ ∪ hfin.toFinset.image t₂).card : ℝ) ≤
        hfin.toFinset.card + hfin.toFinset.card := by exact_mod_cast h2
    linarith
  rintro h hhM hE ⟨Γ, hΓ, hΓd⟩
  -- the height `b = n w` for `ψ̃`
  set w := c₁ * a ^ γ with hwdef
  let n : ℤ := round ((h + s) / w)
  have hn : |n * w - (h + s)| ≤ w / 2 := by
    have := abs_sub_round ((h + s) / w)
    have e : (n * w - (h + s)) = -(((h + s) / w - n) * w) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hw]
    nlinarith [this]
  have hnN : |n * w| ≤ N := by
    have h1 := abs_add_le (n * w - (h + s)) (h + s)
    have h2 := abs_add_le h s
    rw [sub_add_cancel] at h1
    linarith
  have hΓ' : IsAccessibleContour D (ψ' ω') (h + s) Γ := by
    refine ⟨hΓ.isCompact, hΓ.isConnected, hΓ.subset, fun x hx => ?_, fun x hx Δ hΔ => ?_⟩
    · have := hΓ.eq x hx; rw [hval] at this; linarith
    · have h1 : {z | h < ψ ω' z} = {z | h + s < ψ' ω' z} := by
        ext z; simp only [mem_ofPred_eq, hval]; constructor <;> intro h <;> linarith
      have h2 : {z | ψ ω' z < h} = {z | ψ' ω' z < h + s} := by
        ext z; simp only [mem_ofPred_eq, hval]; constructor <;> intro h <;> linarith
      have := hΓ.access x hx Δ hΔ
      rwa [h1, h2] at this
  obtain ⟨T, hT1, hT2, hT3⟩ := hMeet Γ _ hΓ.isCompact hΓ.isConnected hsc.1.pos
  have hTV : ∀ k ∈ T, (meshSquare (siteScale ω a) k ∩ D.V).Nonempty := fun k hk =>
    ((hT1 k).1 hk).mono (inter_subset_inter_right _ hΓ.subset)
  have hTc : d₀ / (2 * siteScale ω a) ≤ T.card :=
    (div_le_div_of_nonneg_right hΓd (by have := hsc.1.pos; positivity)).trans hT3
  obtain ⟨T', hT'1, hT'2, hT'3⟩ := exists_separated hSep hsc.1.pos hTc
    (e2 a ha l1 n hnN T hT2 hTV hTc)
  have hmany : ENNReal.ofReal (siteCount c₁ γ α (siteScale ω a) a / 2) ≤
      ((accessibleIn D (ψ' ω') w a (n * w) D.Vp).encard : ℝ≥0∞) := by
    by_contra hlt
    refine e4 a ha l3 n hnN ⟨not_le.1 hlt, T', hT'1, hT'2, fun k hk => ?_⟩
    obtain ⟨hkT, hkS⟩ := hT'3 k hk
    refine e6 a ha l4 _ (ψ' ω') (fun y R => Y y R ω') (h + s) (n * w) Γ k (fun x hx y hy => ?_)
      hΓ' hn (fun i hi => ⟨?_, ?_⟩) ((hT1 k).1 hkT) hkS fun y hy => e3 a ha l2 k (hTV k hkT) y hy
    · have := e5 x (hBR hx) y (hBR hy)
      rwa [hval, hval, sub_sub_sub_cancel_right] at this
    · have := hE (t₁ i) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hi)))
      rwa [show h - t₁ i = h + s - threshold D.B {D.p} (Metric.closedBall i.2.1 i.2.2) (ψ' ω') by
        simp only [t₁]; ring] at this
    · have := hE (t₂ i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hi)))
      rwa [show h - t₂ i = h + s - thresholdBelow D.B {D.q} (Metric.closedBall i.2.1 i.2.2)
        (ψ' ω') by simp only [t₂]; ring] at this
  refine ⟨n * w - s, by rwa [show n * w - s - h = n * w - (h + s) by ring], ?_⟩
  refine (ENNReal.ofReal_le_ofReal (e7 a ha0 l5)).trans (hmany.trans (le_of_eq ?_))
  have hf : (ψ ω' : Plane → ℝ) = fun x => ψ' ω' x - s := funext hval
  simp only [accessibleIn, hf, isAccessible_sub_const, sub_add_cancel]

end PlanarASD
