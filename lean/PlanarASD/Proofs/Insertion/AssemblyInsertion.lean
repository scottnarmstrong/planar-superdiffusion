module

public import PlanarASD.Statements.Insertion.Conclusion
public import PlanarASD.Statements.Insertion.Shores
public import PlanarASD.Statements.Section3.Contours
public import PlanarASD.Statements.Section3.Counts
import PlanarASD.Proofs.Insertion.AssemblyRare
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Insertion.AssemblyTypical
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Assembly of Proposition 3.5. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

private theorem isCompact_closedRect (a b : Plane) : IsCompact (closedRect a b) := by
  obtain ⟨R, -, hR⟩ := closedRect_subset_closedBall a b
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset hR)
  have : closedRect a b = ⋂ i, {x : Plane | a i ≤ x i ∧ x i ≤ b i} := by
    ext x; simp [closedRect]
  rw [this]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous fun x : Plane => x i := by fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

private theorem meshCentre_mem {a : ℝ} (ha : 0 < a) (k : Fin 2 → ℤ) :
    meshCentre a k ∈ meshSquare a k := fun i => by simp; positivity

/-- A bounded set contains finitely many mesh squares of side `a`. -/
private theorem finite_meshSquares {G : Set Plane} (hG : Bornology.IsBounded G) {a : ℝ}
    (ha : 0 < a) :
    {k : Fin 2 → ℤ | meshSquare a k ⊆ G}.Finite := by
  obtain ⟨R, hR⟩ := hG.subset_closedBall 0
  refine (Set.finite_Icc (fun _ : Fin 2 => -(⌈R / a⌉ + 1)) fun _ => ⌈R / a⌉ + 1).subset
    fun k hk => ?_
  have h1 := hR (hk (meshCentre_mem ha k))
  rw [mem_closedBall_zero_iff] at h1
  have h2 : ∀ i, |(k i : ℝ) + 1 / 2| ≤ ⌈R / a⌉ := fun i => by
    have h3 := (PiLp.norm_apply_le (meshCentre a k) i).trans h1
    simp only [meshCentre, Real.norm_eq_abs, abs_mul, abs_of_pos ha] at h3
    refine le_trans ?_ (Int.le_ceil _)
    rwa [le_div_iff₀ ha, mul_comm]
  constructor <;> intro i <;> have h3 := abs_le.1 (h2 i)
  · have : (-(⌈R / a⌉ + 1) : ℝ) ≤ k i := by linarith [h3.1]
    exact_mod_cast this
  · have : (k i : ℝ) ≤ ⌈R / a⌉ + 1 := by linarith [h3.2]
    exact_mod_cast this

private theorem dist_le_two_mul {x y : Plane} {t : ℝ} (h : ∀ i, |x i - y i| ≤ t) :
    dist x y ≤ 2 * t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  nlinarith

/-- A connected set that meets `B` and its complement meets the boundary of `B`. -/
private theorem exists_mem_frontier {S B : Set Plane} (hS : IsPreconnected S)
    (h1 : (S ∩ B).Nonempty) (h2 : (S ∩ Bᶜ).Nonempty) : ∃ x ∈ S, x ∈ frontier B := by
  by_contra hno
  push Not at hno
  have hi : ∀ x ∈ S, x ∈ closure B → x ∈ interior B := fun x hx hc => by
    by_contra hn
    exact hno x hx ⟨hc, hn⟩
  obtain ⟨x, hx, hxB⟩ := h1
  obtain ⟨y, hy, hyB⟩ := h2
  obtain ⟨z, -, hz1, hz2⟩ := hS (interior B) (closure B)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ closure B)).imp (hi x hx) id)
    ⟨x, hx, hi x hx (subset_closure hxB)⟩
    ⟨y, hy, fun hc => hyB (interior_subset (hi y hy hc))⟩
  exact hz2 (subset_closure (interior_subset hz1))

/-- If `Q ⊆ V⁺` and the side is small, then `5Q` lies in `B` and contains neither `p₊` nor `p₋`,
proof of Proposition 3.5. -/
theorem RareData.Valid.five_mul {D : RareData} (hD : D.Valid) {a : ℝ} (ha : 0 < a)
    (hac : 6 * a < D.c) {k : Fin 2 → ℤ} (hk : meshSquare a k ⊆ D.Vp) :
    closedSquare (meshCentre a k) (5 * a) ⊆ D.B ∧ D.p ∉ closedSquare (meshCentre a k) (5 * a) ∧
      D.q ∉ closedSquare (meshCentre a k) (5 * a) := by
  have h1 := hk (meshCentre_mem ha k)
  rw [RareData.Vp, hD.isCompact.cthickening_eq_biUnion_closedBall hD.c_pos.le] at h1
  simp only [mem_iUnion, exists_prop] at h1
  obtain ⟨z, hz, hz'⟩ := h1
  rw [Metric.mem_closedBall] at hz'
  have hb : closedSquare (meshCentre a k) (5 * a) ⊆ Metric.ball z (2 * D.c) := fun y hy => by
    have h2 := dist_le_two_mul hy
    have h3 := dist_triangle y (meshCentre a k) z
    rw [Metric.mem_ball]
    linarith
  have hB : Metric.ball z (2 * D.c) ⊆ D.B := by
    by_contra hn
    obtain ⟨y, hy, hyB⟩ := not_subset.1 hn
    obtain ⟨x, hx, hxf⟩ := exists_mem_frontier (convex_ball z (2 * D.c)).isPreconnected
      ⟨z, Metric.mem_ball_self (by linarith [hD.c_pos]), hD.subset hz⟩ ⟨y, hy, hyB⟩
    have := hD.far z hz x (Or.inl hxf)
    rw [Metric.mem_ball, dist_comm] at hx
    linarith
  refine ⟨hb.trans hB, fun hp => ?_, fun hq => ?_⟩
  · have := hD.far z hz D.p (Or.inr (Or.inl rfl))
    have h2 := hb hp
    rw [Metric.mem_ball, dist_comm] at h2
    linarith
  · have := hD.far z hz D.q (Or.inr (Or.inr rfl))
    have h2 := hb hq
    rw [Metric.mem_ball, dist_comm] at h2
    linarith

/-- The conclusion of Proposition 10.1 for one function `f`. -/
def RareConclusion (γ α c₁ : ℝ) (D : RareData) (d₀ ω M : ℝ) (f : Plane → ℝ) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, IsTriadic a → a ≤ a₀ →
    ∃ E : Finset ℝ, (E.card : ℝ) ≤ a ^ (-ω) ∧ ∀ h : ℝ, |h| ≤ M →
      (∀ t ∈ E, 4 * (c₁ * a ^ γ) < |h - t|) →
      (∃ Γ : Set Plane, IsAccessibleContour D f h Γ ∧ d₀ ≤ Metric.diam Γ) →
      ∃ b : ℝ, |b - h| ≤ c₁ * a ^ γ / 2 ∧ ENNReal.ofReal (a ^ (-(2 - γ - α) + ω)) ≤
        ((accessibleIn D f (c₁ * a ^ γ) a b D.Vp).encard : ℝ≥0∞)

/-- The sum over the squares for one realization `f` and one small `a`, proof of Proposition 3.5. -/
theorem count_le (hOsc : OscAround.Stmt) {D : RareData} (hD : D.Valid) {f U : Plane → ℝ}
    {A η d₀ : ℝ} {𝒱 : Set ℝ} {h : ℝ → ℝ} {Γ Γ' : ℝ → Set Plane} (hf : ContinuousOn f D.B)
    (hU : ContinuousOn U D.B) (hF : IsContourFamily D f U A η d₀ 𝒱 h Γ Γ') {a w K : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hac : 6 * a < D.c) {J : Finset ℤ} {b : ℤ → ℝ}
    (hb : ∀ j ∈ J, ∀ v ∈ bandValues 𝒱 h w j, |h v - b j| ≤ w)
    (hQ : ∀ j ∈ J, ENNReal.ofReal K ≤ ((accessibleIn D f w a (b j) D.Vp).encard : ℝ≥0∞))
    {T : Finset (Fin 2 → ℤ)} (hT : ∀ k, k ∈ T ↔ meshSquare a k ⊆ D.Vp) {θ : Plane}
    (hθ : ∀ i, θ i ∈ Ico 0 a) :
    K * ∑ j ∈ J, Metric.diam (bandValues 𝒱 h w j) ^ 2 ≤
      ∑ k ∈ T, osc U (frontier (closedSquare (meshCentre a k + θ) (3 * a))) ^ 2 := by
  classical
  have h1 : ∀ k ∈ T, ∑ j ∈ J with k ∈ accessibleIn D f w a (b j) D.Vp,
      Metric.diam (bandValues 𝒱 h w j) ^ 2 ≤
        osc U (frontier (closedSquare (meshCentre a k + θ) (3 * a))) ^ 2 := fun k hk => by
    obtain ⟨h5, hp, hq⟩ := hD.five_mul ha hac ((hT k).1 hk)
    have hsub : closedSquare (meshCentre a k + θ) (3 * a) ⊆
        closedSquare (meshCentre a k) (5 * a) := fun x hx i => by
      have h2 := abs_le.1 (hx i)
      have h3 := hθ i
      rw [PiLp.add_apply] at h2
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    refine hOsc D f U A η d₀ 𝒱 h Γ Γ' hD hf hU hF _ (3 * a) w (meshSquare a k) (by positivity) hw
      (hsub.trans h5) (fun x hx i => ?_) (fun hx => hp (hsub hx)) (fun hx => hq (hsub hx)) _ b
      fun j hj => ?_
    · have h2 := abs_le.1 (hx i)
      have h3 := hθ i
      rw [PiLp.add_apply, abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      exact ⟨hj'.2, hb j hj⟩
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_comm' (t' := J) (s' := fun j => T.filter fun k =>
    k ∈ accessibleIn D f w a (b j) D.Vp) (by intro k j; simp only [Finset.mem_filter]; tauto),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : accessibleIn D f w a (b j) D.Vp =
      ((T.filter fun k => k ∈ accessibleIn D f w a (b j) D.Vp : Finset _) : Set _) := by
    ext k
    simp only [Finset.coe_filter, mem_ofPred_eq, hT]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  have h2 := hQ j hj
  rw [e, encard_coe_eq_coe_finsetCard] at h2
  rw [← ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simpa only [ENat.toENNReal_coe] using h2

/-- The bound of Proposition 3.5 for one realization `f` of the stream. The hypotheses on `f` hold
almost surely. -/
theorem carried_bound (hRat : RationalRectangle.Stmt) (hInn : InnerContours.Stmt)
    (hBand : BandSum.Stmt) (hOsc : OscAround.Stmt) (hGrid : GridSum.Stmt) {γ α c₁ s : ℝ}
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) {f : C(Plane, ℝ)}
    (hcomp : ∀ a b : Plane, (∀ i, (∃ s : ℚ, a i = s) ∧ (∃ s : ℚ, b i = s) ∧ a i < b i) →
      ∀ d : ℝ, 0 < d → ∃ n : ℕ, ∀ h : ℝ,
        (largeComponents (fun x : closedRect a b => f x.1) h d).encard ≤ n)
    (hrare : ∀ (a b p q : Fin 2 → ℚ) (n : ℕ) (T : Finset (Fin 2 → ℤ)) (c d₀ ω : ℚ) (M : ℕ),
      let D : RareData := ⟨WithLp.toLp 2 fun i => (a i : ℝ), WithLp.toLp 2 fun i => (b i : ℝ),
        WithLp.toLp 2 fun i => (p i : ℝ), WithLp.toLp 2 fun i => (q i : ℝ),
        ⋃ k ∈ T, meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k, c⟩
      D.Valid → (d₀ : ℝ) ∈ Ioo (0 : ℝ) 1 → (ω : ℝ) ∈ Ioo (0 : ℝ) 1 →
        RareConclusion γ α c₁ D d₀ ω M f)
    (hcar : HasCarried s f) : 2 - γ - α - γ ≤ 2 - 2 * s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, U, A, η, i, hab, hA, hη, hUd, hUc, hUs, hUi⟩ := hRat f s hcar
  obtain ⟨p, q, n, T, c, d₀, 𝒱, h, Γ, Γ', hpq, hD, hd₀, hF⟩ :=
    hInn f a b U A η i (fun j => (hab j).2.2) hA hη hUd (hcomp a b hab) hUi
  -- the numbers `ω` and `M`
  obtain ⟨ω, hω0, hω⟩ := exists_rat_btwn (show (0 : ℝ) <
    min 1 (min (γ * η) (2 - γ - α - γ - (2 - 2 * s))) from
      lt_min one_pos (lt_min (by positivity) (by linarith)))
  rw [lt_min_iff, lt_min_iff] at hω
  obtain ⟨hω1, hω2, hω3⟩ := hω
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedRect a b).exists_bound_of_continuousOn
    f.continuous.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_ge M₀
  have hhM : ∀ v ∈ 𝒱, |h v| ≤ M := fun v hv => by
    obtain ⟨x, hx⟩ := (hF.piece v hv).2.1.isConnected.nonempty
    have hx' := (hF.piece v hv).1 hx
    rw [← (hF.values v hv x hx').1]
    exact (hM₀ x (hF.subset v hv hx')).trans hM
  -- Proposition 10.1 for the rational data
  obtain ⟨a₁, ha₁, hR⟩ : RareConclusion γ α c₁
      ⟨a, b, p, q, ⋃ k ∈ T, meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k, c⟩ d₀ ω M f := by
    choose a' ha' using fun j => (hab j).1
    choose b' hb' using fun j => (hab j).2.1
    choose p' hp' using fun j => (hpq j).1
    choose q' hq' using fun j => (hpq j).2
    obtain rfl : a = WithLp.toLp 2 fun i => (a' i : ℝ) := by ext j; exact ha' j
    obtain rfl : b = WithLp.toLp 2 fun i => (b' i : ℝ) := by ext j; exact hb' j
    obtain rfl : p = WithLp.toLp 2 fun i => (p' i : ℝ) := by ext j; exact hp' j
    obtain rfl : q = WithLp.toLp 2 fun i => (q' i : ℝ) := by ext j; exact hq' j
    exact hrare a' b' p' q' n T c d₀ ω M hD hd₀ ⟨hω0, hω1⟩
  set D : RareData := ⟨a, b, p, q, ⋃ k ∈ T, meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k, c⟩ with hDdef
  obtain ⟨c₀, a₂, hc₀, ha₂, hB⟩ := hBand γ ω A η M c₁ 𝒱 h hγ hA hη hc₁ hω0 hω2 hF.volume_pos hhM
    hF.holder
  obtain ⟨C, hC, hG⟩ := hGrid s hs a b fun j => (hab j).2.2
  set N := (hsNormSq s (closedRect a b) U).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  -- the exponent of the contradiction
  set e := 2 - γ - α - γ - (2 - 2 * s) - ω with he
  have he0 : 0 < e := by linarith
  obtain ⟨a₃, ha₃, hsmall⟩ := exists_rpow_le he0 (ε := c₀ / (2 * (C * N + 1))) (by positivity)
  have hcpos : 0 < D.c := hD.c_pos
  -- a small triadic `a`
  obtain ⟨r, hr, hr0, hrle⟩ : ∃ r, IsTriadic r ∧ 0 < r ∧
      r ≤ min (min a₁ a₂) (min a₃ (D.c / 7)) := by
    have hm : 0 < min (min a₁ a₂) (min a₃ (D.c / 7)) := by positivity
    obtain ⟨⟨m, hm1⟩, hm2, -⟩ := triadicFloor_spec hm
    exact ⟨_, ⟨m, hm1⟩, by rw [hm1]; positivity, hm2⟩
  simp only [le_min_iff] at hrle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hrle
  have hw : 0 < c₁ * r ^ γ := by positivity
  obtain ⟨E, hE, hR⟩ := hR r hr l1
  obtain ⟨J, hJ1, hJ2⟩ := hB r ⟨hr0, l2⟩ E hE
  have hbj : ∀ j : ℤ, ∃ bj : ℝ, j ∈ J →
      (∀ v ∈ bandValues 𝒱 h (c₁ * r ^ γ) j, |h v - bj| ≤ c₁ * r ^ γ) ∧
      ENNReal.ofReal (r ^ (-(2 - γ - α) + ω)) ≤
        ((accessibleIn D f (c₁ * r ^ γ) r bj D.Vp).encard : ℝ≥0∞) := fun j => by
    by_cases hj : j ∈ J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    obtain ⟨v, ⟨hv, hvI⟩, hvE⟩ := hJ1 j hj
    obtain ⟨bj, hbj, hQ⟩ := hR (h v) (hhM v hv) hvE ⟨Γ' v, (hF.piece v hv).2⟩
    refine ⟨bj, fun _ => ⟨fun v' hv' => ?_, hQ⟩⟩
    have h1 := hv'.2
    simp only [heightBand, mem_Ico] at h1 hvI
    have h2 := abs_le.1 hbj
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, hvI.1, hvI.2, h2.1, h2.2]
  choose bj hbj using hbj
  -- the squares in `V⁺`
  have hfin := finite_meshSquares (G := D.Vp) (hD.isCompact.isBounded.cthickening) hr0
  have hT' : ∀ k, k ∈ hfin.toFinset ↔ meshSquare r k ⊆ D.Vp := fun k => hfin.mem_toFinset
  have hrc : 6 * r < D.c := by linarith
  obtain ⟨θ, hθ, hsum⟩ := hG U hUc hUs r hr0 hfin.toFinset fun k hk =>
    (hD.five_mul hr0 hrc ((hT' k).1 hk)).1
  have hcount := count_le hOsc hD f.continuous.continuousOn hUc hF hr0 hw hrc
    (K := r ^ (-(2 - γ - α) + ω)) (fun j hj => (hbj j hj).1)
    (fun j hj => (hbj j hj).2) hT' hθ
  have h1 : r ^ (-(2 - γ - α) + ω) * (c₀ * r ^ γ) ≤ C * r ^ (2 * s - 2) * N :=
    (mul_le_mul_of_nonneg_left hJ2 (by positivity)).trans (hcount.trans hsum)
  have h2 : r ^ (2 * s - 2) = r ^ e * (r ^ (-(2 - γ - α) + ω) * r ^ γ) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; rw [he]; ring
  have hX : 0 < r ^ (-(2 - γ - α) + ω) * r ^ γ := by positivity
  have h3 : c₀ ≤ C * N * r ^ e := by
    rw [h2] at h1
    refine le_of_mul_le_mul_right ?_ hX
    linarith
  have h4 := hsmall r hr0 l3
  have h5 : C * N * r ^ e ≤ (C * N + 1) * (c₀ / (2 * (C * N + 1))) := by
    have : 0 ≤ C * N := by positivity
    have h6 : 0 ≤ r ^ e := by positivity
    exact mul_le_mul (by linarith) h4 h6 (by linarith)
  have h6 : (C * N + 1) * (c₀ / (2 * (C * N + 1))) = c₀ / 2 := by
    have : C * N + 1 ≠ 0 := by positivity
    field_simp
  linarith

/-- **Assembly of Proposition 3.5**. -/
theorem Insertion.proof_of (hCount : CountLower.Stmt) (hRare : RareHeights.Stmt)
    (hComp : FiniteComponents.Stmt) (hRat : RationalRectangle.Stmt) (hInn : InnerContours.Stmt)
    (hBand : BandSum.Stmt) (hOsc : OscAround.Stmt) (hGrid : GridSum.Stmt) : Insertion.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα s hs Ω _ P _ ψ hψ hnot
  obtain ⟨c₁, hc₁⟩ := IsCountConstant.exists_of hCount hφ hμ hγ hα
  by_contra hcon
  refine hnot ?_
  have hrare : ∀ᵐ ω' ∂P, ∀ (a b p q : Fin 2 → ℚ) (n : ℕ) (T : Finset (Fin 2 → ℤ)) (c d₀ ω : ℚ)
      (M : ℕ),
      let D : RareData := ⟨WithLp.toLp 2 fun i => (a i : ℝ), WithLp.toLp 2 fun i => (b i : ℝ),
        WithLp.toLp 2 fun i => (p i : ℝ), WithLp.toLp 2 fun i => (q i : ℝ),
        ⋃ k ∈ T, meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k, c⟩
      D.Valid → (d₀ : ℝ) ∈ Ioo (0 : ℝ) 1 → (ω : ℝ) ∈ Ioo (0 : ℝ) 1 →
        RareConclusion γ α c₁ D d₀ ω M (ψ ω') := by
    simp only [ae_all_iff]
    intro a b p q n T c d₀ ω M hD hd₀ hω
    exact hRare φ μ hφ hμ γ hγ α hα c₁ hc₁ _ hD d₀ hd₀ ω hω M Ω P ψ hψ
  filter_upwards [hrare, hComp φ μ hφ hμ γ hγ Ω P ψ hψ] with ω' h1 h2 hcar
  exact hcon (carried_bound hRat hInn hBand hOsc hGrid hγ.1 hc₁.1 hs h2 h1 hcar)

end PlanarASD
