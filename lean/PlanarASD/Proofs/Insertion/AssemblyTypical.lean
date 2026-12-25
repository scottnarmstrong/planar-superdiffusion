module

public import PlanarASD.Statements.Insertion.Typical
public import PlanarASD.Statements.Section3.Counts
import PlanarASD.Proofs.Field.AssemblyBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Assembly of Lemma 10.5 (§10.4) from the statements on its four properties, and the
constant `c₁` of §10.1 from Proposition 3.2(iv). -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PlanarASD

/-- A constant that is subtracted from the function shifts the height of "accessible". -/
theorem isAccessible_sub_const (f : Plane → ℝ) (B : Set Plane) (p q : Plane) (w b c : ℝ)
    (Q : Set Plane) :
    IsAccessible (fun x => f x - c) B p q w b Q ↔ IsAccessible f B p q w (b + c) Q := by
  have h1 : {y | b + w < f y - c} = {y | b + c + w < f y} := by
    ext y; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have h2 : {y | f y - c < b - w} = {y | f y < b + c - w} := by
    ext y; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [IsAccessible, IsAccessible, h1, h2]

/-- The constant `c₁` of §10.1 and §10.5 exists. -/
theorem IsCountConstant.exists_of (hC : CountLower.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : IsCrossingExponent φ μ γ α) : ∃ c₁, IsCountConstant φ μ γ α c₁ := by
  obtain ⟨c₁, r₀, hc, hr, h⟩ := hC φ μ hφ hμ γ hγ α hα
  refine ⟨c₁, hc, r₀, hr, fun Ω _ P _ ψ hψ H hH hH1 hH2 r hr1 hr2 => ?_⟩
  refine (h Ω P ψ hψ H hH hH1 hH2 r hr1 hr2).2.trans (le_of_eq (congrArg P ?_))
  have e : (EuclideanSpace.single 0 (-1) : Plane) = -e₁ := by
    ext i; fin_cases i <;> simp [e₁]
  ext ω
  have key : ∀ Q : Set Plane,
      IsAccessible (ψ ω - .const _ (H ω) : C(Plane, ℝ)) (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0
        Q ↔ IsAccessible (ψ ω) (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) (H ω) Q := fun Q => by
    have := isAccessible_sub_const (ψ ω) (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (H ω) Q
    rwa [zero_add] at this
  simp only [mem_ofPred_eq, patternSet, key, e]
  rfl

/-- If each of four properties holds for most radii, then with probability at least `1 - L⁴` some
radius has all of them, proof of Lemma 10.5. -/
theorem MostRadii.exists_all {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ}
    {G₁ G₂ G₃ G₄ : ℝ → Ω → Prop} (h₁ : MostRadii P L G₁) (h₂ : MostRadii P L G₂)
    (h₃ : MostRadii P L G₃) (h₄ : MostRadii P L G₄) :
    P {ω | ¬ ∃ R ∈ siteRadii L, G₁ R ω ∧ G₂ R ω ∧ G₃ R ω ∧ G₄ R ω} ≤ ENNReal.ofReal (L ^ 4) := by
  have h0 : 0 ≤ L ^ 4 / 4 := by positivity
  have hsum : ENNReal.ofReal (L ^ 4 / 4) + (ENNReal.ofReal (L ^ 4 / 4) +
      (ENNReal.ofReal (L ^ 4 / 4) + ENNReal.ofReal (L ^ 4 / 4))) = ENNReal.ofReal (L ^ 4) := by
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add h0 (by positivity),
      ← ENNReal.ofReal_add h0 (by positivity)]
    congr 1; ring
  rw [← hsum]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    (add_le_add h₁ ((measure_union_le _ _).trans
      (add_le_add h₂ ((measure_union_le _ _).trans (add_le_add h₃ h₄))))))
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
  obtain ⟨n1, n2, n3, n4⟩ := hno
  have hfin : (siteRadii L).Finite := finite_of_ncard_pos (by omega)
  have hsub : siteRadii L ⊆ {R ∈ siteRadii L | ¬ G₁ R ω} ∪ ({R ∈ siteRadii L | ¬ G₂ R ω} ∪
      ({R ∈ siteRadii L | ¬ G₃ R ω} ∪ {R ∈ siteRadii L | ¬ G₄ R ω})) := by
    intro R hR
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, hR, true_and, not_or, not_not] at hn
    exact hω ⟨R, hR, hn⟩
  have c0 := ncard_le_ncard hsub ((hfin.sep _).union ((hfin.sep _).union
    ((hfin.sep _).union (hfin.sep _))))
  have c1 := ncard_union_le {R ∈ siteRadii L | ¬ G₁ R ω} ({R ∈ siteRadii L | ¬ G₂ R ω} ∪
      ({R ∈ siteRadii L | ¬ G₃ R ω} ∪ {R ∈ siteRadii L | ¬ G₄ R ω}))
  have c2 := ncard_union_le {R ∈ siteRadii L | ¬ G₂ R ω}
      ({R ∈ siteRadii L | ¬ G₃ R ω} ∪ {R ∈ siteRadii L | ¬ G₄ R ω})
  have c3 := ncard_union_le {R ∈ siteRadii L | ¬ G₃ R ω} {R ∈ siteRadii L | ¬ G₄ R ω}
  omega

/-- The support of a kernel lies in a disk `B_{A₀}`, §10.4. -/
theorem IsKernel.exists_support_radius {φ : Plane → ℝ} (hφ : IsKernel φ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ x, A₀ ≤ ‖x‖ → φ x = 0 := by
  obtain ⟨r, hr⟩ := hφ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Plane)
  refine ⟨max r 0 + 1, by positivity, fun x hx => ?_⟩
  by_contra h0
  have := hr (subset_tsupport φ h0)
  rw [mem_closedBall_zero_iff] at this
  linarith [le_max_left r 0]

/-- **Assembly of Lemma 10.5**, §10.4. -/
theorem TypicalRadius.proof_of (h1 : TypicalEntrance.Stmt) (h2 : TypicalHolder.Stmt)
    (h3 : TypicalReplaced.Stmt) (h4 : TypicalSmooth.Stmt) (hZ : CircleNet.Stmt) :
    TypicalRadius.Stmt := by
  intro φ μ _ hφ hμ A₀ hA₀ hsupp γ hγ
  obtain ⟨ζ, hζ, L1, hL1, H1⟩ := h1 φ μ hφ hμ γ hγ
  obtain ⟨M₀, hM₀, L2, hL2, H2⟩ := h2 φ μ hφ hμ γ hγ
  -- `ρ₀`
  obtain ⟨ρ₀, hρ₀, hρM⟩ : ∃ ρ₀ ∈ Ioc (0 : ℝ) (1 / 4), M₀ * (2 * ρ₀) ^ (γ / 2) ≤ ζ := by
    have hc : Continuous fun ρ : ℝ => M₀ * (2 * ρ) ^ (γ / 2) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
        fun _ => Or.inr (by linarith [hγ.1]))
    have ht := hc.tendsto 0
    simp only [mul_zero, Real.zero_rpow (by linarith [hγ.1] : γ / 2 ≠ 0)] at ht
    have hev := (ht.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _).eventually
      (gt_mem_nhds hζ.1)
    obtain ⟨ρ, h, h'⟩ := (hev.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    exact ⟨ρ, h', h.le⟩
  obtain ⟨l0, hl0, H3⟩ := h3 φ μ hφ hμ γ hγ ζ hζ.1
  -- `λ`
  obtain ⟨lam, hlam, hl⟩ : ∃ lam, IsTriadic lam ∧
      lam ≤ min l0 (min (1 / 27) (ρ₀ / 8 / A₀)) := by
    have hm : 0 < min l0 (min (1 / 27) (ρ₀ / 8 / A₀)) := by
      have := hρ₀.1; positivity
    exact ⟨_, (triadicFloor_spec hm).1, (triadicFloor_spec hm).2.1⟩
  have hl1 : lam ≤ l0 := hl.trans (min_le_left _ _)
  have hl2 : lam ≤ 1 / 27 := hl.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hl3 : A₀ * lam ≤ ρ₀ / 8 := by
    have := hl.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hA₀] at this; linarith
  obtain ⟨hmean, L3, hL3, H3⟩ := H3 lam hlam hl1 (by linarith) ρ₀ hρ₀
  obtain ⟨M₁, hM₁, L4, hL4, H4⟩ := h4 φ μ hφ hμ γ hγ A₀ hA₀ hsupp ρ₀ hρ₀ lam hlam hl2 hl3
  obtain ⟨Z, hZ1, hZ2⟩ := hZ ρ₀ hρ₀.1
  refine ⟨⟨A₀, ζ, M₀, ρ₀, lam, M₁, Z⟩, rfl, ⟨hA₀, hsupp, hζ, hM₀, hρ₀, hρM, hlam, hl2, hl3, hM₁,
    hmean, hZ1, hZ2⟩, min (min L1 L2) (min L3 L4), by positivity, ?_⟩
  intro Ω _ P _ W ψ Y hY L hL hLle y
  have G2 : L ≤ L2 := hLle.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the stream `ψ` has the same increments
  have hst : IsStream φ μ γ P fun ω => ψ ω - .const _ (ψ ω 0) :=
    ⟨W, hY.isonormal, hY.stream.stream_of_tilde hY.isonormal⟩
  have hreb : ∀ R ω, rebase γ y R (ψ ω - .const _ (ψ ω 0)) = rebase γ y R (ψ ω) := fun R ω => by
    ext x; simp [rebase]
  have B1 := H1 Ω P _ hst L hL (hLle.trans ((min_le_left _ _).trans (min_le_left _ _))) y
  have B2 := H2 Ω P _ hst L hL G2 y
  have B3 := H3 Ω P W ψ Y hY L hL (hLle.trans ((min_le_right _ _).trans (min_le_left _ _))) y
  have B4 := H4 Ω P W ψ Y hY L hL (hLle.trans ((min_le_right _ _).trans (min_le_right _ _))) y
  simp only [hreb] at B1 B2
  refine (measure_mono fun ω hω => ?_).trans (B1.exists_all B2 B3 B4)
  rintro ⟨R, hR, g1, g2, g3, g4⟩
  exact hω ⟨R, hR, g1, g2, g3, g4⟩

end PlanarASD
