module

public import PlanarASD.Statements.Background.Topology.Contours
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The pseudometric of the contours

Proof of `ContourDistance.Stmt` (§3.1; used in the proofs of Lemma 10.2 and Proposition 3.5).
-/

public section

open Set Topology

namespace PlanarASD

private theorem isCompact_closedRect (a b : Plane) : IsCompact (closedRect a b) := by
  have h : closedRect a b = (WithLp.toLp 2) '' (univ.pi fun i => Icc (a i) (b i)) := by
    ext x
    constructor
    · exact fun hx => ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1, (hx i).2⟩, WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨(hy i trivial).1, (hy i trivial).2⟩
  rw [h]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem convex_closedRect_aux (a b : Plane) : Convex ℝ (closedRect a b) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i = s * x i + t * y i := by simp
  rw [e]
  constructor
  · calc a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * x i + t * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i).1 hs)
        (mul_le_mul_of_nonneg_left (hy i).1 ht)
  · calc s * x i + t * y i ≤ s * b i + t * b i := add_le_add
          (mul_le_mul_of_nonneg_left (hx i).2 hs) (mul_le_mul_of_nonneg_left (hy i).2 ht)
      _ = b i := by rw [← add_mul, hst, one_mul]

/-- The numbers over which `contourDist` takes the infimum. -/
private def contourValues (f : Plane → ℝ) (B : Set Plane) (x y : Plane) : Set ℝ :=
  {m | ∃ E ⊆ B, IsCompact E ∧ IsConnected E ∧ x ∈ E ∧ y ∈ E ∧ m = osc f E}

private theorem contourDist_eq_sInf (f : Plane → ℝ) (B : Set Plane) (x y : Plane) :
    contourDist f B x y = sInf (contourValues f B x y) := rfl

private theorem bddBelow_contourValues (f : Plane → ℝ) (B : Set Plane) (x y : Plane) :
    BddBelow (contourValues f B x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨E, -, -, -, -, -, rfl⟩
  exact Metric.diam_nonneg

private theorem contourDist_le {f : Plane → ℝ} {B E : Set Plane} {x y : Plane} (hEB : E ⊆ B)
    (hE : IsCompact E) (hEc : IsConnected E) (hx : x ∈ E) (hy : y ∈ E) :
    contourDist f B x y ≤ osc f E :=
  csInf_le (bddBelow_contourValues f B x y) ⟨E, hEB, hE, hEc, hx, hy, rfl⟩

private theorem contourValues_nonempty (f : Plane → ℝ) {a b x y : Plane}
    (hx : x ∈ closedRect a b) (hy : y ∈ closedRect a b) :
    (contourValues f (closedRect a b) x y).Nonempty :=
  ⟨_, closedRect a b, Subset.rfl, isCompact_closedRect a b,
    ⟨⟨x, hx⟩, (convex_closedRect_aux a b).isPreconnected⟩, hx, hy, rfl⟩

/-- The properties of `contourDist` in a closed rectangle, §3.1. -/
theorem ContourDistance.proof : ContourDistance.Stmt := by
  intro a b f _ hf
  set B := closedRect a b with hB
  have hBk : IsCompact B := isCompact_closedRect a b
  have hbdd : ∀ {g : Plane → ℝ}, ContinuousOn g B → ∀ E ⊆ B, Bornology.IsBounded (g '' E) :=
    fun hg E hE => (hBk.image_of_continuousOn hg).isBounded.subset (image_mono hE)
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun a' b' hsub x hx y hy => ?_⟩
  · refine le_antisymm ?_ (le_csInf (contourValues_nonempty f hx hx) ?_)
    · refine (contourDist_le (singleton_subset_iff.2 hx) isCompact_singleton
        isConnected_singleton rfl rfl).trans (le_of_eq ?_)
      rw [osc, image_singleton, Metric.diam_singleton]
    · rintro _ ⟨E, -, -, -, -, -, rfl⟩
      exact Metric.diam_nonneg
  refine ⟨?_, ?_, fun E hE hEk hEc hxE hyE => contourDist_le hE hEk hEc hxE hyE, ?_, ?_, ?_⟩
  · rw [contourDist_eq_sInf, contourDist_eq_sInf]
    congr 1
    ext m
    constructor <;> rintro ⟨E, h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨E, h1, h2, h3, h5, h4, h6⟩
  · refine le_csInf (contourValues_nonempty f hx hy) ?_
    rintro _ ⟨E, hE, -, -, hxE, hyE, rfl⟩
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (hbdd hf E hE) (mem_image_of_mem f hxE)
      (mem_image_of_mem f hyE)
  · intro E hE hEc hxE hyE hconst
    have hcl : closure E ⊆ B := closure_minimal hE hBk.isClosed
    have h1 := contourDist_le (f := f) hcl (hBk.of_isClosed_subset isClosed_closure hcl)
      hEc.closure (subset_closure hxE) (subset_closure hyE)
    have h2 : f '' closure E ⊆ {f x} := by
      have hEq : EqOn f (fun _ => f x) (closure E) :=
        EqOn.of_subset_closure (fun z hz => hconst z hz) (hf.mono hcl) continuousOn_const
          subset_closure Subset.rfl
      rintro _ ⟨z, hz, rfl⟩
      exact hEq hz
    have h3 : osc f (closure E) = 0 :=
      Metric.diam_subsingleton (subsingleton_singleton.anti h2)
    refine le_antisymm (h3 ▸ h1) (le_csInf (contourValues_nonempty f hx hy) ?_)
    rintro _ ⟨F, -, -, -, -, -, rfl⟩
    exact Metric.diam_nonneg
  · intro z hz
    have key : ∀ m₁ ∈ contourValues f B x y, ∀ m₂ ∈ contourValues f B y z,
        contourDist f B x z ≤ m₁ + m₂ := by
      rintro _ ⟨E₁, h1, k1, c1, x1, y1, rfl⟩ _ ⟨E₂, h2, k2, c2, x2, y2, rfl⟩
      refine (contourDist_le (union_subset h1 h2) (k1.union k2)
        (IsConnected.union ⟨y, y1, x2⟩ c1 c2) (Or.inl x1) (Or.inr y2)).trans ?_
      rw [osc, image_union]
      exact Metric.diam_union' ⟨f y, mem_image_of_mem f y1, mem_image_of_mem f x2⟩
    have h1 : ∀ m₁ ∈ contourValues f B x y, contourDist f B x z - m₁ ≤ contourDist f B y z :=
      fun m₁ hm₁ => le_csInf (contourValues_nonempty f hy hz) fun m₂ hm₂ => by
        linarith [key m₁ hm₁ m₂ hm₂]
    have h2 : contourDist f B x z - contourDist f B y z ≤ contourDist f B x y :=
      le_csInf (contourValues_nonempty f hx hy) fun m₁ hm₁ => by linarith [h1 m₁ hm₁]
    linarith
  · intro g ε hg hfg
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hfg x hx)
    have key : ∀ {p q : Plane → ℝ}, ContinuousOn q B → (∀ z ∈ B, |p z - q z| ≤ ε) →
        contourDist p B x y ≤ contourDist q B x y + 2 * ε := by
      intro p q hq hpq
      have : contourDist p B x y - 2 * ε ≤ contourDist q B x y := by
        refine le_csInf (contourValues_nonempty q hx hy) ?_
        rintro _ ⟨E, hE, hEk, hEc, hxE, hyE, rfl⟩
        have h1 := contourDist_le (f := p) hE hEk hEc hxE hyE
        have h2 : osc p E ≤ osc q E + 2 * ε := by
          refine Metric.diam_le_of_forall_dist_le
            (add_nonneg Metric.diam_nonneg (by linarith)) ?_
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          have h3 : dist (q u) (q v) ≤ osc q E :=
            Metric.dist_le_diam_of_mem (hbdd hq E hE) (mem_image_of_mem q hu)
              (mem_image_of_mem q hv)
          have h4 := abs_le.1 (hpq u (hE hu))
          have h5 := abs_le.1 (hpq v (hE hv))
          rw [Real.dist_eq] at h3 ⊢
          have h6 := abs_le.1 h3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      linarith
    have h1 := key hg hfg
    have h2 := key (p := g) (q := f) hf fun z hz => by rw [abs_sub_comm]; exact hfg z hz
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hx' := hx
    have hy' := hy
    refine le_csInf (contourValues_nonempty f hx' hy') ?_
    rintro _ ⟨E, hE, hEk, hEc, hxE, hyE, rfl⟩
    exact contourDist_le (hE.trans hsub) hEk hEc hxE hyE

end PlanarASD
