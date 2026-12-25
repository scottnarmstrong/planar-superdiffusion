module

public import PlanarASD.Statements.Insertion.Sites
public import PlanarASD.Proofs.Topology.SeparationProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! One side of property (iii) of a ready site, proof of Proposition 10.1: the path
from `p₊` to the disk is followed to the circle of radius `2R`, joined there to a point where the
stream is large, and ends at a point of the net `𝒵`. The same lemma applied to `-f` gives the other
side. -/

public section

open MeasureTheory Set Metric
open scoped unitInterval

namespace PlanarASD.ReadyProof

/-- Components of the open sets of an annulus are joined by paths, §6.2. -/
private theorem joinedIn_of_mem_component {g : Plane → ℝ} (hg : Continuous g) {t : ℝ}
    {x z : Plane}
    (hz : z ∈ connectedComponentIn {v : Plane | (2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4) ∧ t < g v} x) :
    JoinedIn {v : Plane | (2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4) ∧ t < g v} x z := by
  set A := {v : Plane | (2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4) ∧ t < g v} with hA
  have hxA : x ∈ A := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  set Bn : Set Plane := {v | 2 ≤ dist v 0 ∧ dist v 0 ≤ 4} with hBn
  have hreg : IsRegion Bn := Or.inr (Or.inr ⟨0, 2, 4, two_pos, by norm_num, rfl⟩)
  have hAB : A ⊆ Bn := fun v hv => by
    rw [hBn, mem_ofPred_eq, dist_zero_right]
    exact hv.1
  set O : Set Bn := {v | t < g v} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const (hg.comp continuous_subtype_val)
  set C := connectedComponentIn A x with hC
  have hCA : C ⊆ A := connectedComponentIn_subset A x
  have hpre : IsPreconnected ((↑) ⁻¹' C : Set Bn) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (hCA.trans hAB)]
    exact isPreconnected_connectedComponentIn
  have hsub : ((↑) ⁻¹' C : Set Bn) ⊆ connectedComponentIn O ⟨x, hAB hxA⟩ :=
    hpre.subset_connectedComponentIn (mem_connectedComponentIn hxA) fun v hv => (hCA hv).2
  have hj := (RegionSpaces.proof.1 Bn hreg).2 O hOo ⟨x, hAB hxA⟩ ⟨z, hAB (hCA hz)⟩ (hsub hz)
  have hj' := hj.map (f := ((↑) : Bn → Plane)) continuous_subtype_val.continuousOn
  refine hj'.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  have hvO : v ∈ O := connectedComponentIn_subset _ _ hv
  have hvB : 2 ≤ dist (v : Plane) 0 ∧ dist (v : Plane) 0 ≤ 4 := v.2
  rw [dist_zero_right] at hvB
  exact ⟨hvB, hvO⟩

/-- The last passage of a path through the annulus `{2R ≤ |x - y| ≤ 4R}` before it first meets the
disk of radius `2R`. -/
private theorem exists_crossing_times (ρ : ℝ → Plane) (hρ : Continuous ρ) (y : Plane) {R : ℝ}
    (hR : 0 < R) (h0 : 4 * R < dist (ρ 0) y) (h1 : dist (ρ 1) y ≤ R) :
    ∃ t₄ t₂ : ℝ, 0 ≤ t₄ ∧ t₄ ≤ t₂ ∧ t₂ ≤ 1 ∧ dist (ρ t₄) y = 4 * R ∧ dist (ρ t₂) y = 2 * R ∧
      (∀ s ∈ Icc 0 t₂, 2 * R ≤ dist (ρ s) y) ∧ ∀ s ∈ Icc t₄ t₂, dist (ρ s) y ≤ 4 * R := by
  have hd : Continuous fun s => dist (ρ s) y := hρ.dist continuous_const
  set K := Icc (0 : ℝ) 1 ∩ {s | dist (ρ s) y ≤ 2 * R} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hd continuous_const)
  have hKne : K.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    rw [mem_ofPred_eq]
    linarith⟩
  set t₂ := sInf K with ht₂
  have h2 : t₂ ∈ K := hKc.sInf_mem hKne
  have hbefore : ∀ s, 0 ≤ s → s < t₂ → 2 * R < dist (ρ s) y := by
    intro s hs hst
    by_contra h
    exact absurd (csInf_le hKc.bddBelow (show s ∈ K from
      ⟨⟨hs, hst.le.trans h2.1.2⟩, not_lt.1 h⟩)) (not_le.2 hst)
  have h2eq : dist (ρ t₂) y = 2 * R := by
    refine le_antisymm h2.2 ?_
    have h02 : 2 * R ≤ dist (ρ 0) y := by linarith
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' h2.1.1 hd.continuousOn
      (show 2 * R ∈ Icc (dist (ρ t₂) y) (dist (ρ 0) y) from ⟨h2.2, h02⟩)
    rcases eq_or_lt_of_le hs.2 with h | h
    · subst h
      exact hse.symm.le
    · exact absurd hse (hbefore s hs.1 h).ne'
  have hfar : ∀ s ∈ Icc 0 t₂, 2 * R ≤ dist (ρ s) y := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, h2eq]
    · exact (hbefore s hs.1 h).le
  set K' := Icc (0 : ℝ) t₂ ∩ {s | 4 * R ≤ dist (ρ s) y} with hK'
  have hK'c : IsCompact K' := isCompact_Icc.inter_right (isClosed_le continuous_const hd)
  have hK'ne : K'.Nonempty := ⟨0, ⟨le_rfl, h2.1.1⟩, h0.le⟩
  set t₄ := sSup K' with ht₄
  have h4 : t₄ ∈ K' := hK'c.sSup_mem hK'ne
  have hafter : ∀ s, t₄ < s → s ≤ t₂ → dist (ρ s) y < 4 * R := by
    intro s hs hst
    by_contra h
    exact absurd (le_csSup hK'c.bddAbove (show s ∈ K' from
      ⟨⟨h4.1.1.trans hs.le, hst⟩, not_lt.1 h⟩)) (not_le.2 hs)
  have h4eq : dist (ρ t₄) y = 4 * R := by
    refine le_antisymm ?_ h4.2
    have h24 : dist (ρ t₂) y ≤ 4 * R := by rw [h2eq]; linarith
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' h4.1.2 hd.continuousOn
      (show 4 * R ∈ Icc (dist (ρ t₂) y) (dist (ρ t₄) y) from ⟨h24, h4.2⟩)
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [h]
      exact hse.le
    · exact absurd hse (hafter s h hs.2).ne
  refine ⟨t₄, t₂, h4.1.1, h4.1.2, h2.1.2, h4eq, h2eq, hfar, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h, h4eq]
  · exact (hafter s h hs.2).le

/-- Property (iii) of a ready site on the side `{f > b + w}`, proof of Proposition 10.1. -/
theorem side {d : SiteData} {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} (hd : d.Valid φ μ γ)
    {y p y₀ : Plane} {R b w : ℝ} {f : C(Plane, ℝ)} {B : Set Plane} (hR : 0 < R) (hw : 0 < w)
    (hent : EntersDisk d.ζ (rebase γ y R f))
    (hhol : ∀ x ∈ closedBall (0 : Plane) 2, ∀ x' ∈ closedBall (0 : Plane) 2,
      |rebase γ y R f x - rebase γ y R f x'| ≤ d.M₀ * ‖x - x'‖ ^ (γ / 2))
    (hγ : 0 ≤ γ) (hnear : |f y - b| ≤ d.ζ / 4 * R ^ γ) (hwR : w ≤ d.ζ / 16 * R ^ γ)
    (hpath : JoinedIn (B ∩ {x | b + w < f x}) p y₀) (hy₀ : dist y₀ y ≤ R)
    (hp : 4 * R < dist p y) (hB : closedBall y (4 * R) ⊆ B) :
    ∃ q ∈ d.Z,
      (∀ x ∈ closedBall y (2 * R) ∩ ball (y + R • q) (d.ρ₀ * R), d.ζ * R ^ γ < f x - b) ∧
      JoinedIn ((B ∩ {x | b + w < f x}) \ ball y (2 * R)) (y + R • q) p := by
  set g := rebase γ y R f with hg
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR _
  have hζ0 : 0 < d.ζ := hd.zeta.1
  have hρ0 : 0 < d.ρ₀ := hd.rho.1
  have hρ1 : d.ρ₀ ≤ 1 / 4 := hd.rho.2
  have hfg : ∀ x, f (y + R • x) = R ^ γ * g x + f y := by
    intro x
    have : g x = R ^ (-γ) * (f (y + R • x) - f y) := (rfl)
    rw [this, Real.rpow_neg hR.le, ← mul_assoc, mul_inv_cancel₀ hRγ.ne', one_mul]
    ring
  have hback : ∀ x : Plane, y + R • R⁻¹ • (x - y) = x := fun x => by
    rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  have hnorm : ∀ x : Plane, ‖R⁻¹ • (x - y)‖ = dist x y / R := fun x => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, inv_mul_eq_div]
  have hdist : ∀ v : Plane, dist (y + R • v) y = R * ‖v‖ := fun v => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  set t := R ^ (-γ) * (b + w - f y) with ht
  have htg : ∀ x, t < g x ↔ b + w < f (y + R • x) := by
    intro x
    rw [hfg, ht, Real.rpow_neg hR.le, inv_mul_lt_iff₀ hRγ]
    constructor <;> intro h <;> linarith
  have hnear' := abs_le.1 hnear
  have hζR : 0 < d.ζ * R ^ γ := mul_pos hζ0 hRγ
  have htζ : |t| ≤ d.ζ := by
    rw [ht, Real.rpow_neg hR.le, abs_mul, abs_inv, abs_of_pos hRγ, inv_mul_le_iff₀ hRγ, abs_le]
    constructor <;> linarith [hnear'.1, hnear'.2]
  -- the path, and its last passage through the annulus
  set ρ := hpath.somePath with hρ
  have hρm : ∀ s : ℝ, ρ.extend s ∈ B ∩ {x | b + w < f x} := by
    intro s
    obtain ⟨u, hu⟩ : ρ.extend s ∈ range ρ := by
      rw [← ρ.extend_range]
      exact mem_range_self s
    rw [← hu]
    exact hpath.somePath_mem u
  obtain ⟨t₄, t₂, h40, h42, h21, h4eq, h2eq, hfar, hclose⟩ :=
    exists_crossing_times ρ.extend ρ.continuous_extend y hR (by rwa [ρ.extend_zero])
      (by rwa [ρ.extend_one])
  set v : ℝ → Plane := fun s => R⁻¹ • (ρ.extend s - y) with hv
  have hvc : Continuous v := (ρ.continuous_extend.sub continuous_const).const_smul R⁻¹
  set A := {z : Plane | (2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4) ∧ t < g z} with hA
  have hvA : ∀ s ∈ Icc t₄ t₂, v s ∈ A := by
    intro s hs
    have h1 := hfar s ⟨h40.trans hs.1, hs.2⟩
    have h2 := hclose s hs
    refine ⟨?_, (htg _).2 ?_⟩
    · rw [hv]
      simp only [hnorm, le_div_iff₀ hR, div_le_iff₀ hR]
      exact ⟨h1, h2⟩
    · rw [hv]
      simp only [hback]
      exact (hρm s).2
  have h2v : ‖v t₂‖ = 2 := by
    rw [hv]
    simp only [hnorm, h2eq]
    field_simp
  have h4v : ‖v t₄‖ = 4 := by
    rw [hv]
    simp only [hnorm, h4eq]
    field_simp
  have hcomp : v t₄ ∈ connectedComponentIn A (v t₂) := by
    have hpre : IsPreconnected (v '' Icc t₄ t₂) := isPreconnected_Icc.image v hvc.continuousOn
    refine hpre.subset_connectedComponentIn (mem_image_of_mem v (right_mem_Icc.2 h42)) ?_
      (mem_image_of_mem v (left_mem_Icc.2 h42))
    rintro _ ⟨s, hs, rfl⟩
    exact hvA s hs
  obtain ⟨q₀, hq₀C, hq₀2, hq₀g⟩ := hent t htζ (v t₂) (v t₄) h2v (hvA t₂ (right_mem_Icc.2 h42)).2
    h4v hcomp
  obtain ⟨q, hqZ, harc⟩ := hd.net q₀ hq₀2
  have hqS := harc.target_mem
  have hq2 : ‖q‖ = 2 := hd.net_norm q hqZ
  have hq0q : dist q₀ q ≤ d.ρ₀ := by
    have := harc.source_mem.2
    rwa [mem_closedBall] at this
  -- the function is large near the arc
  have hbig : ∀ u : Plane, ‖u‖ ≤ 2 → dist u q ≤ d.ρ₀ → d.ζ * R ^ γ < f (y + R • u) - b := by
    intro u hu2 huq
    have h1 : ‖q₀ - u‖ ≤ 2 * d.ρ₀ := by
      rw [← dist_eq_norm]
      have := dist_triangle_right q₀ u q
      linarith
    have h2 := hhol q₀ (mem_closedBall_zero_iff.2 hq₀2.le) u (mem_closedBall_zero_iff.2 hu2)
    have h3 : d.M₀ * ‖q₀ - u‖ ^ (γ / 2) ≤ d.ζ := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith))
        (zero_le_one.trans hd.one_le_M₀)).trans hd.holder_rho
    have h4 : 3 * d.ζ < g u := by
      have := (abs_le.1 (h2.trans h3)).2
      linarith
    rw [hfg]
    have h5 := mul_lt_mul_of_pos_left h4 hRγ
    linarith [hnear'.1]
  have hwζ : w < d.ζ * R ^ γ := by linarith
  refine ⟨q, hqZ, fun x hx => ?_, ?_⟩
  · have hu : ‖R⁻¹ • (x - y)‖ ≤ 2 := by
      rw [hnorm, div_le_iff₀ hR]
      exact mem_closedBall.1 hx.1
    have huq : dist (R⁻¹ • (x - y)) q ≤ d.ρ₀ := by
      have h1 := mem_ball.1 hx.2
      have h2 : dist x (y + R • q) = R * dist (R⁻¹ • (x - y)) q := by
        conv_lhs => rw [← hback x]
        rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]
      rw [h2, mul_comm d.ρ₀] at h1
      exact (lt_of_mul_lt_mul_left h1 hR.le).le
    have := hbig _ hu huq
    rwa [hback] at this
  · set T := (B ∩ {x | b + w < f x}) \ ball y (2 * R) with hT
    have haff : Continuous fun u : Plane => y + R • u := by fun_prop
    have hinT : ∀ u : Plane, 2 ≤ ‖u‖ → ‖u‖ ≤ 4 → b + w < f (y + R • u) → y + R • u ∈ T := by
      intro u h2 h4 h
      refine ⟨⟨hB ?_, h⟩, ?_⟩
      · rw [mem_closedBall, hdist, mul_comm 4]
        exact mul_le_mul_of_nonneg_left h4 hR.le
      · rw [mem_ball, hdist, not_lt, mul_comm 2]
        exact mul_le_mul_of_nonneg_left h2 hR.le
    -- along the arc from `q` to `q₀`
    have j1 : JoinedIn T (y + R • q) (y + R • q₀) := by
      refine ((harc.symm.map haff.continuousOn).mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      have hu2 : ‖u‖ = 2 := mem_sphere_zero_iff_norm.1 hu.1
      have := hbig u hu2.le (mem_closedBall.1 hu.2)
      exact hinT u hu2.ge (by linarith) (by linarith)
    -- in the annulus from `q₀` to the point of the first meeting with the disk
    have j2 : JoinedIn T (y + R • q₀) (y + R • v t₂) := by
      have h1 := joinedIn_of_mem_component (map_continuous g) hq₀C
      have h2 := joinedIn_of_mem_component (map_continuous g)
        (show v t₂ ∈ connectedComponentIn A (v t₂) from
          mem_connectedComponentIn (hvA t₂ (right_mem_Icc.2 h42)))
      refine (((h1.symm.trans h2).map haff.continuousOn).mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact hinT u hu.1.1 hu.1.2 ((htg u).1 hu.2)
    -- back along the path
    have j3 : JoinedIn T (y + R • v t₂) p := by
      have e : y + R • v t₂ = ρ.extend t₂ := hback _
      rw [e]
      have hsub : ρ.extend '' Icc 0 t₂ ⊆ T := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨hρm s, ?_⟩
        rw [mem_ball, not_lt]
        exact hfar s hs
      have hpc : IsPathConnected (ρ.extend '' Icc 0 t₂) :=
        ((convex_Icc (0 : ℝ) t₂).isPathConnected (nonempty_Icc.2 (h40.trans h42))).image
          ρ.continuous_extend
      have h20 := h40.trans h42
      exact (hpc.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.2 h20)) p
        ⟨0, left_mem_Icc.2 h20, ρ.extend_zero⟩).mono hsub
    exact (j1.trans j2).trans j3

end PlanarASD.ReadyProof
