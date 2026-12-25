module

public import PlanarASD.Statements.Background.Topology.Families
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The weak maximum principle

Proof of `WeakMaximumPrinciple.Stmt` (proof of Proposition 9.2): the function
`u + η exp (λ x₀)` with `ν λ > sup |b|` has no maximum inside `W`, by the second derivative test
along the coordinate axes.
-/

public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace PlanarASD

/-- At a local maximum the second derivative is not positive. -/
private theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (hmax : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  push Not at h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y h1 h2
    exact le_antisymm h1 h2
  have h2 := heq.deriv.deriv_eq
  simp at h2
  linarith

/-- The first and second derivative of `u + η exp (λ x₀)` along a line, at a local maximum. -/
private theorem fderiv_at_perturbed_max {W : Set Plane} (hW : IsOpen W) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u W) {η l : ℝ} {w : Plane} (hw : w ∈ W)
    (hmax : IsLocalMax (fun x : Plane => u x + η * Real.exp (l * x 0)) w) (e : Plane) :
    fderiv ℝ u w e + η * (l * e 0) * Real.exp (l * w 0) = 0 ∧
      fderiv ℝ (fderiv ℝ u) w e e + η * (l * e 0) ^ 2 * Real.exp (l * w 0) ≤ 0 := by
  let p : ℝ → Plane := fun t => w + t • e
  have hp : ∀ t, HasDerivAt p e t := fun t => by
    have h := ((hasDerivAt_id t).smul_const e).const_add w
    rw [one_smul] at h
    exact h
  have hpc : Continuous p := by fun_prop
  have hp0 : p 0 = w := by simp [p]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ W :=
    hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hW.mem_nhds hw)
  have hexp : ∀ t, HasDerivAt (fun s => Real.exp (l * (p s) 0))
      (Real.exp (l * (p t) 0) * (l * e 0)) t := by
    intro t
    have h1 : HasDerivAt (fun s => (p s) 0) (e 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hp t)
    exact (h1.const_mul l).exp
  set f : ℝ → ℝ := fun t => u (p t) + η * Real.exp (l * (p t) 0) with hf
  set g : ℝ → ℝ := fun t => fderiv ℝ u (p t) e + η * (Real.exp (l * (p t) 0) * (l * e 0)) with hg
  have hfg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t := by
    refine hmem.mono fun t ht => ?_
    have hd : DifferentiableAt ℝ u (p t) :=
      (hu.contDiffAt (hW.mem_nhds ht)).differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hp t)).add ((hexp t).const_mul η)
  have hmax' : IsLocalMax f 0 := by
    have : IsLocalMax (fun x : Plane => u x + η * Real.exp (l * x 0)) (p 0) := by rwa [hp0]
    exact this.comp_continuous hpc.continuousAt
  have h0 : HasDerivAt f (g 0) 0 := hfg.self_of_nhds
  have h1 : g 0 = 0 := hmax'.hasDerivAt_eq_zero h0
  have hD : DifferentiableAt ℝ (fderiv ℝ u) w :=
    ((hu.contDiffAt (hW.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h2 : HasDerivAt g
      (fderiv ℝ (fderiv ℝ u) w e e + η * (Real.exp (l * (p 0) 0) * (l * e 0) * (l * e 0))) 0 := by
    have hD' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) w) (p 0) := by
      rw [hp0]; exact hD.hasFDerivAt
    have h3 := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0
      (hD'.comp_hasDerivAt 0 (hp 0))
    exact h3.add (((hexp 0).mul_const (l * e 0)).const_mul η)
  have h4 : deriv f =ᶠ[𝓝 0] g := hfg.mono fun t ht => ht.deriv
  have h5 := deriv_deriv_nonpos_of_isLocalMax hmax' h0.continuousAt
  rw [h4.deriv_eq, h2.deriv, hp0] at h5
  rw [hg] at h1
  simp only [hp0] at h1
  refine ⟨?_, ?_⟩
  · linear_combination h1
  · linear_combination h5

/-- The maximum of a solution over the closure is attained on the frontier. -/
private theorem exists_frontier_ge {W : Set Plane} (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u W) (huc : ContinuousOn u (closure W)) {ν : ℝ}
    (hν : 0 < ν) {b : Plane → Plane} (hb : ContinuousOn b (closure W))
    (heq : ∀ z ∈ W, ν * (∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) + fderiv ℝ u z (b z) = 0) :
    ∀ z ∈ W, ∃ w ∈ frontier W, u z ≤ u w := by
  intro z hz
  have hcl : IsCompact (closure W) := hWb.isCompact_closure
  have hfr : IsCompact (frontier W) := hcl.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨B, hB⟩ := hcl.exists_bound_of_continuousOn hb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z (subset_closure hz))
  set l : ℝ := B / ν + 1 with hl
  have hl0 : 0 < l := by positivity
  have hνl : B < ν * l := by
    have : ν * l = B + ν := by rw [hl]; field_simp
    linarith
  have hexpc : Continuous fun x : Plane => Real.exp (l * x 0) := by fun_prop
  obtain ⟨E, hE⟩ := hcl.exists_bound_of_continuousOn hexpc.continuousOn
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE z (subset_closure hz))
  -- the perturbed function has no maximum in `W`
  have key : ∀ η > 0, ∃ w ∈ frontier W, u z ≤ u w + η * E := by
    intro η hη
    obtain ⟨w, hw, hmax⟩ := hcl.exists_isMaxOn ⟨z, subset_closure hz⟩
      (huc.add (continuousOn_const.mul hexpc.continuousOn) :
        ContinuousOn (fun x => u x + η * Real.exp (l * x 0)) (closure W))
    have hwW : w ∉ W := by
      intro hwW
      have hloc : IsLocalMax (fun x : Plane => u x + η * Real.exp (l * x 0)) w :=
        hmax.isLocalMax (mem_of_superset (hW.mem_nhds hwW) subset_closure)
      have h := fderiv_at_perturbed_max hW hu hwW hloc
      have h00 := h (EuclideanSpace.single 0 1)
      have h11 := h (EuclideanSpace.single 1 1)
      simp only [PiLp.single_apply, ite_true, mul_one] at h00
      simp only [PiLp.single_apply, zero_ne_one, ite_false, mul_zero, zero_mul, add_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h11
      have hdec : b w = (b w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          + (b w 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp
      have hDb : fderiv ℝ u w (b w) = b w 0 * fderiv ℝ u w (EuclideanSpace.single 0 1)
          + b w 1 * fderiv ℝ u w (EuclideanSpace.single 1 1) := by
        conv_lhs => rw [hdec]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hpde := heq w hwW
      rw [Fin.sum_univ_two, hDb, h11.1] at hpde
      have h0 : fderiv ℝ u w (EuclideanSpace.single 0 1) = -(η * l * Real.exp (l * w 0)) := by
        linear_combination h00.1
      rw [h0] at hpde
      have hb0 : |b w 0| ≤ B := by
        have := PiLp.norm_apply_le (b w) 0
        rw [Real.norm_eq_abs] at this
        exact this.trans (hB w hw)
      have hpos : 0 < η * l * Real.exp (l * w 0) := by positivity
      have h1 : ν * (fderiv ℝ (fderiv ℝ u) w (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 0 1)
          + fderiv ℝ (fderiv ℝ u) w (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))
          ≤ ν * (-(η * l ^ 2 * Real.exp (l * w 0))) :=
        mul_le_mul_of_nonneg_left (by linarith [h00.2, h11.2]) hν.le
      have h2 : 0 < η * l * Real.exp (l * w 0) * (ν * l + b w 0) :=
        mul_pos hpos (by linarith [(abs_le.1 hb0).1])
      nlinarith
    have hwfr : w ∈ frontier W := by
      rw [hW.frontier_eq]; exact ⟨hw, hwW⟩
    refine ⟨w, hwfr, ?_⟩
    have h1 : u z + η * Real.exp (l * z 0) ≤ u w + η * Real.exp (l * w 0) :=
      hmax (subset_closure hz)
    have h2 : Real.exp (l * w 0) ≤ E := by
      have := hE w hw
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    have h4 : 0 ≤ η * Real.exp (l * z 0) := by positivity
    linarith
  obtain ⟨w₀, hw₀, -⟩ := key 1 one_pos
  obtain ⟨m, hm, hmax⟩ := hfr.exists_isMaxOn ⟨w₀, hw₀⟩ (huc.mono frontier_subset_closure)
  refine ⟨m, hm, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨w, hw, h⟩ := key (ε / (E + 1)) (div_pos hε (by linarith))
  have h1 : u w ≤ u m := hmax hw
  have h2 : ε / (E + 1) * E ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The weak maximum principle for `ν Δu + b·∇u = 0` in a bounded open set (proof of
Proposition 9.2). -/
theorem WeakMaximumPrinciple.proof : WeakMaximumPrinciple.Stmt := by
  intro W u ν b hW hWb hu huc hν hb heq z hz
  have heq' : ∀ w ∈ W, ν * (∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) w (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) + fderiv ℝ u w (b w) = 0 := by
    intro w hw
    have h := heq w hw
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ), inner_gradient_right] at h
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, EuclideanSpace.basisFun_apply, conj_trivial] using h
  refine ⟨?_, exists_frontier_ge hW hWb hu huc hν hb heq' z hz⟩
  have hneg : fderiv ℝ (fun x => -u x) = fun x => -fderiv ℝ u x := funext fun x => fderiv_fun_neg
  obtain ⟨w, hw, h⟩ := exists_frontier_ge hW hWb (u := fun x => -u x) hu.neg huc.neg hν hb
    (fun w hw => by
      have h := heq' w hw
      have h2 : fderiv ℝ (fun x => -fderiv ℝ u x) w = -fderiv ℝ (fderiv ℝ u) w := fderiv_fun_neg
      rw [hneg, h2]
      simp only [neg_apply, Finset.sum_neg_distrib]
      linear_combination -h) z hz
  exact ⟨w, hw, neg_le_neg_iff.1 h⟩

end PlanarASD
