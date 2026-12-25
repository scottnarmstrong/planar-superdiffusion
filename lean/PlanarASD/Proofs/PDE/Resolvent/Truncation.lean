module

public import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.Step

/-! # Chain rule and truncations in `H¹₀(U)`

Tool for §12.1, "testing with `min(u,0)` and
`max(u-1,0)`". Also: a nonnegative function of `H¹₀` is a limit of nonnegative test functions. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

variable {U : Set Plane}

private theorem abs_sub_le_of_deriv {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {K : ℝ}
    (hK : ∀ t, |deriv G t| ≤ K) (s t : ℝ) : |G s - G t| ≤ K * |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := G) (s := Set.univ) (C := K)
    (fun x _ => hG.differentiable (by simp) x) (fun x _ => hK x) convex_univ (Set.mem_univ t)
    (Set.mem_univ s)
  simpa using this

/-- `(u, p)` is a limit in `L²(U) × L²(U)` of smooth functions with the property `Q`. -/
private structure Approx (U : Set Plane) (Q : (Plane → ℝ) → Prop) (u : Plane → ℝ)
    (p : Plane → Plane) : Prop where
  memLp : MemLp u 2 (volume.restrict U)
  gradMemLp : MemLp p 2 (volume.restrict U)
  smooth : ∀ φ, Q φ → ContDiff ℝ (⊤ : ℕ∞) φ
  approx : ∃ φ : ℕ → Plane → ℝ, (∀ n, Q (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

private theorem approx_of_isH10 {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) :
    Approx U (IsTest U) u p :=
  ⟨hu.memLp, hu.gradMemLp, fun _ h => h.contDiff, hu.approx⟩

/-- The chain rule, with approximation by compositions: if `φ n` approximate `(u, p)`, then a
subsequence of `G ∘ φ n` approximates `(G ∘ u, G' u • p)`. -/
private theorem approx_comp {Q : (Plane → ℝ) → Prop} {u : Plane → ℝ} {p : Plane → Plane}
    (hu : Approx U Q u p) {G : ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {K : ℝ} (hK : ∀ t, |deriv G t| ≤ K) :
    ∃ φ : ℕ → Plane → ℝ, (∀ n, Q (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => G (φ n x) - G (u x)) 2 (volume.restrict U)) atTop
        (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => ∇ (fun y => G (φ n y)) x - deriv G (u x) • p x) 2
        (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  obtain ⟨ns, hns, hae⟩ := exists_subseq_tendsto_ae h1
  have k1 := h1.comp hns.tendsto_atTop
  have k2 := h2.comp hns.tendsto_atTop
  have hG' : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have mu := hu.memLp.aestronglyMeasurable
  have mp := hu.gradMemLp.aestronglyMeasurable
  have mφ n := (hu.smooth _ (hφ n)).continuous.aestronglyMeasurable (μ := volume.restrict U)
  have mg n := (continuous_gradient (hu.smooth _ (hφ n))).aestronglyMeasurable (μ :=
        volume.restrict U)
  have lim (f : ℕ → ℝ≥0∞) (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => ENNReal.ofReal K * f n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hf (by simp)
  refine ⟨fun n => φ (ns n), fun n => hφ _, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim _ k1)
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hG.continuous.comp_aestronglyMeasurable (mφ _)).sub (hG.continuous.comp_aestronglyMeasurable
        mu)) (ae_of_all _ fun x => abs_sub_le_of_deriv hG hK _ _) 2
  · have a1 : Tendsto (fun n => eLpNorm (fun x => deriv G (φ (ns n) x) • (∇ (φ (ns n)) x - p x)) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim _ k2)
        (fun _ => zero_le) fun n => ?_
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hG'.comp_aestronglyMeasurable (mφ _)).smul ((mg _).sub mp)) (ae_of_all _ fun x => ?_) 2
      rw [Pi.smul_apply', norm_smul]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    have a2 : Tendsto (fun n => eLpNorm (fun x => (deriv G (φ (ns n) x) - deriv G (u x)) • p x) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_dominated (b := fun x => 2 * K * ‖p x‖)
        (fun n => ((hG'.comp_aestronglyMeasurable (mφ _)).sub
          (hG'.comp_aestronglyMeasurable mu)).smul mp) (hu.gradMemLp.norm.const_mul _)
        (fun n => ae_of_all _ fun x => ?_) ?_
      · rw [norm_smul]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        have := hK (φ (ns n) x)
        have := hK (u x)
        simp only [Real.norm_eq_abs]
        linarith
      · filter_upwards [hae] with x hx
        have := (((hG'.tendsto _).comp hx).sub_const (deriv G (u x))).smul_const (p x)
        simpa using this
    have a3 := a1.add a2
    rw [add_zero] at a3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a3
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le (by simp))
    congr 1; ext x : 1
    rw [gradient_comp (hu.smooth _ (hφ _)) hG]
    simp only [Pi.add_apply, smul_sub, sub_smul]
    abel

/-- Limits of the chain rule: `G n → g` and `(G n)' → g'` pointwise, with `|(G n)'| ≤ K`. The
approximating test functions can be taken of the form `G n ∘ φ`. -/
private theorem approx_comp_limit {Q : (Plane → ℝ) → Prop} {u : Plane → ℝ} {p : Plane → Plane}
    (hu : Approx U Q u p) {G : ℕ → ℝ → ℝ} (hG : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n))
    (h0 : ∀ n, G n 0 = 0) {K : ℝ}
    (hK : ∀ n t, |deriv (G n) t| ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (hg' : ∀ t, Tendsto (fun n => deriv (G n) t) atTop (𝓝 (g' t))) :
    MemLp (fun x => g (u x)) 2 (volume.restrict U) ∧
    MemLp (fun x => g' (u x) • p x) 2 (volume.restrict U) ∧
    ∃ φ : ℕ → Plane → ℝ, (∀ k, ∃ (n : ℕ) (χ : Plane → ℝ), Q χ ∧ φ k = fun x => G n (χ x)) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - g (u x)) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => ∇ (φ k) x - g' (u x) • p x) 2 (volume.restrict U)) atTop
        (𝓝 0) := by
  have mu := hu.memLp.aestronglyMeasurable
  have mp := hu.gradMemLp.aestronglyMeasurable
  have hle n t : |G n t| ≤ K * |t| := by
    simpa [h0] using abs_sub_le_of_deriv (hG n) (hK n) t 0
  have hgle t : |g t| ≤ K * |t| := le_of_tendsto (hg t).abs (Eventually.of_forall fun n => hle n t)
  have hgle' t : |g' t| ≤ K := le_of_tendsto (hg' t).abs (Eventually.of_forall fun n => hK n t)
  have m1 n : AEStronglyMeasurable (fun x => G n (u x)) (volume.restrict U) :=
    (hG n).continuous.comp_aestronglyMeasurable mu
  have m2 n : AEStronglyMeasurable (fun x => deriv (G n) (u x)) (volume.restrict U) :=
    ((hG n).continuous_deriv (by simp)).comp_aestronglyMeasurable mu
  have m1' : AEStronglyMeasurable (fun x => g (u x)) (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop m1 (ae_of_all _ fun x => hg _)
  have m2' : AEStronglyMeasurable (fun x => g' (u x)) (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop m2 (ae_of_all _ fun x => hg' _)
  have t1 : Tendsto (fun n => eLpNorm (fun x => G n (u x) - g (u x)) 2 (volume.restrict U)) atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_of_dominated (b := fun x => 2 * K * ‖u x‖) (fun n => (m1 n).sub m1')
      (hu.memLp.norm.const_mul _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (norm_sub_le _ _).trans ?_
      have := hle n (u x)
      have := hgle (u x)
      simp only [Real.norm_eq_abs]
      linarith
    · simpa using (hg (u x)).sub_const (g (u x))
  have t2 : Tendsto (fun n => eLpNorm (fun x => deriv (G n) (u x) • p x - g' (u x) • p x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_dominated (b := fun x => 2 * K * ‖p x‖)
      (fun n => ((m2 n).smul mp).sub (m2'.smul mp))
      (hu.gradMemLp.norm.const_mul _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [← sub_smul, norm_smul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      have := hK n (u x)
      have := hgle' (u x)
      simp only [Real.norm_eq_abs]
      linarith
    · simpa using ((hg' (u x)).smul_const (p x)).sub_const (g' (u x) • p x)
  have memg : MemLp (fun x => g (u x)) 2 (volume.restrict U) :=
    hu.memLp.of_le_mul (c := K) m1' (ae_of_all _ fun x => hgle _)
  have memg' : MemLp (fun x => g' (u x) • p x) 2 (volume.restrict U) := by
    refine hu.gradMemLp.of_le_mul (c := K) (m2'.smul mp) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hgle' _) (norm_nonneg _)
  obtain ⟨φ, hφ, k1, k2⟩ := exists_approx_of_tendsto
    (P := fun φ => ∃ (n : ℕ) (χ : Plane → ℝ), Q χ ∧ φ = fun x => G n (χ x)) (fun n => by
      obtain ⟨φ, hφ, k1, k2⟩ := approx_comp hu (hG n) (hK n)
      exact ⟨fun k x => G n (φ k x), fun k => ⟨n, φ k, hφ k, rfl⟩, k1, k2⟩) t1 t2
  exact ⟨memg, memg', φ, hφ, k1, k2⟩

private theorem isH10_comp_limit {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p)
    {G : ℕ → ℝ → ℝ} (hG : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G n)) (h0 : ∀ n, G n 0 = 0) {K : ℝ}
    (hK : ∀ n t, |deriv (G n) t| ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (hg' : ∀ t, Tendsto (fun n => deriv (G n) t) atTop (𝓝 (g' t))) :
    IsH10 U (fun x => g (u x)) (fun x => g' (u x) • p x) := by
  obtain ⟨m1, m2, φ, hφ, k1, k2⟩ := approx_comp_limit (approx_of_isH10 hu) hG h0 hK hg hg'
  refine isH10_of_approx m1 m2 (fun k => ?_) k1 k2
  obtain ⟨n, χ, hχ, h⟩ := hφ k
  rw [h]
  exact isTest_comp hχ (hG n) (h0 n)

/-- Truncation: `(u - c)⁺ ∈ H¹₀` for `c ≥ 0`, with the gradient `1_{u > c} p`. -/
theorem isH10_sub_posPart {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) {c : ℝ}
    (hc : 0 ≤ c) :
    IsH10 U (fun x => max (u x - c) 0) (fun x => (if c < u x then (1 : ℝ) else 0) • p x) := by
  obtain ⟨K, -, hK⟩ := exists_deriv_softPos_le
  exact isH10_comp_limit hu (contDiff_softPos c) (softPos_zero hc) (hK c) (tendsto_softPos c)
    (tendsto_deriv_softPos c)

/-- The positive part. -/
theorem isH10_posPart {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) :
    IsH10 U (fun x => max (u x) 0) (fun x => (if 0 < u x then (1 : ℝ) else 0) • p x) := by
  simpa using isH10_sub_posPart hu le_rfl

/-- The negative part. -/
theorem isH10_negPart {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) :
    IsH10 U (fun x => max (-u x) 0) (fun x => (if u x < 0 then (1 : ℝ) else 0) • -p x) := by
  simpa using isH10_posPart (isH10_neg hu)

/-- A nonnegative function of `H¹₀` is a limit of nonnegative test functions. The gradient `p` is
that of the positive part, `1_{w > 0} p`. -/
theorem exists_nonneg_approx {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r)
    (h0 : 0 ≤ᵐ[volume.restrict U] w) :
    ∃ φ : ℕ → Plane → ℝ, (∀ k, IsTest U (φ k) ∧ ∀ x, 0 ≤ φ k x) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - w x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => ∇ (φ k) x - (if 0 < w x then (1 : ℝ) else 0) • r x) 2
        (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_deriv_softPos_le
  obtain ⟨-, -, φ, hφ, k1, k2⟩ := approx_comp_limit (approx_of_isH10 hw) (contDiff_softPos 0)
    (softPos_zero le_rfl) (hK 0) (tendsto_softPos 0) (tendsto_deriv_softPos 0)
  refine ⟨φ, fun k => ?_, ?_, k2⟩
  · obtain ⟨n, χ, hχ, h⟩ := hφ k
    rw [h]
    exact ⟨isTest_comp hχ (contDiff_softPos 0 n) (softPos_zero le_rfl n),
      fun x => softPos_nonneg 0 n _⟩
  · refine k1.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply] at hx
    rw [sub_zero, max_eq_left hx]

/-- If `u ∈ H¹₀(U)` and `0 ≤ v ∈ H¹₀(V)` with `U ⊆ V`, then `(u - v)⁺ ∈ H¹₀(U)`. This is the test
function of the comparison of two squares (§12.1). -/
theorem isH10_sub_posPart_of_subset {V : Set Plane} (hUV : U ⊆ V) {u v : Plane → ℝ}
    {p q : Plane → Plane} (hu : IsH10 U u p) (hv : IsH10 V v q)
    (h0 : 0 ≤ᵐ[volume.restrict V] v) :
    IsH10 U (fun x => max (u x - v x) 0) (fun x => (if 0 < u x - v x then (1 : ℝ) else 0) •
      (p x - (if 0 < v x then (1 : ℝ) else 0) • q x)) := by
  obtain ⟨K, -, hK⟩ := exists_deriv_softPos_le
  obtain ⟨a, ha, a1, a2⟩ := hu.approx
  obtain ⟨b, hb, b1, b2⟩ := exists_nonneg_approx hv h0
  have hle := Measure.restrict_mono_set (volume : Measure Plane) hUV
  have mb : MemLp (fun x => (if 0 < v x then (1 : ℝ) else 0) • q x) 2 (volume.restrict V) :=
    (isH10_posPart hv).gradMemLp
  have zero_sub {E : Type} [NormedAddCommGroup E] {f g : ℕ → Plane → E}
      (h1 : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (𝓝 0))
      (h2 : Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict V)) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (f n - g n) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ => zero_le) fun n => ?_
    refine (eLpNorm_sub_le (by simp)).trans ?_
    gcongr
  have A : Approx U (fun φ => ∃ a b, IsTest U a ∧ IsTest V b ∧ (∀ x, 0 ≤ b x) ∧
      φ = fun x => a x - b x) (fun x => u x - v x)
      (fun x => p x - (if 0 < v x then (1 : ℝ) else 0) • q x) := by
    refine ⟨hu.memLp.sub (hv.memLp.mono_measure hle), hu.gradMemLp.sub (mb.mono_measure hle), ?_,
      fun n x => a n x - b n x, fun n => ⟨a n, b n, ha n, (hb n).1, (hb n).2, rfl⟩, ?_, ?_⟩
    · rintro φ ⟨a, b, ha, hb, -, rfl⟩
      exact ha.contDiff.sub hb.contDiff
    · refine (zero_sub a1 b1).congr fun n => ?_
      congr 1; ext x; simp only [Pi.sub_apply]; ring
    · refine (zero_sub a2 b2).congr fun n => ?_
      congr 1; ext x : 1
      have : ∇ (fun x => a n x - b n x) x = ∇ (a n) x - ∇ (b n) x := by
        ext i
        simp only [gradient_apply, PiLp.sub_apply]
        rw [fderiv_fun_sub ((ha n).contDiff.differentiable (by simp) x)
          ((hb n).1.contDiff.differentiable (by simp) x)]
        rfl
      rw [this]; simp only [Pi.sub_apply]; abel
  obtain ⟨m1, m2, φ, hφ, k1, k2⟩ := approx_comp_limit A (contDiff_softPos 0)
    (softPos_zero le_rfl) (hK 0) (tendsto_softPos 0) (tendsto_deriv_softPos 0)
  simp only [sub_zero] at m1 k1
  refine isH10_of_approx m1 m2 (fun k => ?_) k1 k2
  obtain ⟨n, χ, ⟨a, b, ha, hb, hb0, rfl⟩, h⟩ := hφ k
  have hs : Function.support (φ k) ⊆ Function.support a := by
    intro x hx hax
    refine hx ?_
    rw [h]
    change softPos 0 n (a x - b x) = 0
    rw [hax, softPos_eq_zero_of_le n (by linarith [hb0 x])]
  refine ⟨?_, ha.compact.mono hs, (closure_mono hs).trans ha.support⟩
  rw [h]
  exact (contDiff_softPos 0 n).comp (ha.contDiff.sub hb.contDiff)

end PlanarASD.Resolvent
