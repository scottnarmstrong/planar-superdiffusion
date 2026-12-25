module

public import PlanarASD.Defs.Carried
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! The deterministic part of the proof of Proposition 3.4: the limit of a sequence of
functions whose oscillation on every connected set is controlled by that of the stream. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD.ContoursAsm

/-- (9.17), proof of Proposition 3.4, for the functions `w j` on the square `B`. -/
@[expose] def UniformOsc (f : Plane → ℝ) (B : Set Plane) (w : ℕ → Plane → ℝ) (C η M : ℝ)
    (e : ℕ → ℝ) : Prop :=
  ∀ d ∈ Ioc (0 : ℝ) (1 / 3), ∀ K ⊆ B, IsCompact K → IsConnected K →
    (∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ d) → ∀ x ∈ K, ∀ y ∈ K, ∀ j,
      |w j x - w j y| ≤ C * d ^ η + C * d ^ (-M) * e j

variable {f : Plane → ℝ} {B : Set Plane} {w : ℕ → Plane → ℝ} {C η M : ℝ} {e : ℕ → ℝ}

/-- Proof of Proposition 3.4: points at a small distance lie in a small connected set. -/
theorem UniformOsc.near (h : UniformOsc f B w C η M e) (hf : Continuous f) (hB : IsCompact B)
    (hc : Convex ℝ B) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) (1 / 3)) : ∃ κ : ℝ, 0 < κ ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ κ → ∀ j, |w j x - w j y| ≤ C * d ^ η + C * d ^ (-M) * e j := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hB.uniformContinuousOn_of_continuous hf.continuousOn) d hd.1
  refine ⟨δ / 3, by positivity, fun x hx y hy hxy j => ?_⟩
  have hx' : x ∈ B ∩ Metric.closedBall x (δ / 3) := ⟨hx, Metric.mem_closedBall_self (by positivity)⟩
  refine h d hd _ inter_subset_left (hB.inter_right Metric.isClosed_closedBall)
    ⟨⟨x, hx'⟩, (hc.inter (convex_closedBall x _)).isPreconnected⟩ (fun a ha b hb => ?_) x hx' y
    ⟨hy, by rwa [Metric.mem_closedBall, dist_comm]⟩ j
  rw [← Real.dist_eq]
  refine (hu a ha.1 b hb.1 ?_).le
  have h1 := Metric.mem_closedBall.1 ha.2
  have h2 := Metric.mem_closedBall.1 hb.2
  linarith [dist_triangle_right a b x]

/-- The functions vary by a bounded amount on `B`, by a chain of points. -/
theorem UniformOsc.bounded (h : UniformOsc f B w C η M e) (hf : Continuous f) (hB : IsCompact B)
    (hc : Convex ℝ B) (hC : 0 ≤ C) {e₀ : ℝ} (he : ∀ j, e j ≤ e₀) : ∃ R : ℝ, 0 ≤ R ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ j, |w j x - w j y| ≤ R := by
  obtain ⟨κ, hκ, hn⟩ := h.near hf hB hc ⟨by norm_num, le_rfl⟩
  obtain ⟨n, hn1⟩ := exists_nat_gt (Metric.diam B / κ)
  have hn0 : (0 : ℝ) < n := (div_nonneg Metric.diam_nonneg hκ.le).trans_lt hn1
  set D : ℝ := C * (1 / 3) ^ η + C * (1 / 3) ^ (-M) * max e₀ 0
  have hD : 0 ≤ D := by positivity
  refine ⟨n * D, by positivity, fun x hx y hy j => ?_⟩
  let p : ℕ → Plane := fun i => AffineMap.lineMap x y ((i : ℝ) / n)
  have hp : ∀ i ≤ n, p i ∈ B := fun i hi => hc.lineMap_mem hx hy
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hi)⟩
  have step : ∀ i < n, |w j (p i) - w j (p (i + 1))| ≤ D := by
    intro i hi
    refine (hn _ (hp i hi.le) _ (hp (i + 1) hi) ?_ j).trans ?_
    · rw [dist_lineMap_lineMap, Real.dist_eq]
      have e1 : |(i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n| = 1 / n := by
        rw [← sub_div, abs_div, abs_of_pos hn0]; push_cast; congr 1; norm_num
      rw [e1, one_div_mul_eq_div, div_le_iff₀ hn0]
      rw [div_lt_iff₀ hκ] at hn1
      linarith [Metric.dist_le_diam_of_mem hB.isBounded hx hy]
    · have := (he j).trans (le_max_left e₀ 0)
      simp only [D]; gcongr
  have sum : ∀ i ≤ n, |w j x - w j (p i)| ≤ i * D := by
    intro i
    induction i with
    | zero => intro _; simp [p]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := step i hi
      push_cast
      linarith [abs_sub_le (w j x) (w j (p i)) (w j (p (i + 1)))]
  have h1 := sum n le_rfl
  simpa [p, hn0.ne'] using h1

/-- Proof of Proposition 3.4: with the bound in `L²(B)` the functions are uniformly bounded. -/
theorem UniformOsc.sup (h : UniformOsc f B w C η M e) (hf : Continuous f) (hB : IsCompact B)
    (hc : Convex ℝ B) (hC : 0 ≤ C) {e₀ : ℝ} (he : ∀ j, e j ≤ e₀) (hvol : volume B ≠ 0) {T : ℝ≥0∞}
    (hT : T ≠ ∞) (hw : ∀ j, ∫⁻ x in B, ENNReal.ofReal (|w j x| ^ 2) ≤ T) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ B, ∀ j, |w j x| ≤ R := by
  obtain ⟨R, hR, hb⟩ := h.bounded hf hB hc hC he
  have hfin : T / volume B ≠ ∞ := ENNReal.div_ne_top hT hvol
  set t : ℝ := (T / volume B).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  refine ⟨R + t + 1, by positivity, fun x hx j => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : ∀ y ∈ B, ENNReal.ofReal (t + 1) ≤ ENNReal.ofReal (|w j y| ^ 2) := fun y hy => by
    have h2 := hb x hx y hy j
    have h3 : t + 1 ≤ |w j y| := by linarith [abs_sub_abs_le_abs_sub (w j x) (w j y)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h2 : ENNReal.ofReal (t + 1) * volume B ≤ T := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' hB.measurableSet h1).trans (hw j)
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hvol) (Or.inl hB.measure_lt_top.ne)] at h2
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  linarith

theorem exists_small {C η : ℝ} (hη : 0 < η) {a : ℝ} (ha : 0 < a) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 3), C * d ^ η < a := by
  have h : Tendsto (fun d : ℝ => C * d ^ η) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hη.ne', mul_zero] at this
  obtain ⟨d, h1, h2⟩ := ((h.eventually_lt_const ha).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))).exists
  exact ⟨d, h2, h1⟩

/-- Proof of Proposition 3.4: a subsequence converges uniformly on `B`, by the theorem of Arzelà and
Ascoli. -/
theorem UniformOsc.exists_limit (h : UniformOsc f B w C η M e) (hf : Continuous f)
    (hB : IsCompact B) (hc : Convex ℝ B) (hη : 0 < η) (he : Tendsto e atTop (𝓝 0))
    (hw : ∀ j, ContinuousOn (w j) B) {R : ℝ} (hR : ∀ x ∈ B, ∀ j, |w j x| ≤ R) :
    ∃ (U : Plane → ℝ) (k : ℕ → ℕ), StrictMono k ∧ ContinuousOn U B ∧
      TendstoUniformlyOn (fun j => w (k j)) U atTop B := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let F : ℕ → BoundedContinuousFunction B ℝ := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨B.domRestrict (w j), (hw j).domRestrict⟩
  have hF : ∀ j x, F j x = w j x := fun j x => rfl
  have heq : Equicontinuous ((↑) : range F → B → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro a ha
    obtain ⟨d, hd, hda⟩ := exists_small (C := C) hη (half_pos ha)
    obtain ⟨κ, hκ, hn⟩ := h.near hf hB hc hd
    have hte := he.const_mul (C * d ^ (-M))
    rw [mul_zero] at hte
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hte.eventually_lt_const (half_pos ha))
    have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range J, dist (F j x) (F j y) < a := by
      rw [Filter.eventually_all_finset]
      intro j _
      have := (F j).continuous.continuousAt (x := x)
      filter_upwards [Metric.tendsto_nhds.1 this a ha] with y hy
      rwa [dist_comm]
    filter_upwards [h1, Metric.closedBall_mem_nhds x hκ] with y hy1 hy2
    rintro ⟨_, j, rfl⟩
    by_cases hj : j < J
    · exact hy1 j (Finset.mem_range.2 hj)
    · have h2 := hn x x.2 y y.2 (by rw [dist_comm]; exact hy2) j
      have h3 := hJ j (not_lt.1 hj)
      change dist (w j x) (w j y) < a
      rw [Real.dist_eq]; linarith
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (-R) R) isCompact_Icc (range F)
    (by rintro _ x ⟨j, rfl⟩; exact abs_le.1 (hR x x.2 j)) heq
  obtain ⟨G, -, k, hk, hG⟩ := hcomp.tendsto_subseq fun j => subset_closure (mem_range_self j)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hG
  classical
  let U : Plane → ℝ := fun x => if hx : x ∈ B then G ⟨x, hx⟩ else 0
  have hU : ∀ x : B, U x = G x := fun x => by simp [U]
  refine ⟨U, k, hk, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun x => (hU x).symm
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact (funext hU : U ∘ ((↑) : B → Plane) = G) ▸ hG

/-- Proof of Proposition 3.4: the limit is carried by the contours. -/
theorem UniformOsc.isCarried (h : UniformOsc f B w C η M e) (hf : Continuous f)
    (hB : IsCompact B) (hc : Convex ℝ B) (hC : 0 ≤ C) (hη : 0 < η) (he : Tendsto e atTop (𝓝 0))
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ x ∈ B, ∀ j, |w j x| ≤ R) {U : Plane → ℝ} {k : ℕ → ℕ}
    (hk : StrictMono k) (hU : ∀ x ∈ B, Tendsto (fun j => w (k j) x) atTop (𝓝 (U x))) :
    IsCarried f B U := by
  have hosc : ∀ E ⊆ B, ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ osc f E := fun E hE x hx y hy => by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem ((hB.image hf).isBounded.subset (image_mono hE))
      (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  have lim : ∀ d ∈ Ioc (0 : ℝ) (1 / 3), ∀ E ⊆ B, IsCompact E → IsConnected E →
      (∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ d) → ∀ x ∈ E, ∀ y ∈ E, |U x - U y| ≤ C * d ^ η := by
    intro d hd E hE h1 h2 h3 x hx y hy
    have h4 := ((he.comp hk.tendsto_atTop).const_mul (C * d ^ (-M))).const_add (C * d ^ η)
    rw [mul_zero, add_zero] at h4
    exact le_of_tendsto_of_tendsto' ((hU x (hE hx)).sub (hU y (hE hy))).abs h4
      fun j => h d hd E hE h1 h2 h3 x hx y hy (k j)
  have hUR : ∀ x ∈ B, |U x| ≤ R := fun x hx =>
    le_of_tendsto' (hU x hx).abs fun j => hR x hx (k j)
  let C' : ℝ := C + 2 * R * 3 ^ η
  have hC' : 0 < C' := by positivity
  have key : ∀ E ⊆ B, IsCompact E → IsConnected E → ∀ x ∈ E, ∀ y ∈ E,
      |U x - U y| ≤ C' * osc f E ^ η := by
    intro E hE h1 h2 x hx y hy
    have h0 : 0 ≤ osc f E := Metric.diam_nonneg
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3, Real.zero_rpow hη.ne', mul_zero]
      by_contra hlt
      obtain ⟨d, hd, hda⟩ := exists_small (C := C) hη (not_le.1 hlt)
      refine absurd (lim d hd E hE h1 h2 (fun a ha b hb => ?_) x hx y hy) (not_le.2 hda)
      exact (hosc E hE a ha b hb).trans (h3 ▸ hd.1.le)
    · by_cases h4 : osc f E ≤ 1 / 3
      · refine (lim _ ⟨h3, h4⟩ E hE h1 h2 (hosc E hE) x hx y hy).trans ?_
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      · have h5 : 1 ≤ 3 ^ η * osc f E ^ η := by
          rw [← Real.mul_rpow (by norm_num) h0]
          exact Real.one_le_rpow (by linarith [not_le.1 h4]) hη.le
        calc |U x - U y| ≤ |U x| + |U y| := abs_sub _ _
          _ ≤ 2 * R * 1 := by linarith [hUR x (hE hx), hUR y (hE hy)]
          _ ≤ 2 * R * (3 ^ η * osc f E ^ η) := by gcongr
          _ ≤ C * osc f E ^ η + 2 * R * (3 ^ η * osc f E ^ η) :=
            le_add_of_nonneg_left (by positivity)
          _ = _ := by simp only [C']; ring
  refine ⟨η, C', hη, fun x hx y hy => ?_⟩
  have hv : 0 ≤ |U x - U y| / C' := by positivity
  have h1 : (|U x - U y| / C') ^ η⁻¹ ≤ contourDist f B x y := by
    refine le_csInf ⟨_, B, le_rfl, hB, ⟨⟨x, hx⟩, hc.isPreconnected⟩, hx, hy, rfl⟩ ?_
    rintro _ ⟨E, hE, h1, h2, hx', hy', rfl⟩
    have h0 : 0 ≤ osc f E := Metric.diam_nonneg
    refine (Real.rpow_inv_le_iff_of_pos hv h0 hη).2 ((div_le_iff₀' hC').2 ?_)
    exact key E hE h1 h2 x hx' y hy'
  have h2 := Real.rpow_le_rpow (by positivity) h1 hη.le
  rwa [Real.rpow_inv_rpow hv hη.ne', div_le_iff₀' hC'] at h2

/-- Proof of Proposition 3.4: the limit is in `H^s`, by Fatou's lemma. -/
theorem memHs_of_tendsto {s : ℝ} (hB : IsCompact B) {U : Plane → ℝ} (hw : ∀ j, ContinuousOn (w j) B)
    (hUc : ContinuousOn U B) (hU : ∀ x ∈ B, Tendsto (fun j => w j x) atTop (𝓝 (U x))) {T : ℝ≥0∞}
    (hT : T ≠ ∞) (h : ∀ j, hsNormSq s B (w j) ≤ T) : MemHs s B U := by
  have hm := hB.measurableSet
  refine ⟨hUc.aestronglyMeasurable hm, ?_⟩
  let g : ℕ → Plane → ℝ := fun j => B.indicator (w j)
  have hg : ∀ j, Measurable (g j) := fun j => by
    classical
    simp only [g, ← piecewise_eq_indicator]
    exact (hw j).measurable_piecewise continuousOn_const hm
  have hgB : ∀ j, ∀ x ∈ B, g j x = w j x := fun j x hx => indicator_of_mem hx _
  have fatou : ∀ {G : ℕ → Plane → ℝ≥0∞} {H : Plane → ℝ≥0∞}, (∀ j, Measurable (G j)) →
      (∀ x ∈ B, H x ≤ liminf (fun j => G j x) atTop) →
      ∫⁻ x in B, H x ≤ liminf (fun j => ∫⁻ x in B, G j x) atTop := fun {G H} h1 h2 =>
    (setLIntegral_mono' hm h2).trans (lintegral_liminf_le h1)
  have bound : ∀ {a : ℕ → ℝ≥0∞}, (∀ j, a j ≤ T) → liminf a atTop ≤ T := fun {a} ha =>
    (liminf_le_liminf (Eventually.of_forall ha)).trans_eq (liminf_const T)
  have h1 : ∫⁻ x in B, ENNReal.ofReal (|U x| ^ 2) ≤ T := by
    refine (fatou (G := fun j x => ENNReal.ofReal (|g j x| ^ 2)) (fun j => ?_)
      fun x hx => ?_).trans (bound fun j => ?_)
    · have := hg j; fun_prop
    · refine le_of_eq (Tendsto.liminf_eq ?_).symm
      simp only [hgB _ x hx]
      exact ENNReal.tendsto_ofReal ((hU x hx).abs.pow 2)
    · rw [setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (|w j x| ^ 2)) hm
        fun x hx => by simp only [hgB j x hx]]
      exact le_self_add.trans (h j)
  have h2 : hsSeminormSq s B U ≤ T := by
    refine (fatou (G := fun j x => ∫⁻ y in B, ENNReal.ofReal
      (|g j x - g j y| ^ 2 / ‖x - y‖ ^ (2 + 2 * s))) (fun j => ?_)
      fun x hx => ?_).trans (bound fun j => ?_)
    · have := hg j
      exact Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => ENNReal.ofReal
        (|g j p.1 - g j p.2| ^ 2 / ‖p.1 - p.2‖ ^ (2 + 2 * s))) (by fun_prop)
    · refine fatou (fun j => ?_) fun y hy => ?_
      · have := hg j; fun_prop
      · refine le_of_eq (Tendsto.liminf_eq ?_).symm
        simp only [hgB _ x hx, hgB _ y hy]
        exact ENNReal.tendsto_ofReal ((((hU x hx).sub (hU y hy)).abs.pow 2).div_const _)
    · rw [setLIntegral_congr_fun (g := fun x => ∫⁻ y in B, ENNReal.ofReal
        (|w j x - w j y| ^ 2 / ‖x - y‖ ^ (2 + 2 * s))) hm fun x hx =>
        setLIntegral_congr_fun hm fun y hy => by simp only [hgB j x hx, hgB j y hy]]
      exact le_add_self.trans (h j)
  exact (add_le_add h1 h2).trans_lt (ENNReal.add_lt_top.2 ⟨hT.lt_top, hT.lt_top⟩)

end PlanarASD.ContoursAsm
