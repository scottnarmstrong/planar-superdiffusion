module

public import PlanarASD.Statements.Main
public import PlanarASD.Proofs.Main.ContourUpper
public import PlanarASD.Proofs.Main.ContourGeometry
import PlanarASD.Proofs.Gauss.Tools.Height
import PlanarASD.Proofs.Inverse.AssemblyLaw
import PlanarASD.Proofs.Section3.Measurable
import PlanarASD.Proofs.Section3.Shared
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.ConstMulAction

/-! The deduction of Corollary 1.1, §7.6, from Proposition 3.2, Lemma 4.3 (ii), the invariance
of the stream and the zero-one law, and `D > 1`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

theorem measurable_encard {X ι : Type*} [MeasurableSpace X] [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun x => (({i | x ∈ A i}.encard : ℕ∞) : ℝ≥0∞) := by
  have e : (fun x => (({i | x ∈ A i}.encard : ℕ∞) : ℝ≥0∞)) =
      fun x => ∑' i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    rw [← ENNReal.tsum_set_one, tsum_subtype {i | x ∈ A i} fun _ => (1 : ℝ≥0∞)]
    rfl
  rw [e]
  exact Measurable.tsum fun i => measurable_const.indicator (hA i)

theorem isOpen_joinedIn (B : Set Plane) (x p : Plane) :
    IsOpen {q : C(Plane, ℝ) × ℝ | JoinedIn (B ∩ {y | q.2 < q.1 y}) x p} := by
  have e : {q : C(Plane, ℝ) × ℝ | JoinedIn (B ∩ {y | q.2 < q.1 y}) x p} =
      ⋃ c ∈ {c : _root_.Path x p | ∀ t, c t ∈ B},
        {q : C(Plane, ℝ) × ℝ | ∀ y ∈ range c, q.2 < q.1 y} := by
    ext q
    simp only [JoinedIn, mem_inter_iff, forall_and, forall_mem_range, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [e]
  exact isOpen_biUnion fun c _ => isOpen_lt_on (isCompact_range c.continuous)

theorem isOpen_isAccessible (B Q : Set Plane) (p q : Plane) (w : ℝ) :
    IsOpen {a : C(Plane, ℝ) × ℝ | IsAccessible a.1 B p q w a.2 Q} := by
  have h1 : IsOpen {a : C(Plane, ℝ) × ℝ | ∃ x ∈ Q, JoinedIn (B ∩ {y | a.2 + w < a.1 y}) x p} := by
    have := isOpen_biUnion fun x (_ : x ∈ Q) => (isOpen_joinedIn B x p).preimage
      (show Continuous fun a : C(Plane, ℝ) × ℝ => (a.1, a.2 + w) by fun_prop)
    convert this using 1
    ext a; simp
  have h2 : IsOpen {a : C(Plane, ℝ) × ℝ | ∃ x ∈ Q, JoinedIn (B ∩ {y | a.1 y < a.2 - w}) x q} := by
    have := isOpen_biUnion fun x (_ : x ∈ Q) => (isOpen_joinedIn B x q).preimage
      (show Continuous fun a : C(Plane, ℝ) × ℝ => (-a.1, -(a.2 - w)) by fun_prop)
    convert this using 1
    ext a; simp only [mem_iUnion, mem_preimage, mem_ofPred_eq, ContinuousMap.neg_apply,
      neg_lt_neg_iff, exists_prop]
  exact h1.inter h2

/-- The event of (iv) at `r = 3^{-n}`, as a set of pairs `(f, h)`. -/
def lowerEvent (γ c D : ℝ) (n : ℕ) : Set (C(Plane, ℝ) × ℝ) :=
  {a | ENNReal.ofReal (c * triSide n ^ (-D)) ≤ (accessibleSet a.1 γ c (triSide n) a.2).encard}

/-- The event (7.17), proof of Corollary 1.1. -/
def coarseEvent (L D : ℝ) (n : ℕ) : Set (C(Plane, ℝ) × ℝ) :=
  {a | ∀ j ≤ n, coarseSum a.1 a.2 n j ≤
    ENNReal.ofReal (L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D)}

theorem measurableSet_lowerEvent (γ c D : ℝ) (n : ℕ) : MeasurableSet (lowerEvent γ c D n) := by
  refine measurableSet_le measurable_const (measurable_encard
    (A := fun k => {a : C(Plane, ℝ) × ℝ | (meshSquare (triSide n) k ∩ closedSquare 0 1).Nonempty ∧
      IsAccessible a.1 (closedSquare 0 2) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 (-1)) (c * triSide n ^ γ) a.2 (meshSquare (triSide n) k)})
    fun k => ?_)
  exact (MeasurableSet.const _).inter (isOpen_isAccessible _ _ _ _ _).measurableSet

theorem measurable_armCount (r ρ : ℝ) (S : Set Plane) :
    Measurable fun a : C(Plane, ℝ) × ℝ => (armCount a.1 r ρ S a.2 a.2 : ℝ≥0∞) := by
  refine measurable_encard (A := fun k => {a : C(Plane, ℝ) × ℝ | meshSquare r k ⊆ S ∧
    HasArms a.1 r ρ k a.2 a.2}) fun k => ?_
  exact (MeasurableSet.const _).inter ((isOpen_hasArms r ρ k).preimage
    (show Continuous fun a : C(Plane, ℝ) × ℝ => (a.1, a.2, a.2) by fun_prop)).measurableSet

theorem measurable_coarseSum (n j : ℕ) :
    Measurable fun a : C(Plane, ℝ) × ℝ => coarseSum a.1 a.2 n j := by
  unfold coarseSum
  exact Finset.measurable_fun_sum _ fun S _ => (measurable_armCount _ _ _).pow_const 2

theorem measurableSet_coarseEvent (L D : ℝ) (n : ℕ) : MeasurableSet (coarseEvent L D n) := by
  simp only [coarseEvent, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_coarseSum n j) measurable_const

theorem measurable_sq_armCount {Ω : Type} [MeasurableSpace Ω] {ψ : Ω → C(Plane, ℝ)}
    (hm : Measurable ψ) (r : ℝ) (S : Set Plane) :
    Measurable fun p : Ω × ℝ => (armCount (ψ p.1) r (1 / 4) S p.2 p.2 : ℝ≥0∞) ^ 2 := by
  have hm' : Measurable fun p : Ω × ℝ => (ψ p.1, p.2) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have h := (measurable_armCount r (1 / 4) S).comp hm'
  exact h.pow_const 2

/-- The normal density is at most one, so its expectation is at most the integral over heights. -/
theorem lintegral_sq_armCount_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hm : Measurable ψ) (r : ℝ) (S : Set Plane) :
    ∫⁻ p : Ω × ℝ, (armCount (ψ p.1) r (1 / 4) S p.2 p.2 : ℝ≥0∞) ^ 2 ∂(P.prod (gaussianReal 0 1)) ≤
      ∫⁻ ω, ∫⁻ h : ℝ, (armCount (ψ ω) r (1 / 4) S h h : ℝ≥0∞) ^ 2 ∂volume ∂P := by
  rw [lintegral_prod _ (measurable_sq_armCount hm r S).aemeasurable]
  exact lintegral_mono fun ω => lintegral_mono' Tools.gaussianReal_le_volume le_rfl

/-- The second moments, proof of Corollary 1.1: the expectation of the sum in (7.17). -/
theorem lintegral_coarseSum_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hm : Measurable ψ) {C D : ℝ} (hC : 0 < C)
    {n j : ℕ} (hj : j ≤ n)
    (h : ∀ (z : Plane) (l : ℝ), triSide n ≤ l → l ≤ 1 →
      ∫⁻ ω, ∫⁻ h : ℝ, (armCount (ψ ω) (triSide n) (1 / 4) (closedSquare z l) h h : ℝ≥0∞) ^ 2
        ∂volume ∂P ≤ ENNReal.ofReal (C * triSide n ^ (-(2 * D)) * l ^ (2 + D))) :
    ∫⁻ p, coarseSum (ψ p.1) p.2 n j ∂(P.prod (gaussianReal 0 1)) ≤
      ENNReal.ofReal (16 * C * triSide n ^ (-(2 * D)) * triSide j ^ D) := by
  have hr := triSide_pos n
  have hl := triSide_pos j
  have h1 : triSide n ≤ triSide j := by
    rw [triSide_eq hj]; exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  have h2 : triSide j ≤ 1 := three_zpow_neg_le_one j
  unfold coarseSum
  rw [lintegral_finsetSum _ fun S _ => measurable_sq_armCount hm _ _]
  have h3 : ∀ S ∈ bigMesh j, ∫⁻ p : Ω × ℝ, (armCount (ψ p.1) (triSide n) (1 / 4)
      (closedSquare (meshCentre (triSide j) S) (triSide j)) p.2 p.2 : ℝ≥0∞) ^ 2
        ∂(P.prod (gaussianReal 0 1)) ≤
      ENNReal.ofReal (C * triSide n ^ (-(2 * D)) * triSide j ^ (2 + D)) :=
    fun S _ => (lintegral_sq_armCount_le hm _ _).trans (h (meshCentre (triSide j) S) _ h1 h2)
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : triSide j ^ (2 + D) = triSide j ^ (2 : ℤ) * triSide j ^ D := by
    rw [Real.rpow_add hl, ← Real.rpow_intCast]; norm_num
  have e2 : triSide j ^ (-2 : ℤ) * triSide j ^ (2 : ℤ) = 1 := by
    rw [← zpow_add₀ hl.ne']; simp
  calc ((bigMesh j).card : ℝ) * (C * triSide n ^ (-(2 * D)) * triSide j ^ (2 + D))
      ≤ 16 * triSide j ^ (-2 : ℤ) * (C * triSide n ^ (-(2 * D)) * triSide j ^ (2 + D)) := by
        gcongr; exact card_bigMesh_le j
    _ = 16 * C * triSide n ^ (-(2 * D)) * triSide j ^ D *
        (triSide j ^ (-2 : ℤ) * triSide j ^ (2 : ℤ)) := by rw [e]; ring
    _ = _ := by rw [e2, mul_one]

/-- (7.17) fails with small probability, proof of Corollary 1.1. -/
theorem exists_coarse_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ L : ℝ, 0 < L ∧
    ∀ {X : Type} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
      (g : X → C(Plane, ℝ) × ℝ), Measurable g → ∀ (D : ℝ) (n : ℕ),
      (∀ j ≤ n, ∫⁻ x, coarseSum (g x).1 (g x).2 n j ∂Q ≤
        ENNReal.ofReal (16 * C * triSide n ^ (-(2 * D)) * triSide j ^ D)) →
      Q (g ⁻¹' coarseEvent L D n)ᶜ ≤ ENNReal.ofReal (c / 2) := by
  have hs : Summable fun j : ℕ => 1 / (1 + (j : ℝ)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun j => ?_
    push_cast
    rw [add_comm]
  set Z := ∑' j : ℕ, 1 / (1 + (j : ℝ)) ^ 2 with hZ
  have hZ0 : 0 < Z := hs.tsum_pos (fun j => by positivity) 0 (by norm_num)
  refine ⟨32 * C * Z / c, by positivity, fun {X} _ Q _ g hg D n h => ?_⟩
  set L := 32 * C * Z / c with hL
  have hL0 : 0 < L := by positivity
  have hr := triSide_pos n
  let b : ℕ → Set X := fun j => {x | ENNReal.ofReal
    (L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D) ≤ coarseSum (g x).1 (g x).2 n j}
  have hsub : (g ⁻¹' coarseEvent L D n)ᶜ ⊆ ⋃ j ∈ Finset.range (n + 1), b j := by
    intro x hx
    simp only [coarseEvent, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨j, hj, hx⟩ := hx
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), hx.le⟩
  have hb : ∀ j ∈ Finset.range (n + 1), Q (b j) ≤
      ENNReal.ofReal (16 * C / L * (1 / (1 + (j : ℝ)) ^ 2)) := by
    intro j hj
    have hl := triSide_pos j
    have ha : 0 < L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D := by positivity
    refine (meas_ge_le_lintegral_div ((measurable_coarseSum n j).comp hg).aemeasurable
      (by simpa using ha) ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (h j (by have := Finset.mem_range.1 hj; omega)) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  calc Q (g ⁻¹' coarseEvent L D n)ᶜ ≤ ∑ j ∈ Finset.range (n + 1), Q (b j) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (16 * C / L * (1 / (1 + (j : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hb
    _ = ENNReal.ofReal (16 * C / L * ∑ j ∈ Finset.range (n + 1), 1 / (1 + (j : ℝ)) ^ 2) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    _ ≤ ENNReal.ofReal (16 * C / L * Z) := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact hs.sum_le_tsum _ fun j _ => by positivity
    _ = ENNReal.ofReal (c / 2) := by
        congr 1; rw [hL]; field_simp; norm_num

/-- The event `𝒱` of the proof of Corollary 1.1 as a set of pairs `(f, h)`. -/
def goodPairs (γ c L D : ℝ) : Set (C(Plane, ℝ) × ℝ) :=
  {a | ∃ᶠ n in atTop, a ∈ lowerEvent γ c D n ∩ coarseEvent L D n}

theorem measurableSet_goodPairs (γ c L D : ℝ) : MeasurableSet (goodPairs γ c L D) := by
  have e : goodPairs γ c L D = ⋂ N : ℕ, ⋃ n ≥ N, lowerEvent γ c D n ∩ coarseEvent L D n := by
    ext a; simp only [goodPairs, frequently_atTop, mem_ofPred_eq, mem_iInter, mem_iUnion,
      exists_prop]
  rw [e]
  exact MeasurableSet.iInter fun N => MeasurableSet.biUnion (to_countable _) fun n _ =>
    (measurableSet_lowerEvent γ c D n).inter (measurableSet_coarseEvent L D n)

/-- Proof of Corollary 1.1: a dilation maps contours to contours. -/
theorem IsContour.of_rebase {γ a : ℝ} (ha : 0 < a) {f : C(Plane, ℝ)} {K : Set Plane}
    (hK : IsContour (rebase γ 0 a f) K) : IsContour f ((fun x => (0 : Plane) + a • x) '' K) := by
  obtain ⟨x, rfl⟩ := hK
  refine ⟨a • x, ?_⟩
  let e : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero a ha.ne'
  have h1 : (fun x => (0 : Plane) + a • x) = e := by funext y; simp [e]
  have h2 : e '' {y | rebase γ 0 a f y = rebase γ 0 a f x} = {y | f y = f (a • x)} := by
    rw [← e.preimage_symm]
    ext y
    have hp : 0 < a ^ (-γ) := by positivity
    simp [e, rebase, hp.ne', smul_inv_smul₀ ha.ne']
  rw [h1, ← h2]
  exact e.image_connectedComponentIn (by rfl)

/-- Proof of Corollary 1.1: almost surely there is a contour of lower box dimension at least `D`. -/
theorem ae_exists_lower (hM : CountMoments.Stmt) (hL : CountLower.Stmt)
    (hI : StreamInvariance.Stmt) (hB : BoxDimension.Stmt) :
    ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P,
      ∃ K, IsContour (ψ ω) K ∧ LowerBoxDimGE K (2 - γ - α) := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ
  obtain ⟨hlaw, -, -, h01⟩ := hI φ μ hφ hμ γ hγ Ω P ψ hψ
  have hm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  obtain ⟨c, r₀, hc, hr₀, hlow⟩ := hL φ μ hφ hμ γ hγ α hα
  obtain ⟨C, hC, hmom⟩ := hM φ μ hφ hμ γ hγ α hα (1 / 4) ⟨by norm_num, by norm_num⟩ 2 (by norm_num)
  obtain ⟨L, hL0, hcoarse⟩ := exists_coarse_bound hC hc
  set D := 2 - γ - α with hD
  let g : Ω × ℝ → C(Plane, ℝ) × ℝ := fun p => (ψ p.1, p.2)
  have hg : Measurable g := (hm.comp measurable_fst).prodMk measurable_snd
  let Q := P.prod (gaussianReal 0 1)
  have hsmall : Tendsto triSide atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine this.congr fun n => ?_
    rw [triSide, zpow_neg, zpow_natCast, inv_pow]
  -- the two bounds hold together
  have h1 : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c / 2) ≤ Q (g ⁻¹' (lowerEvent γ c D n ∩ coarseEvent L D n)) := by
    filter_upwards [hsmall.eventually (ge_mem_nhds hr₀),
      hsmall.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 / 9 by norm_num))] with n h2 h3
    have a1 : ENNReal.ofReal c ≤ Q (g ⁻¹' lowerEvent γ c D n) :=
      (hlow (Ω × ℝ) Q (fun p => ψ p.1) (hψ.prod _) Prod.snd measurable_snd
        measurePreserving_snd.map_eq (indepFun_prod hm measurable_id).symm (triSide n)
        (isTriadic_neg n) h2).2
    have a2 : Q (g ⁻¹' coarseEvent L D n)ᶜ ≤ ENNReal.ofReal (c / 2) := by
      refine hcoarse Q g hg D n fun j hj => lintegral_coarseSum_le hm hC hj fun z l hl1 hl2 => ?_
      have := hmom Ω P ψ hψ (triSide n) (isTriadic_neg n) h3 z l hl1 hl2
      norm_num at this ⊢
      exact this
    have a3 : Q (g ⁻¹' lowerEvent γ c D n) ≤
        Q (g ⁻¹' (lowerEvent γ c D n ∩ coarseEvent L D n)) + Q (g ⁻¹' coarseEvent L D n)ᶜ := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : g x ∈ coarseEvent L D n
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have a4 : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have a5 := a1.trans (a3.trans (add_le_add le_rfl a2))
    rw [a4] at a5
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 a5
  have h2 : ENNReal.ofReal (c / 2) ≤ Q (g ⁻¹' goodPairs γ c L D) :=
    le_measure_frequently (E := fun n => g ⁻¹' (lowerEvent γ c D n ∩ coarseEvent L D n))
      (fun n => hg ((measurableSet_lowerEvent γ c D n).inter (measurableSet_coarseEvent L D n))) h1
  have hV := measurableSet_goodPairs γ c L D
  -- one height, by the theorem of Fubini
  obtain ⟨h, hh⟩ : ∃ h : ℝ, P {ω | (ψ ω, h) ∈ goodPairs γ c L D} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h3 : Q (g ⁻¹' goodPairs γ c L D) = 0 := by
      rw [Measure.prod_apply_symm (hg hV)]
      exact (lintegral_congr fun h => hcon h).trans lintegral_zero
    rw [h3, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    linarith
  -- the zero-one law
  have hsec : Measurable fun f : C(Plane, ℝ) => (f, h) := measurable_prodMk_right
  have hre : ∀ n : ℤ, Measurable fun f : C(Plane, ℝ) => rebase γ 0 ((3 : ℝ) ^ n) f :=
    fun n => (InverseAsm.continuous_rebase _ _ _).measurable
  let T : Set C(Plane, ℝ) := {f | ∃ n : ℤ, (rebase γ 0 ((3 : ℝ) ^ n) f, h) ∈ goodPairs γ c L D}
  have hT : MeasurableSet T := by
    have e : T = ⋃ n : ℤ, (fun f => rebase γ 0 ((3 : ℝ) ^ n) f) ⁻¹'
        ((fun f => (f, h)) ⁻¹' goodPairs γ c L D) := by ext f; simp [T]
    rw [e]
    exact MeasurableSet.iUnion fun n => hre n (hsec hV)
  have hinv : ∀ f, rebase γ 0 3 f ∈ T ↔ f ∈ T := by
    intro f
    have e : ∀ n : ℤ, rebase γ 0 ((3 : ℝ) ^ n) (rebase γ 0 3 f) =
        rebase γ 0 ((3 : ℝ) ^ (n + 1)) f := fun n => by
      rw [rebase_rebase_zero γ (by positivity) three_pos, zpow_add_one₀ (by norm_num), mul_comm]
    simp only [T, mem_ofPred_eq, e]
    exact ⟨fun ⟨n, hn⟩ => ⟨n + 1, hn⟩, fun ⟨n, hn⟩ => ⟨n - 1, by rwa [sub_add_cancel]⟩⟩
  have h3 : P {ω | ψ ω ∈ T} ≠ 0 := by
    have e := congrArg (fun ρ : Measure C(Plane, ℝ) =>
      ρ ((fun f => (f, h)) ⁻¹' goodPairs γ c L D)) (hlaw 0 0)
    have hc0 : Measurable fun ω => rebase γ 0 ((3 : ℝ) ^ (0 : ℤ)) (ψ ω) := (hre 0).comp hm
    rw [Measure.map_apply hc0 (hsec hV), Measure.map_apply hm (hsec hV)] at e
    intro h0
    refine hh (le_antisymm (le_trans e.symm.le (le_trans (measure_mono ?_) h0.le)) bot_le)
    exact fun ω hω => ⟨0, hω⟩
  have h4 : ∀ᵐ ω ∂P, ψ ω ∈ T :=
    (prob_compl_eq_zero_iff (hm hT : MeasurableSet {ω | ψ ω ∈ T})).2
      ((h01 T hT hinv).resolve_left h3)
  filter_upwards [h4] with ω ⟨n, hn⟩
  have ha : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  obtain ⟨K, hK, hKD⟩ := exists_contour_lower hB hc hL0 hn
  exact ⟨_, hK.of_rebase ha, ((hB K D).2.2 0 _ ha.ne').2.2 hKD⟩

/-- **Corollary 1.1**, §7.6. -/
theorem ContourDimension.proof_of (hU : CountUniform.Stmt) (hM : CountMoments.Stmt)
    (hL : CountLower.Stmt) (hD : DimensionGtOne.Stmt) (hS : StreamSupport.Stmt)
    (hI : StreamInvariance.Stmt) (hB : BoxDimension.Stmt) : ContourDimension.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ
  filter_upwards [ae_frequently_highRing hS hI φ μ hφ hμ γ hγ Ω P ψ hψ,
    ae_upperBoxDim hU hD hB φ μ hφ hμ γ hγ α hα Ω P ψ hψ,
    ae_exists_lower hM hL hI hB φ μ hφ hμ γ hγ α hα Ω P ψ hψ] with ω h1 h2 ⟨K, hK, hKD⟩
  have hb : ∀ K, IsContour (ψ ω) K → Bornology.IsBounded K := fun K => isBounded_of_highRing hγ.1 h1
  exact ⟨fun K hK => ⟨hb K hK, h2 K hK (hb K hK)⟩, K, hK, h2 K hK (hb K hK), hKD⟩

end PlanarASD
