module

public import PlanarASD.Defs.Contour
public import PlanarASD.Defs.Shells
public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Background.Topology.Contours
public import PlanarASD.Statements.Section3.Counts
public import PlanarASD.Statements.Crossings.Quasi
import PlanarASD.Proofs.Inverse.AssemblyLaw
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.CompactOpen

/-! Corollary 1.1, first part: every contour is bounded and has upper box dimension at most
`D`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- Events of probability at least `c` occur infinitely often with probability at least `c`. -/
theorem le_measure_frequently {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (h : ∀ᶠ n in atTop, c ≤ μ (E n)) :
    c ≤ μ {ω | ∃ᶠ n in atTop, ω ∈ E n} := by
  have e : {ω | ∃ᶠ n in atTop, ω ∈ E n} = ⋂ N : ℕ, ⋃ n ≥ N, E n := by
    ext ω; simp [frequently_atTop]
  have ha : Antitone fun N : ℕ => ⋃ n ≥ N, E n := fun M N hMN =>
    biUnion_subset_biUnion_left fun n hn => le_trans hMN hn
  rw [e, ha.measure_iInter (fun N => (MeasurableSet.biUnion (to_countable _)
    fun n _ => hE n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun N => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  exact (hM (max M N) (le_max_left _ _)).trans
    (measure_mono (subset_biUnion_of_mem (u := E) (le_max_right M N)))

theorem rebase_rebase_zero (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : C(Plane, ℝ)) :
    rebase γ 0 a (rebase γ 0 b f) = rebase γ 0 (b * a) f := by
  ext x
  simp only [rebase, ContinuousMap.coe_mk, zero_add, smul_zero, sub_self, mul_zero, sub_zero]
  rw [Real.mul_rpow hb.le ha.le, smul_smul]
  ring

/-- The streams above `1` on the unit circle, after recentring. -/
def highRing : Set C(Plane, ℝ) := {f | ∀ x ∈ Metric.sphere (0 : Plane) 1, 1 < f x}

theorem isOpen_highRing : IsOpen highRing :=
  ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_sphere (0 : Plane) 1) isOpen_Ioi

/-- A smooth function with compact support, zero at the origin and `3` on the unit circle. -/
theorem exists_ring_function : ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
    F 0 = 0 ∧ ∀ x ∈ Metric.sphere (0 : Plane) 1, F x = 3 := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => b x * (3 * ‖x‖ ^ 2), b.contDiff.mul (contDiff_const.mul (contDiff_norm_sq ℝ)),
    b.hasCompactSupport.mul_right, by simp, fun x hx => ?_⟩
  have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.sphere_subset_closedBall hx)
  rw [mem_sphere_zero_iff_norm] at hx
  simp [h1, hx]

/-- Proof of Corollary 1.1: high circles at infinitely many scales. -/
theorem ae_frequently_highRing (hS : StreamSupport.Stmt) (hI : StreamInvariance.Stmt) :
    ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P,
      ∃ᶠ n : ℕ in atTop, rebase γ 0 ((3 : ℝ) ^ n) (ψ ω) ∈ highRing := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ
  obtain ⟨hlaw, -, -, h01⟩ := hI φ μ hφ hμ γ hγ Ω P ψ hψ
  have hm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  have hre : ∀ n : ℕ, Measurable fun f : C(Plane, ℝ) => rebase γ 0 ((3 : ℝ) ^ n) f :=
    fun n => (InverseAsm.continuous_rebase _ _ _).measurable
  have hpos : 0 < P {ω | ψ ω ∈ highRing} := by
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_ring_function
    refine (hS φ μ hφ hμ γ hγ Ω P ψ hψ F h1 h2 1 1 one_pos).trans_le (measure_mono ?_)
    intro ω hω x hx
    have := (abs_lt.1 (hω x (Metric.sphere_subset_closedBall hx))).1
    rw [h3, h4 x hx] at this
    change 1 < ψ ω x
    linarith
  let V : Set C(Plane, ℝ) := {f | ∃ᶠ n : ℕ in atTop, rebase γ 0 ((3 : ℝ) ^ n) f ∈ highRing}
  have hV : MeasurableSet V := by
    have e : V = ⋂ N : ℕ, ⋃ n ≥ N, (fun f => rebase γ 0 ((3 : ℝ) ^ n) f) ⁻¹' highRing := by
      ext f; simp [V, frequently_atTop]
    rw [e]
    exact MeasurableSet.iInter fun N => MeasurableSet.biUnion (to_countable _) fun n _ =>
      hre n isOpen_highRing.measurableSet
  have hinv : ∀ f, rebase γ 0 3 f ∈ V ↔ f ∈ V := by
    intro f
    have e : ∀ n : ℕ, rebase γ 0 ((3 : ℝ) ^ n) (rebase γ 0 3 f) =
        rebase γ 0 ((3 : ℝ) ^ (n + 1)) f := fun n => by
      rw [rebase_rebase_zero γ (by positivity) three_pos, pow_succ']
    simp only [V, mem_ofPred_eq, e, frequently_atTop]
    constructor
    · intro h N
      obtain ⟨n, hn, h⟩ := h N
      exact ⟨n + 1, by omega, h⟩
    · intro h N
      obtain ⟨n, hn, h⟩ := h (N + 1)
      exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hge : P {ω | ψ ω ∈ highRing} ≤ P {ω | ψ ω ∈ V} := by
    refine le_measure_frequently (E := fun n : ℕ =>
      {ω | rebase γ 0 ((3 : ℝ) ^ n) (ψ ω) ∈ highRing})
      (fun n => ((hre n).comp hm) isOpen_highRing.measurableSet) (Eventually.of_forall fun n => ?_)
    have h := congrArg (fun ρ : Measure C(Plane, ℝ) => ρ highRing) (hlaw 0 n)
    simp only [zpow_natCast] at h
    have hc : Measurable fun ω => rebase γ 0 ((3 : ℝ) ^ n) (ψ ω) := (hre n).comp hm
    rw [Measure.map_apply hc isOpen_highRing.measurableSet,
      Measure.map_apply hm isOpen_highRing.measurableSet] at h
    exact h.symm.le
  have h1 := (h01 V hV hinv).resolve_left (hpos.trans_le hge).ne'
  have h2 : MeasurableSet {ω | ψ ω ∈ V} := hm hV
  exact (prob_compl_eq_zero_iff h2).2 h1

/-- Proof of Corollary 1.1: then every contour is bounded. -/
theorem isBounded_of_highRing {γ : ℝ} (hγ : 0 < γ) {f : C(Plane, ℝ)}
    (h : ∃ᶠ n : ℕ in atTop, rebase γ 0 ((3 : ℝ) ^ n) f ∈ highRing) {K : Set Plane}
    (hK : IsContour f K) : Bornology.IsBounded K := by
  obtain ⟨x, rfl⟩ := hK
  have t1 : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have t2 : Tendsto (fun n : ℕ => ((3 : ℝ) ^ n) ^ γ) atTop atTop := (tendsto_rpow_atTop hγ).comp t1
  obtain ⟨n, hn, h1, h2⟩ := (h.and_eventually ((t1.eventually_gt_atTop ‖x‖).and
    (t2.eventually_gt_atTop (f x - f 0)))).exists
  refine Metric.isBounded_ball (x := (0 : Plane)) (r := (3 : ℝ) ^ n) |>.subset fun y hy => ?_
  rw [mem_ball_zero_iff]
  by_contra hlt
  have hc : IsPreconnected (connectedComponentIn {y | f y = f x} x) :=
    isPreconnected_connectedComponentIn
  have hx : x ∈ connectedComponentIn {y | f y = f x} x := mem_connectedComponentIn rfl
  obtain ⟨z, hz, hz'⟩ := hc.intermediate_value hx hy continuous_norm.continuousOn
    ⟨h1.le, not_lt.1 hlt⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have h4 : f z = f x := connectedComponentIn_subset {y | f y = f x} x hz
  have h5 := hn (((3 : ℝ) ^ n)⁻¹ • z) (by
    have hz' : ‖z‖ = (3 : ℝ) ^ n := hz'
    rw [mem_sphere_zero_iff_norm, norm_smul, hz', norm_inv, Real.norm_of_nonneg h3.le,
      inv_mul_cancel₀ h3.ne'])
  simp only [rebase, ContinuousMap.coe_mk, zero_add, smul_inv_smul₀ h3.ne', h4] at h5
  rw [Real.rpow_neg h3.le, lt_inv_mul_iff₀ (by positivity)] at h5
  linarith

theorem isTriadic_neg (n : ℕ) : IsTriadic ((3 : ℝ) ^ (-(n : ℤ))) := ⟨_, rfl⟩

theorem three_zpow_neg_le_one (n : ℕ) : (3 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem three_zpow_rpow (n : ℕ) (a : ℝ) : ((3 : ℝ) ^ (-(n : ℤ))) ^ (-a) = (3 : ℝ) ^ (n * a) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

theorem eventually_le_three_rpow (A : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, A ≤ (3 : ℝ) ^ (n * a) := by
  have h : Tendsto (fun n : ℕ => (3 : ℝ) ^ (n * a)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  exact h.eventually_ge_atTop A

/-- Proof of Corollary 1.1: the upper bound of the dimension. -/
theorem ae_upperBoxDim (hU : CountUniform.Stmt) (hD : DimensionGtOne.Stmt)
    (hB : BoxDimension.Stmt) : ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P,
      ∀ K, IsContour (ψ ω) K → Bornology.IsBounded K → UpperBoxDimLE K (2 - γ - α) := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ
  have hD0 : 0 < 2 - γ - α := by linarith [hD φ μ hφ hμ γ hγ α hα]
  have hst : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  choose A hA using fun i : ℕ × ℕ × ℕ => hU φ μ hφ hμ γ hγ α hα _ _ (i.2.2 : ℝ) (hst i.1)
    (hst i.2.1) Ω P ψ hψ
  filter_upwards [ae_all_iff.2 fun i => (hA i).2.2] with ω hω K hK hbd
  obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
  obtain ⟨x, rfl⟩ := hK
  set K := connectedComponentIn {y | ψ ω y = ψ ω x} x with hKdef
  have hKc : IsConnected K := isConnected_connectedComponentIn_iff.2 rfl
  have hKh : ∀ y ∈ K, ψ ω y = ψ ω x := fun y hy =>
    connectedComponentIn_subset {y | ψ ω y = ψ ω x} x hy
  rcases (zero_le (a := Metric.ediam K)).eq_or_lt with h0 | h0
  · -- a contour which is a point
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with r hr0 hr1
    have h1 : Metric.coveringNumber r K ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le (by rw [← h0]; exact zero_le)
    have h2 : (Metric.coveringNumber r K : ℝ≥0∞) ≤ 1 := by exact_mod_cast h1
    refine h2.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (le_of_lt hr1) (by linarith)
  · rw [(hB K _).1]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ENNReal.ofReal (1 / ((d : ℝ) + 1)) ≤ Metric.ediam K := by
      by_cases ht : Metric.ediam K = ⊤
      · exact ⟨0, by rw [ht]; exact le_top⟩
      obtain ⟨d, hd⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos h0.ne' ht)
      exact ⟨d, ENNReal.ofReal_le_of_le_toReal hd.le⟩
    obtain ⟨R, hR⟩ := exists_nat_ge (M + 1)
    filter_upwards [eventually_le_three_rpow (A (m, d, R) ω) (half_pos hε)] with n hn
    have h1 := hω (m, d, R) _ (isTriadic_neg n) (three_zpow_neg_le_one n) (ψ ω x)
    have hr1 := three_zpow_neg_le_one n
    have hr0 : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℤ)) := by positivity
    have e1 : ((3 : ℝ) ^ (-(n : ℤ))) ^ (-(2 - γ - α) - 1 / ((m : ℝ) + 1)) =
        (3 : ℝ) ^ (n * (2 - γ - α + 1 / ((m : ℝ) + 1))) := by
      rw [← three_zpow_rpow]; congr 1; ring
    set r : ℝ := (3 : ℝ) ^ (-(n : ℤ)) with hr
    refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine ENat.toENNReal_mono (encard_le_encard ?_)
      rintro k ⟨y, hy, hyk⟩
      refine ⟨fun u hu i => ?_, K, hKc, ⟨y, hyk, hy⟩, hd, fun v hv => ?_⟩
      · have h2 : |y i| ≤ M := (PiLp.norm_apply_le y i).trans (by simpa using hM hy)
        have h3 := mem_meshSquare.1 hyk i
        have h4 := mem_meshSquare.1 hu i
        have h5 := abs_le.1 h2
        change |u i - (0 : Plane) i| ≤ 2 * (R : ℝ) / 2
        rw [PiLp.zero_apply, abs_le]
        constructor <;> nlinarith
      · rw [hKh v hv, sub_self, abs_zero]
        positivity
    · rw [e1]
      calc A (m, d, R) ω * (3 : ℝ) ^ (n * (2 - γ - α + 1 / ((m : ℝ) + 1)))
          ≤ (3 : ℝ) ^ (n * (ε / 2)) * (3 : ℝ) ^ (n * (2 - γ - α + 1 / ((m : ℝ) + 1))) := by gcongr
        _ = (3 : ℝ) ^ (n * (2 - γ - α + 1 / ((m : ℝ) + 1) + ε / 2)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)

end PlanarASD
