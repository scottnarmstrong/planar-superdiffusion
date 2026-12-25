module

public import PlanarASD.Proofs.Exits.Rings.Trace
public import PlanarASD.Proofs.Exits.Rings.Weighted
public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Proofs.Process.ExitTransform
public import PlanarASD.Proofs.Closing.Close2
public import PlanarASD.Proofs.Barrier.Trial.Pointwise
public import PlanarASD.Proofs.Barrier.AssemblyCost
public import PlanarASD.Proofs.Density.Squares.Equation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! `RingExit.Stmt`, Lemma 13.4.
It follows from `RingExit.proof_of`, which takes the equation of the exit transform by name, and
`ExitEquation.proof`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD.Rings

/-! ## The mesh squares that meet `3Q₀` -/

private theorem mem_openSquare_mesh {l : ℝ} {k : Fin 2 → ℤ} {x : Plane} :
    x ∈ openSquare (meshCentre l k) l ↔ ∀ i, l * k i < x i ∧ x i < l * (k i + 1) := by
  refine forall_congr' fun i => ?_
  simp only [meshCentre, abs_lt]
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private theorem disjoint_openSquare_mesh {l : ℝ} (hl : 0 < l) {k k' : Fin 2 → ℤ} (h : k ≠ k') :
    Disjoint (openSquare (meshCentre l k) l) (openSquare (meshCentre l k') l) := by
  refine Set.disjoint_left.mpr fun x hx hx' => h (funext fun i => ?_)
  have h1 := mem_openSquare_mesh.1 hx i
  have h2 := mem_openSquare_mesh.1 hx' i
  have a : (k i : ℝ) < k' i + 1 := lt_of_mul_lt_mul_left (h1.1.trans h2.2) hl.le
  have b : (k' i : ℝ) < k i + 1 := lt_of_mul_lt_mul_left (h2.1.trans h1.2) hl.le
  have a' : k i < k' i + 1 := by exact_mod_cast a
  have b' : k' i < k i + 1 := by exact_mod_cast b
  omega

/-- The mesh squares of side `3^{-n}`, `n ≥ 1`, that are needed to cover `3Q₀`. -/
private theorem exists_cover {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : Finset (Fin 2 → ℤ),
      (∀ k ∈ T, meshSquare (((3 : ℝ) ^ n)⁻¹) k ⊆ closedSquare 0 (10 / 3)) ∧
      (∀ k ∈ T, openSquare (meshCentre (((3 : ℝ) ^ n)⁻¹) k) (((3 : ℝ) ^ n)⁻¹) ⊆
        openSquare 0 (10 / 3)) ∧
      openSquare (0 : Plane) 3 ≤ᵐ[volume]
        (⋃ k ∈ T, openSquare (meshCentre (((3 : ℝ) ^ n)⁻¹) k) (((3 : ℝ) ^ n)⁻¹) : Set Plane) := by
  set l : ℝ := ((3 : ℝ) ^ n)⁻¹ with hl
  have hl0 : 0 < l := by positivity
  have hl3 : l ≤ 1 / 3 := by
    rw [hl, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * m = 3 ^ (n + 1) + 1 := by
    have : Odd (3 ^ (n + 1) : ℕ) := Odd.pow (by decide)
    obtain ⟨c, hc⟩ := this
    exact ⟨c + 1, by omega⟩
  have hml : (m : ℝ) * l = 3 / 2 + l / 2 := by
    have h : (2 : ℝ) * m = 3 ^ (n + 1) + 1 := by exact_mod_cast hm
    have h3 : (3 : ℝ) ^ (n + 1) * l = 3 := by
      rw [hl, pow_succ]; field_simp
    linear_combination (l / 2) * h + (1 / 2 : ℝ) * h3
  set T : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(m : ℤ)) m with hT
  have hrange : ∀ k ∈ T, ∀ i, -(3 / 2 + l / 2) ≤ l * k i ∧ l * (k i + 1) ≤ 3 / 2 + l / 2 := by
    intro k hk i
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i)
    have h1 : (-(m : ℝ)) ≤ k i := by exact_mod_cast h.1
    have h2 : (k i : ℝ) + 1 ≤ m := by exact_mod_cast h.2
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hl0.le
      linarith
    · have := mul_le_mul_of_nonneg_left h2 hl0.le
      linarith
  refine ⟨T, fun k hk x hx i => ?_, fun k hk x hx i => ?_, ?_⟩
  · have h := abs_le.1 (hx i)
    simp only [meshCentre] at h
    have h' := hrange k hk i
    rw [PiLp.zero_apply, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · have h := mem_openSquare_mesh.1 hx i
    have h' := hrange k hk i
    rw [PiLp.zero_apply, sub_zero, abs_lt]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · have hsub : openSquare (0 : Plane) 3 ⊆ ⋃ k ∈ T, meshSquare l k := by
      intro x hx
      set k : Fin 2 → ℤ := fun i => ⌊x i / l⌋ with hk
      have hx' : ∀ i, -(3 / 2) < x i ∧ x i < 3 / 2 := fun i => by
        have h := hx i
        rwa [PiLp.zero_apply, sub_zero, abs_lt] at h
      have hkT : k ∈ T := by
        refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
        · refine Int.le_floor.2 ?_
          rw [le_div_iff₀ hl0]
          push_cast
          linarith [(hx' i).1]
        · refine Int.floor_lt.2 ?_
          rw [div_lt_iff₀ hl0]
          push_cast
          linarith [(hx' i).2]
      refine mem_biUnion hkT fun i => ?_
      have h1 := (le_div_iff₀ hl0).1 (Int.floor_le (x i / l))
      have h2 := (div_lt_iff₀ hl0).1 (Int.lt_floor_add_one (x i / l))
      simp only [meshCentre, hk]
      rw [abs_le]
      constructor <;> linarith
    refine hsub.eventuallySubset.trans (Filter.EventuallyEqSet.subset ?_)
    refine Filter.EventuallyEqSet.countable_bUnion T.countable_toSet fun k _ => ?_
    refine (ae_eq_of_subset_of_measure_ge (InverseAsm.openSquare_subset_closed _ _) ?_
      (InverseAsm.measurableSet_openSquare _ _).nullMeasurableSet ?_).symm
    · rw [BarrierAsm.volume_closedSquare _ hl0.le, InverseAsm.volume_openSquare _ hl0]
    · rw [BarrierAsm.volume_closedSquare _ hl0.le]
      exact ENNReal.ofReal_ne_top

/-! ## The cost density of a barrier pair -/

private theorem continuous_grad {V : Plane → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    Continuous (∇ V) := by
  have h : ∇ V = fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ V x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hV.continuous_fderiv (by simp))

private theorem cost_nonneg {ν : ℝ} (hν : 0 < ν) (f : Plane → ℝ) (p q : Plane → Plane) (x : Plane) :
    0 ≤ costDensity ν f p q x := by
  have := inv_nonneg.mpr hν.le
  unfold costDensity
  positivity

private theorem measurable_cost (ν : ℝ) (ψ : C(Plane, ℝ)) {V : Plane → ℝ} {q : Plane → Plane}
    (hVq : IsBarrierPair V q) : Measurable (costDensity ν ψ (∇ V) q) := by
  have hgV := continuous_grad hVq.contDiff
  have h1 : Measurable fun x => ν * ‖∇ V x‖ ^ 2 := (hgV.norm.pow 2).measurable.const_mul ν
  have h2 : Measurable fun x => q x - ψ x • rot (∇ V x) :=
    hVq.measurable_flux.sub (ψ.continuous.smul (continuous_rot.comp hgV)).measurable
  exact h1.add ((h2.norm.pow_const 2).const_mul ν⁻¹)

private theorem cost_eq_zero (ν : ℝ) (f : Plane → ℝ) {V : Plane → ℝ} {q : Plane → Plane}
    (hVq : IsBarrierPair V q) {x : Plane} (hx : x ∉ openSquare (0 : Plane) 3) :
    costDensity ν f (∇ V) q x = 0 := by
  have h1 : ∇ V x = 0 := by
    rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hc => hx (hVq.support hc)), map_zero]
  have h2 : q x = 0 := image_eq_zero_of_notMem_tsupport fun hc => hx (hVq.support_flux hc)
  have h3 : rot (0 : Plane) = 0 := by
    have := rot_smul 0 0
    simpa using this
  simp only [costDensity, h1, h2, h3, norm_zero, smul_zero, sub_zero]
  ring

/-! ## The local estimate on one square, proof of Lemma 13.4 -/

private theorem relaxTime_le {γ α r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hF : 0 < excess γ α) :
    0 ≤ relaxTime γ α r l ∧
      relaxTime γ α r l ≤ r ^ (-excess γ α) * l ^ (2 - (γ - excess γ α)) := by
  have hmax : max (excess γ α) 0 = excess γ α := max_eq_left hF.le
  have hunit : unitTime γ α r = r ^ (-excess γ α) := by rw [unitTime, hmax]
  have htg : timeGap γ α = γ - excess γ α := by rw [timeGap, hmax]
  rw [relaxTime, hunit, htg]
  refine ⟨mul_nonneg (sq_nonneg _) (le_min (Real.rpow_nonneg hr.le _)
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hl.le _))), ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans_eq ?_
  have : l ^ (2 - (γ - excess γ α)) = l ^ 2 * l ^ (-(γ - excess γ α)) := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl]
    congr 1
  rw [this]; ring

/-- The second bound in (13.12) from (13.7) with `f = λ w`. -/
private theorem fluct_square {γ α ξ r ν lam l₀ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hν : 0 < ν)
    (hlam : 0 < lam) (hl₀ : lam * r ^ (-excess γ α) * l₀ ^ (2 - (γ - excess γ α)) ≤ 1)
    (hF : 0 < excess γ α) (hF2 : 0 < 2 - (γ - excess γ α)) {ψ : C(Plane, ℝ)}
    (hrel : RelaxesAt γ α ξ r ν ψ) {w : Plane → ℝ} {p : Plane → Plane}
    (hsol : IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p)
    {l : ℝ} {k : Fin 2 → ℤ} (hl : IsTriadic l) (hrl : r ≤ l) (hll : l ≤ l₀) (hl1 : l ≤ 1)
    (hsub : meshSquare l k ⊆ closedSquare 0 (10 / 3)) :
    ∫ x in openSquare (meshCentre l k) l,
        (w x - ⨍ y in openSquare (meshCentre l k) l, w y) ^ 2 ≤
      r ^ (-ξ) * r ^ (-excess γ α) * l ^ (2 - (γ - excess γ α)) *
        exitEnergy lam ν w p (openSquare (meshCentre l k) l) := by
  set F := excess γ α with hFdef
  set H := r ^ (-F) with hH
  set z := 2 - (γ - F) with hz
  have hH0 : 0 < H := Real.rpow_pos_of_pos hr _
  have hl0 : 0 < l := hr.trans_le hrl
  have hopenΛ : openSquare (meshCentre l k) l ⊆ openSquare 0 4 :=
    (InverseAsm.openSquare_subset_closed _ _).trans (hsub.trans fun x hx i =>
      (hx i).trans_lt (by norm_num))
  have := InverseAsm.isFiniteMeasure_square (meshCentre l k) hl0
  have hwm : MemLp w 2 (volume.restrict (openSquare 0 4)) := hsol.memLp
  have hpm : MemLp p 2 (volume.restrict (openSquare 0 4)) := hsol.gradMemLp
  have iw : IntegrableOn (fun x => w x ^ 2) (openSquare 0 4) := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) (openSquare 0 4) :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have hwS : MemLp w 2 (volume.restrict (openSquare (meshCentre l k) l)) :=
    hwm.mono_measure (Measure.restrict_mono hopenΛ le_rfl)
  have hg : MemLp (fun x => -(lam * w x)) 2
      (volume.restrict (openSquare (meshCentre l k) l)) := (hwS.const_mul lam).neg
  have hsolS := InverseAsm.sol_restrict H1Restrict.proof H10Extend.proof
    (InverseAsm.isOpen_openSquare _ _) (InverseAsm.isOpen_openSquare _ _) hopenΛ hsol
  have h9 : (9 : ℝ) ≤ (r ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have hrel' := hrel l k hl hl1 (hsub.trans fun x hx i => (hx i).trans (by linarith)) _ w p hg
    hsolS
  set Tl := relaxTime γ α r l with hTl
  obtain ⟨hTl0, hTlle⟩ := relaxTime_le (γ := γ) (α := α) hr hl0 hF
  rw [← hTl] at hTl0 hTlle
  rw [← hFdef, ← hH, ← hz] at hTlle
  have hlamT : lam * Tl ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hTlle hlam.le).trans ?_
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam.le hH0.le)) hl₀
    exact Real.rpow_le_rpow hl0.le hll hF2.le
  refine hrel'.trans ?_
  set A := ∫ x in openSquare (meshCentre l k) l, ‖p x‖ ^ 2 with hA
  set B := ∫ x in openSquare (meshCentre l k) l, w x ^ 2 with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hg2 : ∫ x in openSquare (meshCentre l k) l, (-(lam * w x)) ^ 2 = lam ^ 2 * B := by
    rw [hB, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hen : exitEnergy lam ν w p (openSquare (meshCentre l k) l) = lam * B + ν * A := by
    have i1 : IntegrableOn (fun x => lam * w x ^ 2) (openSquare (meshCentre l k) l) :=
      (iw.mono_set hopenΛ).const_mul lam
    have i2 : IntegrableOn (fun x => ν * ‖p x‖ ^ 2) (openSquare (meshCentre l k) l) :=
      (ip.mono_set hopenΛ).const_mul ν
    rw [exitEnergy, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rw [hg2, hen]
  have h1 : Tl * (ν * A) + Tl ^ 2 * (lam ^ 2 * B) ≤ Tl * (lam * B + ν * A) := by
    have : Tl ^ 2 * (lam ^ 2 * B) = (lam * Tl) * (Tl * (lam * B)) := by ring
    rw [this]
    have h2 := mul_le_of_le_one_left (mul_nonneg hTl0 (mul_nonneg hlam.le hB0)) hlamT
    nlinarith [h2]
  have hsum0 : 0 ≤ lam * B + ν * A :=
    add_nonneg (mul_nonneg hlam.le hB0) (mul_nonneg hν.le hA0)
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hTlle hsum0))
    (Real.rpow_nonneg hr.le _)).trans_eq ?_
  ring

private theorem trace_square (γ α K β : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hF : 0 < excess γ α)
    (hα : α < 1 - γ) (hσβ : γ - excess γ α < β) (hβγ : β < γ) :
    ∃ CT : ℝ, 0 < CT ∧ ∀ (ξ r ν l₀ lam : ℝ), 0 < ξ → IsTriadic r → IsTriadic l₀ → 0 < r →
      r ≤ 1 / 3 → r ≤ l₀ → l₀ ≤ 1 → ν ∈ band γ r →
      1 / 9 ≤ lam * r ^ (-excess γ α) * l₀ ^ (2 - (γ - excess γ α)) →
      lam * r ^ (-excess γ α) * l₀ ^ (2 - (γ - excess γ α)) ≤ 1 → 0 < lam →
      ∀ (ψ : C(Plane, ℝ)) (V : Plane → ℝ) (q : Plane → Plane), IsBarrierPair V q →
      HasLocalCost γ (excess γ α) β ξ K ψ r V q → RelaxesAt γ α ξ r ν ψ →
      ∀ (w : Plane → ℝ) (p : Plane → Plane),
      IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p →
      ∀ k : Fin 2 → ℤ, meshSquare l₀ k ⊆ closedSquare 0 (10 / 3) →
      ∫ x in openSquare (meshCentre l₀ k) l₀, costDensity ν ψ (∇ V) q x * w x ^ 2 ≤
        CT * (max K 1 * r ^ (-ξ)) ^ 2 * l₀ ^ (β - (γ - excess γ α)) *
          ∫ x in openSquare (meshCentre l₀ k) l₀, (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) := by
  set F := excess γ α with hFdef
  have hF2 : F < 2 * γ - 1 := by
    have h : F = 3 * γ + α - 2 := rfl
    linarith
  have hσ0 : 0 < γ - F := by linarith [hγ.2]
  obtain ⟨CT, hCT0, hCT⟩ := CostTrace.proof (γ - F) β γ hσ0 hσβ hβγ
  refine ⟨CT, hCT0, ?_⟩
  intro ξ r ν l₀ lam hξ hr hl₀t hr0 hr3 hrl hl1 hν hlo hhi hlam ψ V q hVq hcost hrel w p hsol
    k hk
  have hr1 : r ≤ 1 := hr3.trans (by norm_num)
  have hν0 : 0 < ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) hν.1
  set K₁ := max K 1 with hK₁
  have hK10 : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set H := r ^ (-F) with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos hr0 _
  have hH1 : 1 ≤ H := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  set E := costDensity ν ψ (∇ V) q with hEdef
  have hE0 : ∀ x, 0 ≤ E x := cost_nonneg hν0 _ _ _
  have hEm : Measurable E := measurable_cost ν ψ hVq
  have hEsup : ∀ x, E x ≤ K₁ * r ^ (-ξ) * r ^ (3 * γ - 2) := by
    intro x
    refine (hcost.sup ν hν x).trans ?_
    have hrp : r ^ (3 * γ - 2 - ξ) = r ^ (-ξ) * r ^ (3 * γ - 2) := by
      rw [← Real.rpow_add hr0]; ring_nf
    rw [hrp, ← mul_assoc]
    gcongr
    exact le_max_left _ _
  have hΛsub : openSquare (meshCentre l₀ k) l₀ ⊆ openSquare 0 4 :=
    (InverseAsm.openSquare_subset_closed _ _).trans (hk.trans fun x hx i =>
      (hx i).trans_lt (by norm_num))
  refine hCT r l₀ ν H (K₁ * r ^ (-ξ)) lam hr hl₀t hrl hl1 hν.1 hH1 ?_ hlo hhi k w E p
    (H1Restrict.proof (openSquare 0 4) _ (InverseAsm.isOpen_openSquare _ _) hΛsub w p hsol.toIsH1)
    hEm hE0 (fun x _ => hEsup x) ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith))
  intro l k' hl hrl' hll hsub
  have hl'0 : 0 < l := lt_of_lt_of_le hr0 hrl'
  have hl'1 : l ≤ 1 := hll.trans hl1
  have hsub4 : meshSquare l k' ⊆ closedSquare 0 (10 / 3) := hsub.trans hk
  have hfin : volume (closedSquare (meshCentre l k') l) ≠ ∞ := by
    rw [BarrierAsm.volume_closedSquare _ hl'0.le]
    exact ENNReal.ofReal_ne_top
  constructor
  · have iE : IntegrableOn E (closedSquare (meshCentre l k') l) := by
      refine IntegrableOn.of_bound hfin.lt_top hEm.aestronglyMeasurable
        (K₁ * r ^ (-ξ) * r ^ (3 * γ - 2)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hE0 x)]
      exact hEsup x
    have h1 : ∫ x in openSquare (meshCentre l k') l, E x ≤
        ∫ x in closedSquare (meshCentre l k') l, E x :=
      setIntegral_mono_set iE (Eventually.of_forall hE0)
        (InverseAsm.openSquare_subset_closed _ _).eventuallySubset
    refine h1.trans ((hcost.square ν hν (meshCentre l k') l hrl' hl'1).trans ?_)
    have hrp : r ^ (F - ξ) = r ^ (-ξ) * H⁻¹ := by
      rw [hH, Real.rpow_neg hr0.le F, inv_inv, ← Real.rpow_add hr0]; ring_nf
    have e' : K * r ^ (F - ξ) * l ^ β = K * r ^ (-ξ) * H⁻¹ * l ^ β := by rw [hrp]; ring
    rw [e']
    gcongr
    exact le_max_left _ _
  · have h := fluct_square hr0 hr3 hν0 hlam hhi hF (by linarith [hγ.2]) hrel hsol hl hrl' hll
      hl'1 hsub4
    rw [← hFdef, ← hH] at h
    refine h.trans ?_
    have h0 : 0 ≤ exitEnergy lam ν w p (openSquare (meshCentre l k') l) := integral_nonneg
      fun x => add_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (mul_nonneg hν0.le (sq_nonneg _))
    gcongr
    exact le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) (le_max_right _ _)

/-! ## The weight, proof of Lemma 13.4 -/

private theorem weight_on_set {S : Set Plane} (hS : MeasurableSet S) {f e V : Plane → ℝ}
    {k B c : ℝ} (hf : ∀ x, 0 ≤ f x) (he : ∀ x, 0 ≤ e x) (hB : 0 ≤ B)
    (hosc : ∀ x ∈ S, |2 * k * V x - c| ≤ 1) (h : ∫ x in S, f x ≤ B * ∫ x in S, e x)
    (iWf : IntegrableOn (fun x => Real.exp (2 * k * V x) * f x) S)
    (iWe : IntegrableOn (fun x => Real.exp (2 * k * V x) * e x) S)
    (if' : IntegrableOn f S) (ie : IntegrableOn e S) :
    ∫ x in S, Real.exp (2 * k * V x) * f x ≤
      Real.exp 2 * B * ∫ x in S, Real.exp (2 * k * V x) * e x := by
  have h1 : ∫ x in S, Real.exp (2 * k * V x) * f x ≤ Real.exp (c + 1) * ∫ x in S, f x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on iWf (if'.const_mul _) hS fun x hx => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hf x)
    linarith [(abs_le.1 (hosc x hx)).2]
  have h2 : Real.exp (c - 1) * ∫ x in S, e x ≤ ∫ x in S, Real.exp (2 * k * V x) * e x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (ie.const_mul _) iWe hS fun x hx => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (he x)
    linarith [(abs_le.1 (hosc x hx)).1]
  have h3 : Real.exp (c + 1) = Real.exp 2 * Real.exp (c - 1) := by
    rw [← Real.exp_add]; ring_nf
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  calc Real.exp (c + 1) * (B * ∫ x in S, e x)
      = Real.exp 2 * B * (Real.exp (c - 1) * ∫ x in S, e x) := by rw [h3]; ring
    _ ≤ Real.exp 2 * B * ∫ x in S, Real.exp (2 * k * V x) * e x :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hB)

/-! ## The estimate of Agmon, proof of Lemma 13.4 -/

private theorem agmon {ν lam k Bd l₀ : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hl₀ : 0 < l₀)
    (ψ : C(Plane, ℝ)) {V w : Plane → ℝ} {p q : Plane → Plane} (hVq : IsBarrierPair V q)
    (hsol : IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p)
    (T : Finset (Fin 2 → ℤ))
    (hT2 : ∀ j ∈ T, openSquare (meshCentre l₀ j) l₀ ⊆ openSquare 0 (10 / 3))
    (hT3 : openSquare (0 : Plane) 3 ≤ᵐ[volume]
      (⋃ j ∈ T, openSquare (meshCentre l₀ j) l₀ : Set Plane))
    (iEw : IntegrableOn (fun x => costDensity ν ψ (∇ V) q x * w x ^ 2) (openSquare 0 4))
    (hsquare : ∀ j ∈ T, ∫ x in openSquare (meshCentre l₀ j) l₀,
        Real.exp (2 * k * V x) * (costDensity ν ψ (∇ V) q x * w x ^ 2) ≤
      Bd * ∫ x in openSquare (meshCentre l₀ j) l₀,
        Real.exp (2 * k * V x) * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2))
    (hBd : 16 * k ^ 2 * Bd ≤ 1 / 2) :
    lam * Real.exp (2 * k) * ∫ x in closedSquare (0 : Plane) 1, w x ^ 2 ≤
      8 * ∫ x in ⋃ j ∈ T, openSquare (meshCentre l₀ j) l₀, (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) := by
  set Λ := openSquare (0 : Plane) 4 with hΛ
  have := InverseAsm.isFiniteMeasure_square (0 : Plane) (l := 4) (by norm_num)
  set E := costDensity ν ψ (∇ V) q with hEdef
  set e : Plane → ℝ := fun x => lam * w x ^ 2 + ν * ‖p x‖ ^ 2 with he
  have hwm : MemLp w 2 (volume.restrict Λ) := hsol.memLp
  have hpm : MemLp p 2 (volume.restrict Λ) := hsol.gradMemLp
  have iw : IntegrableOn (fun x => w x ^ 2) Λ := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) Λ :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have he0 : ∀ x, 0 ≤ e x := fun x =>
    add_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (mul_nonneg hν.le (sq_nonneg _))
  have hE0 : ∀ x, 0 ≤ E x := cost_nonneg hν _ _ _
  have ie : IntegrableOn e Λ := (iw.const_mul lam).add (ip.const_mul ν)
  have hVc : Continuous V := hVq.contDiff.continuous
  set S : (Fin 2 → ℤ) → Set Plane := fun j => openSquare (meshCentre l₀ j) l₀ with hS
  set U' : Set Plane := ⋃ j ∈ T, S j with hU'
  have h103 : openSquare (0 : Plane) (10 / 3) ⊆ Λ := fun x hx i => (hx i).trans (by norm_num)
  have hU'Λ : U' ⊆ Λ := (iUnion₂_subset hT2).trans h103
  have hsumU : ∀ g : Plane → ℝ, IntegrableOn g Λ → ∫ x in U', g x = ∑ j ∈ T, ∫ x in S j, g x := by
    intro g hg
    refine integral_biUnion_finset T (fun j _ => InverseAsm.measurableSet_openSquare _ _)
      (fun j _ j' _ h => disjoint_openSquare_mesh hl₀ h) fun j hj => ?_
    exact hg.mono_set ((hT2 j hj).trans h103)
  set Wt : Plane → ℝ := fun x => Real.exp (2 * k * V x) with hWt
  have hWtc : Continuous Wt := Real.continuous_exp.comp (continuous_const.mul hVc)
  have iD : IntegrableOn (fun x => Wt x * e x) Λ := integrableOn_cont_mul hWtc ie
  have iH : IntegrableOn (fun x => Wt x * (E x * w x ^ 2)) Λ := integrableOn_cont_mul hWtc iEw
  set Wk := ∫ x in U', Wt x * e x with hWk
  set WU := ∫ x in U', e x with hWU
  have hHU : ∫ x in U', Wt x * (E x * w x ^ 2) ≤ Bd * Wk := by
    rw [hsumU _ iH, hWk, hsumU _ iD, Finset.mul_sum]
    exact Finset.sum_le_sum hsquare
  have hWk0 : 0 ≤ Wk := integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (he0 x)
  have h3U : openSquare (0 : Plane) 3 ⊆ Λ := fun x hx i => (hx i).trans (by norm_num)
  have htest := weighted_energy (k := k) hν hlam.le ψ hVq hsol
  rw [← hΛ, ← hEdef] at htest
  have hrhs : ∫ x in Λ, (k * Real.exp (k * V x)) ^ 2 * E x * w x ^ 2 ≤
      k ^ 2 * ∫ x in U', Wt x * (E x * w x ^ 2) := by
    have e1 : ∀ x, (k * Real.exp (k * V x)) ^ 2 * E x * w x ^ 2 =
        k ^ 2 * (Wt x * (E x * w x ^ 2)) := by
      intro x
      have : Real.exp (k * V x) ^ 2 = Wt x := by
        rw [hWt, sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, this]; ring
    simp only [e1]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : ∫ x in Λ, Wt x * (E x * w x ^ 2) =
        ∫ x in openSquare (0 : Plane) 3, Wt x * (E x * w x ^ 2) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (InverseAsm.measurableSet_openSquare _ _) h3U fun x hx => ?_
      rw [hEdef, cost_eq_zero ν ψ hVq hx.2, zero_mul, mul_zero]
    rw [h1]
    exact setIntegral_mono_set (iH.mono_set hU'Λ) (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hE0 x) (sq_nonneg _))) hT3
  have ig : IntegrableOn (fun x => (Real.exp (k * V x) - 1) ^ 2 * e x) Λ :=
    integrableOn_cont_mul (((Real.continuous_exp.comp (continuous_const.mul hVc)).sub
      continuous_const).pow 2) ie
  have hWk1 : Wk ≤ 4 * (∫ x in U', (Real.exp (k * V x) - 1) ^ 2 * e x) + 4 * WU := by
    have i1 : IntegrableOn (fun x => 4 * ((Real.exp (k * V x) - 1) ^ 2 * e x)) U' :=
      (ig.mono_set hU'Λ).const_mul 4
    have i2 : IntegrableOn (fun x => 4 * e x) U' := (ie.mono_set hU'Λ).const_mul 4
    have i12 : IntegrableOn (fun x => 4 * ((Real.exp (k * V x) - 1) ^ 2 * e x) + 4 * e x) U' :=
      i1.add i2
    rw [hWk, hWU, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (iD.mono_set hU'Λ) i12 fun x => ?_
    have h : Wt x ≤ 4 * (Real.exp (k * V x) - 1) ^ 2 + 4 := by
      have : Wt x = Real.exp (k * V x) ^ 2 := by
        rw [hWt, sq, ← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [sq_nonneg (3 * Real.exp (k * V x) - 4)]
    have := mul_le_mul_of_nonneg_right h (he0 x)
    linear_combination this
  have hWk8 : Wk ≤ 8 * WU := by
    have h1 : ∫ x in U', (Real.exp (k * V x) - 1) ^ 2 * e x ≤ 4 * (k ^ 2 * (Bd * Wk)) := by
      refine (setIntegral_mono_set ig (Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (he0 x)) hU'Λ.eventuallySubset).trans ?_
      refine htest.trans (mul_le_mul_of_nonneg_left (hrhs.trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left hHU (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right hBd hWk0
    linarith
  set Q := closedSquare (0 : Plane) 1 with hQ
  have hQ3 : Q ⊆ openSquare (0 : Plane) 3 := fun x hx i => (hx i).trans_lt (by norm_num)
  have hQΛ : Q ⊆ Λ := hQ3.trans h3U
  have h1 : ∫ x in Q, Wt x * e x ≤ Wk :=
    setIntegral_mono_set (iD.mono_set hU'Λ) (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos _).le (he0 x)) (hQ3.eventuallySubset.trans hT3)
  refine le_trans ?_ (h1.trans hWk8)
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((iw.mono_set hQΛ).const_mul _) (iD.mono_set hQΛ)
    (InverseAsm.isCompact_closedSquare _ _).measurableSet fun x hx => ?_
  have h2 : Wt x = Real.exp (2 * k) := by
    simp only [hWt, hVq.eq_one x hx, mul_one]
  rw [h2, mul_comm lam, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg hν.le (sq_nonneg _))) (Real.exp_pos _).le

/-! ## The energy near `3Q₀`, proof of Lemma 13.4 -/

private theorem energy_near {ν lam D M : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) (ψ : C(Plane, ℝ))
    {w χ : Plane → ℝ} {p : Plane → Plane} (hχ : IsTest (openSquare 0 4) χ)
    (hχ1 : ∀ x ∈ closedSquare (0 : Plane) (11 / 3), χ x = 1)
    (hM : ∀ x ∈ openSquare (0 : Plane) 4, ‖∇ χ x‖ ≤ M) (hD : 1 ≤ D) (hνD : ν⁻¹ ≤ D) (hν1 : ν ≤ 1)
    (hosc : ∀ x ∈ openSquare (0 : Plane) 4, |ψ x - ψ 0| ≤ D) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hsol : IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p)
    {U' : Set Plane} (hU'm : MeasurableSet U') (hU' : U' ⊆ openSquare 0 (10 / 3)) :
    ∫ x in U', (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) ≤ 256 * M ^ 2 * D ^ 3 := by
  set Λ := openSquare (0 : Plane) 4 with hΛ
  have := InverseAsm.isFiniteMeasure_square (0 : Plane) (l := 4) (by norm_num)
  set e : Plane → ℝ := fun x => lam * w x ^ 2 + ν * ‖p x‖ ^ 2 with he
  have hwm : MemLp w 2 (volume.restrict Λ) := hsol.memLp
  have hpm : MemLp p 2 (volume.restrict Λ) := hsol.gradMemLp
  have iw : IntegrableOn (fun x => w x ^ 2) Λ := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) Λ :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have he0 : ∀ x, 0 ≤ e x := fun x =>
    add_nonneg (mul_nonneg hlam (sq_nonneg _)) (mul_nonneg hν.le (sq_nonneg _))
  have ie : IntegrableOn e Λ := (iw.const_mul lam).add (ip.const_mul ν)
  have hgχ := continuous_grad hχ.contDiff
  have h103 : openSquare (0 : Plane) (10 / 3) ⊆ Λ := fun x hx i => (hx i).trans (by norm_num)
  have hcut := cutoff_energy (D := D) (lam := lam) hν hlam ψ hχ hosc hsol
  rw [← hΛ] at hcut
  have iχ : IntegrableOn (fun x => χ x ^ 2 * e x) Λ :=
    integrableOn_cont_mul (hχ.contDiff.continuous.pow 2) ie
  have h1 : ∫ x in U', e x ≤ ∫ x in Λ, χ x ^ 2 * e x := by
    have h2 : ∫ x in U', e x = ∫ x in U', χ x ^ 2 * e x := by
      refine setIntegral_congr_fun hU'm fun x hx => ?_
      have h3 : x ∈ closedSquare (0 : Plane) (11 / 3) := fun i =>
        (hU' hx i).le.trans (by norm_num)
      rw [hχ1 x h3, one_pow, one_mul]
    rw [h2]
    exact setIntegral_mono_set iχ (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (he0 x)) (hU'.trans h103).eventuallySubset
  have h4 : ∫ x in Λ, ‖∇ χ x‖ ^ 2 * w x ^ 2 ≤ 16 * M ^ 2 := by
    have hbound : ∀ x ∈ Λ, ‖∇ χ x‖ ^ 2 * w x ^ 2 ≤ M ^ 2 := by
      intro x hx
      have h6 : w x ^ 2 ≤ 1 := pow_le_one₀ (hw01 x).1 (hw01 x).2
      calc ‖∇ χ x‖ ^ 2 * w x ^ 2 ≤ M ^ 2 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2) h6 (sq_nonneg _)
              (sq_nonneg _)
        _ = M ^ 2 := mul_one _
    have h7 := setIntegral_mono_on (integrableOn_cont_mul (hgχ.norm.pow 2) iw)
      (integrableOn_const (InverseAsm.volume_openSquare_ne_top (0 : Plane) (l := 4)
        (by norm_num))) (InverseAsm.measurableSet_openSquare _ _) hbound
    rw [setIntegral_const, InverseAsm.volume_real_openSquare (0 : Plane) (l := 4)
      (by norm_num), smul_eq_mul] at h7
    exact h7.trans_eq (by norm_num)
  have h8 : (ν + D) ^ 2 / ν ≤ 4 * D ^ 3 := by
    have h9 : ν + D ≤ 2 * D := by linarith
    rw [div_eq_mul_inv]
    calc (ν + D) ^ 2 * ν⁻¹ ≤ (2 * D) ^ 2 * D :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h9 2) hνD (inv_nonneg.2 hν.le)
            (sq_nonneg _)
      _ = 4 * D ^ 3 := by ring
  refine h1.trans (hcut.trans ?_)
  have h11 := mul_le_mul (mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 4)) h4
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  exact h11.trans_eq (by ring)

/-! ## The pointwise bound, proof of Lemma 13.4 -/

private theorem point_bound : ∃ CM : ℝ, 0 < CM ∧ ∀ (ν lam D X : ℝ) (ψ : C(Plane, ℝ))
    (w : Plane → ℝ) (p : Plane → Plane) (y : Plane), 0 < ν → 0 ≤ lam →
    (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ContinuousOn w (openSquare 0 4) →
    IsWeakSolution (openSquare 0 4) ν ψ (fun x => -(lam * w x)) w p →
    (∀ x ∈ openSquare (0 : Plane) 4, |ψ x - ψ 0| ≤ D) → ‖y‖ ≤ 1 / 4 →
    ∫ x in closedSquare (0 : Plane) 1, w x ^ 2 ≤ X →
    w y ≤ CM * (1 + 2 * D / ν) * 4 * √X := by
  obtain ⟨CM, hCM0, hCM⟩ := LocalMaximumScaled.proof
  refine ⟨CM, hCM0, fun ν lam D X ψ w p y hν hlam hw01 hwc hsol hosc hy hX => ?_⟩
  set B := Metric.ball y (1 / 4) with hB
  set Q := closedSquare (0 : Plane) 1 with hQ
  have hQΛ : Q ⊆ openSquare 0 4 := fun x hx i => (hx i).trans_lt (by norm_num)
  have hBQ : B ⊆ Q := by
    intro x hx i
    have h1 : ‖x - y‖ < 1 / 4 := by rwa [hB, Metric.mem_ball, dist_eq_norm] at hx
    have h2 := PiLp.norm_apply_le (x - y) i
    have h3 := PiLp.norm_apply_le y i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs] at h3
    have h4 := abs_sub_le (x i) (y i) 0
    rw [sub_zero, sub_zero] at h4
    rw [PiLp.zero_apply, sub_zero]
    linarith
  have hBΛ : B ⊆ openSquare 0 4 := hBQ.trans hQΛ
  have hsolB := InverseAsm.sol_restrict H1Restrict.proof H10Extend.proof
    (InverseAsm.isOpen_openSquare _ _) Metric.isOpen_ball hBΛ hsol
  have hpt := hCM y ν (2 * D) (1 / 4) ψ w p hν (by norm_num) ψ.continuous.continuousOn
    (fun x hx x' hx' => by
      have h1 := hosc x (hBΛ hx)
      have h2 := hosc x' (hBΛ hx')
      have h3 := abs_sub_le (ψ x) (ψ 0) (ψ x')
      rw [abs_sub_comm (ψ 0)] at h3
      linarith)
    hsolB.toIsH1 (hwc.mono hBΛ) (fun x _ => (hw01 x).1) (fun η s hη hη0 => by
      rw [hsolB.eqn η s hη]
      refine integral_nonpos_of_ae (hη0.mono fun x hx => ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hlam (hw01 x).1)) hx)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hosc 0 fun i => by norm_num)
  have iw : IntegrableOn (fun x => w x ^ 2) (openSquare 0 4) :=
    (MemLp.integrable_sq hsol.memLp :)
  have hBw : ∫ x in B, w x ^ 2 ≤ X :=
    (setIntegral_mono_set (iw.mono_set hQΛ) (Eventually.of_forall fun _ => sq_nonneg _)
      hBQ.eventuallySubset).trans hX
  refine hpt.trans ?_
  have e : CM * (1 + 2 * D / ν) / (1 / 4) = CM * (1 + 2 * D / ν) * 4 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBw) (by positivity)

/-! ## The smallness of `r`, and the length `l₀` -/

private theorem eventually_small {ξ N K C4 C3 : ℝ} (hξ : 0 < ξ) (hK : 0 < K) (hC4 : 0 < C4)
    (hC3 : 0 < C3) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 / 3 ∧ 16 * C4 * r ^ (4 * ξ) ≤ 1 / 2 ∧
      2 * K * r ^ (7 * ξ) ≤ 1 ∧ r ^ (-(N + 4)) * Real.exp (-r ^ (-ξ)) ≤ (Real.exp 1 * C3)⁻¹ := by
  have hpow : ∀ a c : ℝ, 0 < a → 0 < c → ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ a ≤ c := by
    intro a c ha hc
    have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually_le_const hc
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 / 3 := by
    filter_upwards [hpow 1 (1 / 3) one_pos (by norm_num)] with r hr
    rwa [Real.rpow_one] at hr
  have h2 := hpow (4 * ξ) (1 / (32 * C4)) (by positivity) (by positivity)
  have h3 := hpow (7 * ξ) (1 / (2 * K)) (by positivity) (by positivity)
  have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (r ^ (-ξ)) ^ ((N + 4) / ξ) * Real.exp (-1 * r ^ (-ξ)) ≤ (Real.exp 1 * C3)⁻¹ := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N + 4) / ξ) 1 one_pos).comp
      (tendsto_rpow_neg_nhdsGT_zero (show -ξ < 0 by linarith))
    exact h.eventually_le_const (by positivity)
  filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin] with r a b c d hr0
  have hr0' : (0 : ℝ) < r := hr0
  refine ⟨a, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left b (show 0 ≤ 16 * C4 by positivity)
    refine this.trans_eq ?_
    field_simp
    norm_num
  · have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * K by positivity)
    refine this.trans_eq ?_
    field_simp
  · rw [← Real.rpow_mul hr0'.le, neg_one_mul] at d
    have e : -ξ * ((N + 4) / ξ) = -(N + 4) := by field_simp
    rwa [e] at d

/-- The largest triadic `l₀` with `l₀^z ≤ r^δ`, for `r = 3^{-n}`. -/
private theorem exists_length {n : ℕ} (hn : 1 ≤ n) {δ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hz1 : 1 < z) (hz2 : z < 2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ n₀)⁻¹ ∧
      (((3 : ℝ) ^ n₀)⁻¹) ^ z ≤ (((3 : ℝ) ^ n)⁻¹) ^ δ ∧
      (((3 : ℝ) ^ n)⁻¹) ^ δ ≤ 9 * (((3 : ℝ) ^ n₀)⁻¹) ^ z := by
  have hz0 : 0 < z := by linarith
  set n₀ := ⌈δ * n / z⌉₊ with hn₀
  have hn₀1 : 1 ≤ n₀ := Nat.one_le_ceil_iff.2 (div_pos (mul_pos hδ (by exact_mod_cast hn)) hz0)
  have hn₀n : n₀ ≤ n := by
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hz0]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have h3pow : ∀ (m : ℕ) (e : ℝ), (((3 : ℝ) ^ m)⁻¹) ^ e = (3 : ℝ) ^ (-(m : ℝ) * e) := by
    intro m e
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  have hceil1 : δ * n / z ≤ n₀ := Nat.le_ceil _
  have hceil2 : (n₀ : ℝ) < δ * n / z + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hz0.le)
  refine ⟨n₀, hn₀1, inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn₀n), ?_, ?_⟩
  · rw [h3pow, h3pow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := (div_le_iff₀ hz0).1 hceil1
    linarith
  · have h9 : (9 : ℝ) = 3 ^ (2 : ℝ) := by norm_num
    rw [h3pow, h3pow, h9, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h : ((n₀ : ℝ) - 1) * z < δ * n := by
      have := (lt_div_iff₀ hz0).1 (show (n₀ : ℝ) - 1 < δ * n / z by linarith)
      linarith
    nlinarith

/-- A particle that starts in `|y| ≤ 1/4` leaves `(-2,2)²` before it reaches `|x| = 3`. -/
private theorem reaches_subset_exit (T : ℝ≥0) :
    reaches 0 3 T ⊆ {ω : Path | exitTime (openSquare 0 4) ω ≤ T} := by
  rintro ω ⟨s, hs, h3⟩
  have hout : ω s ∉ openSquare (0 : Plane) 4 := by
    intro h
    rw [sub_zero] at h3
    have h4 : ∀ i, (ω s i) ^ 2 ≤ 4 := fun i => by
      have := h i
      rw [PiLp.zero_apply, sub_zero, abs_lt] at this
      nlinarith [this.1, this.2]
    have h5 : ‖ω s‖ ^ 2 ≤ 8 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      linarith [h4 0, h4 1]
    nlinarith [norm_nonneg (ω s)]
  have h : exitTime (openSquare 0 4) ω ≤ (s : ℝ≥0∞) := by
    unfold exitTime
    exact iInf₂_le (f := fun (t : ℝ≥0) (_ : ω t ∉ openSquare (0 : Plane) 4) => (t : ℝ≥0∞)) s hout
  exact h.trans (ENNReal.coe_le_coe.2 hs)

end PlanarASD.Rings

namespace PlanarASD

open PlanarASD.Rings InverseAsm

/-- **Lemma 13.4**, with the equation of the exit transform by name. -/
theorem RingExit.proof_of (hE : ExitEquation.Stmt) : RingExit.Stmt := by
  intro γ hγ α hF hα δ N hδ hδ1 hN
  set F := excess γ α with hFdef
  have hF2 : F < 2 * γ - 1 := by
    have h : F = 3 * γ + α - 2 := rfl
    linarith
  set σ := γ - F with hσdef
  have hσ0 : 0 < σ := by linarith [hγ.2]
  have hF1 : F < 1 := by linarith [hγ.2]
  have hmax : max F 0 = F := max_eq_left hF.le
  set z : ℝ := 2 - σ with hz
  have hz1 : 1 < z := by linarith [hγ.2]
  have hz2 : z < 2 := by linarith
  set β := (γ + σ) / 2 with hβdef
  have hσβ : σ < β := by linarith
  have hβγ : β < γ := by linarith
  have hβ0 : 0 < β := hσ0.trans hσβ
  set ξ := δ * (β - σ) / (8 * z) with hξdef
  have hξ0 : 0 < ξ := div_pos (mul_pos hδ (by linarith)) (by linarith)
  have hξ1 : ξ ≤ 1 := by
    rw [hξdef, div_le_one (by linarith)]
    have : β - σ ≤ 1 := by linarith [hγ.2]
    nlinarith
  refine ⟨β, ⟨hβ0, hβγ⟩, ξ, ⟨hξ0, hξ1⟩, fun K hK => ?_⟩
  obtain ⟨CT, hCT0, htrace⟩ := trace_square γ α K β hγ hF hα hσβ hβγ
  obtain ⟨CM, hCM0, hpoint⟩ := point_bound
  -- the fixed cut-off
  obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds
    (InverseAsm.isCompact_closedSquare (0 : Plane) (11 / 3))
    (InverseAsm.isOpen_openSquare (0 : Plane) 4)
    (show closedSquare (0 : Plane) (11 / 3) ⊆ openSquare 0 4 from
      fun x hx i => (hx i).trans_lt (by norm_num))
  obtain ⟨M, hM⟩ := (InverseAsm.isCompact_closedSquare (0 : Plane) 4).exists_bound_of_continuousOn
    (continuous_grad hχ.contDiff).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 fun i => by norm_num)
  set C4 := Real.exp 2 * CT * (max K 1) ^ 2 with hC4
  have hC40 : 0 < C4 := by
    have : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  set C3 := CM * 12 * √2048 * M + 1 with hC3
  have hC30 : 0 < C3 := by positivity
  obtain ⟨r₁, hr₁, hr₁s⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_small (N := N) hξ0 hK hC40 hC30)
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr hrr ν hν ψ V q hVq hcost hrel hosc P hP y hy
  obtain ⟨a, ha⟩ := id hr
  have hr0 : 0 < r := by rw [ha]; positivity
  obtain ⟨hr3, hs4, hs7, hsexp⟩ := hr₁s (show r ∈ Ioc 0 r₁ from ⟨hr0, hrr⟩)
  have hr1 : r ≤ 1 := hr3.trans (by norm_num)
  have hν0 : 0 < ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) hν.1
  -- the triadic length `l₀`
  have ha1 : a < 0 := by
    by_contra h
    have : (1 : ℝ) ≤ r := by rw [ha]; exact one_le_zpow₀ (by norm_num) (not_lt.1 h)
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -a := ⟨(-a).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hrn : r = ((3 : ℝ) ^ n)⁻¹ := by
    rw [ha, ← zpow_natCast, hn, zpow_neg, inv_inv]
  obtain ⟨n₀, hn₀1, hrl, hlr, hrl9⟩ := exists_length (show 1 ≤ n by omega) hδ hδ1 hz1 hz2
  rw [← hrn] at hrl hlr hrl9
  set l₀ : ℝ := ((3 : ℝ) ^ n₀)⁻¹ with hl₀
  have hl0 : 0 < l₀ := by positivity
  have hl1 : l₀ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hl₀t : IsTriadic l₀ := ⟨-n₀, by rw [zpow_neg, zpow_natCast]⟩
  set lam := r ^ (-δ) * r ^ F with hlamdef
  have hlam0 : 0 < lam := mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hr0 _)
  have hrδ : 0 < r ^ δ := Real.rpow_pos_of_pos hr0 _
  have hlamH : ∀ x : ℝ, lam * r ^ (-F) * x = x / r ^ δ := by
    intro x
    rw [hlamdef, Real.rpow_neg hr0.le δ, Real.rpow_neg hr0.le F]
    have := (Real.rpow_pos_of_pos hr0 F).ne'
    field_simp
  have hlamHle : lam * r ^ (-F) * l₀ ^ z ≤ 1 := by
    rw [hlamH, div_le_one hrδ]
    exact hlr
  have hlamHge : 1 / 9 ≤ lam * r ^ (-F) * l₀ ^ z := by
    rw [hlamH, le_div_iff₀ hrδ]
    linarith
  have hβpow : l₀ ^ (β - σ) ≤ r ^ (8 * ξ) := by
    have e1 : l₀ ^ (β - σ) = (l₀ ^ z) ^ ((β - σ) / z) := by
      rw [← Real.rpow_mul hl0.le, mul_div_cancel₀ _ (show z ≠ 0 by linarith)]
    have e2 : r ^ (8 * ξ) = (r ^ δ) ^ ((β - σ) / z) := by
      rw [← Real.rpow_mul hr0.le]
      congr 1
      rw [hξdef]
      field_simp
    rw [e1, e2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hl0.le _) hlr
      (div_nonneg (by linarith) (by linarith))
  -- the event
  set Λ := openSquare (0 : Plane) 4 with hΛ
  have := InverseAsm.isFiniteMeasure_square (0 : Plane) (l := 4) (by norm_num)
  set w := exitLaplace P Λ lam with hw
  set t : ℝ := r ^ δ * unitTime γ α r with ht
  have hunit : unitTime γ α r = r ^ (-F) := by rw [unitTime, ← hFdef, hmax]
  have ht0 : 0 < t := by rw [ht, hunit]; exact mul_pos hrδ (Real.rpow_pos_of_pos hr0 _)
  have htlam : ((t.toNNReal : ℝ))⁻¹ = lam := by
    rw [Real.coe_toNNReal _ ht0.le, ht, hunit, hlamdef, Real.rpow_neg hr0.le δ,
      Real.rpow_neg hr0.le F, mul_inv, inv_inv]
  have hcheb : P y (reaches 0 3 t.toNNReal) ≤ ENNReal.ofReal (Real.exp 1 * w y) := by
    refine (measure_mono (reaches_subset_exit _)).trans ?_
    have h := ExitChebyshev.proof P hP.isMarkovKernel Λ (InverseAsm.isOpen_openSquare _ _)
      t.toNNReal (Real.toNNReal_pos.2 ht0) y
    rwa [htlam] at h
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the equation
  obtain ⟨hwc, hw01, -, -⟩ := ExitLaplace.proof ν 4 lam ψ P 0 hν0 ψ.continuous hP (by norm_num)
    hlam0
  obtain ⟨p, hsol⟩ := hE ν 4 lam ψ P 0 hν0 ψ.continuous hP (by norm_num) hlam0
  rw [← hΛ, ← hw] at hsol hwc
  change ∀ x, 0 ≤ w x ∧ w x ≤ 1 at hw01
  -- the squares
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_cover hn₀1
  rw [← hl₀] at hT1 hT2 hT3
  set k₀ := r ^ (-ξ) with hk₀
  have hk0 : 0 < k₀ := Real.rpow_pos_of_pos hr0 _
  set E := costDensity ν ψ (∇ V) q with hEdef
  have hE0 : ∀ x, 0 ≤ E x := cost_nonneg hν0 _ _ _
  have hEm : Measurable E := measurable_cost ν ψ hVq
  have hwm : MemLp w 2 (volume.restrict Λ) := hsol.memLp
  have hpm : MemLp p 2 (volume.restrict Λ) := hsol.gradMemLp
  have iw : IntegrableOn (fun x => w x ^ 2) Λ := hwm.integrable_sq
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) Λ :=
    (memLp_two_iff_integrable_sq_norm hpm.aestronglyMeasurable).1 hpm
  have iEw : IntegrableOn (fun x => E x * w x ^ 2) Λ := by
    refine Integrable.bdd_mul (c := K * r ^ (3 * γ - 2 - ξ)) iw hEm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hE0 x)]
    exact hcost.sup ν hν x
  have hVc : Continuous V := hVq.contDiff.continuous
  have hsquare : ∀ j ∈ T, ∫ x in openSquare (meshCentre l₀ j) l₀,
        Real.exp (2 * k₀ * V x) * (E x * w x ^ 2) ≤
      (C4 * r ^ (6 * ξ)) * ∫ x in openSquare (meshCentre l₀ j) l₀,
        Real.exp (2 * k₀ * V x) * (lam * w x ^ 2 + ν * ‖p x‖ ^ 2) := by
    intro j hj
    have hSΛ : openSquare (meshCentre l₀ j) l₀ ⊆ Λ :=
      (hT2 j hj).trans fun x hx i => (hx i).trans (by norm_num)
    have htr := htrace ξ r ν l₀ lam hξ0 hr hl₀t hr0 hr3 hrl hl1 hν hlamHge hlamHle hlam0 ψ V q
      hVq hcost hrel w p hsol j (hT1 j hj)
    rw [← hEdef, ← hFdef, ← hσdef] at htr
    set B := CT * (max K 1 * r ^ (-ξ)) ^ 2 * l₀ ^ (β - σ) with hB
    have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hCT0.le (sq_nonneg _)) (Real.rpow_nonneg hl0.le _)
    have hBle : B ≤ CT * (max K 1) ^ 2 * r ^ (6 * ξ) := by
      have e' : r ^ (6 * ξ) = (r ^ (-ξ)) ^ 2 * r ^ (8 * ξ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
        congr 1
        push_cast
        ring
      rw [hB, e', mul_pow]
      have := mul_le_mul_of_nonneg_left hβpow
        (show 0 ≤ CT * ((max K 1) ^ 2 * (r ^ (-ξ)) ^ 2) by positivity)
      exact this.trans_eq (by ring)
    have hosc' : ∀ x ∈ openSquare (meshCentre l₀ j) l₀,
        |2 * k₀ * V x - 2 * k₀ * V (meshCentre l₀ j)| ≤ 1 := by
      intro x hx
      have hxc : ‖x - meshCentre l₀ j‖ ≤ l₀ := by
        have hx' : x ∈ meshSquare l₀ j := InverseAsm.openSquare_subset_closed _ _ hx
        exact (Trial.norm_sub_meshCentre_lt hl0 hx').le
      have h1 : |V x - V (meshCentre l₀ j)| ≤ K * l₀ ^ β :=
        (hcost.holder x _).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hxc hβ0.le) hK.le)
      have h2 : l₀ ^ β ≤ r ^ (8 * ξ) :=
        (Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by linarith : β - σ ≤ β)).trans hβpow
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * k₀)]
      refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK.le))
        (by positivity)).trans ?_
      have e' : 2 * k₀ * (K * r ^ (8 * ξ)) = 2 * K * r ^ (7 * ξ) := by
        have : r ^ (7 * ξ) = k₀ * r ^ (8 * ξ) := by
          rw [hk₀, ← Real.rpow_add hr0]; ring_nf
        rw [this]; ring
      rw [e']
      exact hs7
    have ie : IntegrableOn (fun x => lam * w x ^ 2 + ν * ‖p x‖ ^ 2) Λ :=
      (iw.const_mul lam).add (ip.const_mul ν)
    have hWtc : Continuous fun x => Real.exp (2 * k₀ * V x) :=
      Real.continuous_exp.comp (continuous_const.mul hVc)
    have h := weight_on_set (S := openSquare (meshCentre l₀ j) l₀)
      (f := fun x => E x * w x ^ 2) (e := fun x => lam * w x ^ 2 + ν * ‖p x‖ ^ 2) (V := V)
      (k := k₀) (B := B) (c := 2 * k₀ * V (meshCentre l₀ j))
      (InverseAsm.measurableSet_openSquare _ _)
      (fun x => mul_nonneg (hE0 x) (sq_nonneg _))
      (fun x => add_nonneg (mul_nonneg hlam0.le (sq_nonneg _))
        (mul_nonneg hν0.le (sq_nonneg _))) hB0 hosc' htr
      ((integrableOn_cont_mul hWtc iEw).mono_set hSΛ)
      ((integrableOn_cont_mul hWtc ie).mono_set hSΛ) (iEw.mono_set hSΛ) (ie.mono_set hSΛ)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hlam0.le (sq_nonneg _))
        (mul_nonneg hν0.le (sq_nonneg _)))))
    refine (mul_le_mul_of_nonneg_left hBle (Real.exp_pos _).le).trans_eq ?_
    rw [hC4]; ring
  have hBd : 16 * k₀ ^ 2 * (C4 * r ^ (6 * ξ)) ≤ 1 / 2 := by
    have e' : r ^ (4 * ξ) = k₀ ^ 2 * r ^ (6 * ξ) := by
      rw [hk₀, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      congr 1
      push_cast
      ring
    refine le_trans (le_of_eq ?_) hs4
    rw [e']; ring
  have hag := agmon hν0 hlam0 hl0 ψ hVq hsol T hT2 hT3 iEw hsquare hBd
  -- the energy near `3Q₀`
  set D := r⁻¹ with hD
  have hr3' : (3 : ℝ) ≤ D := by
    rw [hD, le_inv_comm₀ (by norm_num) hr0]
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hosc0 : ∀ x ∈ openSquare (0 : Plane) 4, |ψ x - ψ 0| ≤ D := by
    intro x hx
    have h := Metric.dist_le_diam_of_mem ((InverseAsm.isCompact_closedSquare (0 : Plane) 4).image
      ψ.continuous).isBounded (mem_image_of_mem ψ (InverseAsm.openSquare_subset_closed _ _ hx))
      (mem_image_of_mem ψ (show (0 : Plane) ∈ closedSquare (0 : Plane) 4 from fun i => by norm_num))
    rw [Real.dist_eq] at h
    exact h.trans hosc
  have hνr : r ≤ ν := by
    refine le_trans ?_ hν.1
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hγ.2.le
    rwa [Real.rpow_one] at this
  have hνD : ν⁻¹ ≤ D := inv_anti₀ hr0 hνr
  have hν1 : ν ≤ 1 := hν.2.le.trans (Real.rpow_le_one (by positivity) (by linarith) hγ.1.le)
  have hWU := energy_near (M := M) (D := D) hν0 hlam0.le ψ hχ
    (fun x hx => (hχ1 x hx).eq_of_nhds)
    (fun x hx => hM x (InverseAsm.openSquare_subset_closed _ _ hx)) hD1 hνD hν1 hosc0 hw01 hsol
    (U' := ⋃ j ∈ T, openSquare (meshCentre l₀ j) l₀)
    (MeasurableSet.biUnion T.countable_toSet fun _ _ => InverseAsm.measurableSet_openSquare _ _)
    (iUnion₂_subset hT2)
  have hQ4 : ∫ x in closedSquare (0 : Plane) 1, w x ^ 2 ≤
      2048 * M ^ 2 * D ^ 4 * Real.exp (-k₀) ^ 2 := by
    set I := ∫ x in closedSquare (0 : Plane) 1, w x ^ 2 with hI
    have h1 : lam⁻¹ ≤ D := by
      have h2 : lam⁻¹ = r ^ δ * r ^ (-F) := by
        rw [hlamdef, Real.rpow_neg hr0.le δ, Real.rpow_neg hr0.le F, mul_inv, inv_inv]
      rw [h2]
      have h3 : r ^ δ ≤ 1 := Real.rpow_le_one hr0.le hr1 hδ.le
      have h4 : r ^ (-F) ≤ D := by
        have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (show (-1 : ℝ) ≤ -F by linarith)
        rwa [Real.rpow_neg_one] at this
      calc r ^ δ * r ^ (-F) ≤ 1 * D := mul_le_mul h3 h4 (Real.rpow_nonneg hr0.le _) zero_le_one
        _ = D := one_mul _
    have h5 : lam * Real.exp (2 * k₀) * I ≤ 2048 * M ^ 2 * D ^ 3 :=
      hag.trans (by linarith)
    have h6 : Real.exp (-k₀) ^ 2 = (Real.exp (2 * k₀))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
    have h7 : I ≤ (2048 * M ^ 2 * D ^ 3) * lam⁻¹ * (Real.exp (2 * k₀))⁻¹ := by
      have h8 : 0 < lam * Real.exp (2 * k₀) := mul_pos hlam0 (Real.exp_pos _)
      rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ h8, mul_comm]
      exact h5
    rw [h6]
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.exp_pos _).le))
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2048 * M ^ 2 * D ^ 3 by positivity)
    exact this.trans_eq (by ring)
  -- the pointwise bound
  have hpt := hpoint ν lam D _ ψ w p y hν0 hlam0.le hw01 hwc hsol hosc0 hy hQ4
  have hsqrt : √(2048 * M ^ 2 * D ^ 4 * Real.exp (-k₀) ^ 2) =
      √2048 * M * D ^ 2 * Real.exp (-k₀) := by
    have h : 2048 * M ^ 2 * D ^ 4 * Real.exp (-k₀) ^ 2 =
        2048 * (M * D ^ 2 * Real.exp (-k₀)) ^ 2 := by ring
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  have hfac : CM * (1 + 2 * D / ν) * 4 ≤ CM * 12 * D ^ 2 := by
    have h1 : 2 * D / ν ≤ 2 * D ^ 2 := by
      rw [div_eq_mul_inv, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hνD (by positivity)
    have h3 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    have := mul_le_mul_of_nonneg_left (show 1 + 2 * D / ν ≤ 3 * D ^ 2 by linarith) hCM0.le
    linarith
  have hwy : w y ≤ C3 * D ^ 4 * Real.exp (-k₀) := by
    refine hpt.trans ?_
    rw [hsqrt]
    refine (mul_le_mul_of_nonneg_right hfac (by positivity)).trans ?_
    have h2 : CM * 12 * D ^ 2 * (√2048 * M * D ^ 2 * Real.exp (-k₀)) =
        (CM * 12 * √2048 * M) * D ^ 4 * Real.exp (-k₀) := by ring
    rw [h2, hC3]
    gcongr
    linarith
  -- conclusion
  have hfin : r ^ (-(N + 4)) = D ^ 4 * (r ^ N)⁻¹ := by
    rw [hD, inv_pow, neg_add, Real.rpow_add hr0, Real.rpow_neg hr0.le, Real.rpow_neg hr0.le,
      mul_comm]
    congr 2
    norm_num
  have hrN : 0 < r ^ N := Real.rpow_pos_of_pos hr0 _
  rw [hfin] at hsexp
  have h1 : D ^ 4 * Real.exp (-k₀) ≤ (Real.exp 1 * C3)⁻¹ * r ^ N := by
    have h2 := mul_le_mul_of_nonneg_right hsexp hrN.le
    have h3 : D ^ 4 * (r ^ N)⁻¹ * Real.exp (-k₀) * r ^ N = D ^ 4 * Real.exp (-k₀) := by
      field_simp
    rwa [h3] at h2
  calc Real.exp 1 * w y ≤ Real.exp 1 * (C3 * D ^ 4 * Real.exp (-k₀)) :=
        mul_le_mul_of_nonneg_left hwy (Real.exp_pos _).le
    _ = (Real.exp 1 * C3) * (D ^ 4 * Real.exp (-k₀)) := by ring
    _ ≤ (Real.exp 1 * C3) * ((Real.exp 1 * C3)⁻¹ * r ^ N) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = r ^ N := by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Lemma 13.4**. -/
theorem RingExit.proof : RingExit.Stmt := RingExit.proof_of ExitEquation.proof

end PlanarASD
