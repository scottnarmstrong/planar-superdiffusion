module

public import PlanarASD.Proofs.Contours.Lines.Classical
public import PlanarASD.Proofs.Contours.Lines.Groups
public import PlanarASD.Proofs.Contours.Lines.Squares
public import PlanarASD.Proofs.Contours.Lines.TwoHeights
public import PlanarASD.Proofs.PDE.Smooth.Interior
public import PlanarASD.Proofs.PDE.Smooth.Potential
public import PlanarASD.Proofs.Topology.MaximumPrinciple

/-! **Proposition 9.2 for a smooth stream** (`NarrowSmooth.Stmt`). The point of a level
`t ∈ u(K)` lies on a compact connected part of `{u = t} ∩ Q(a)` of diameter at least `a`, by the
maximum principle. Either `ψ` varies by more than `d` on it, (9.8), or it lies in a
narrow band of `ψ`, (9.15). No critical values are discarded. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace ContDiff

namespace PlanarASD.CurveLines

/-- The boundary of a square is connected. -/
lemma isConnected_frontier_square (z : Plane) {l : ℝ} (hl : 0 < l) :
    IsConnected (frontier (closedSquare z l)) := by
  have e : frontier (closedSquare z l) = range (bd z l) := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · obtain ⟨α, hα⟩ := exists_bd_eq hw
      exact ⟨α, hα.symm⟩
    · rintro _ ⟨α, rfl⟩
      exact bd_mem_frontier hl α
  rw [e]
  exact isConnected_range (continuous_bd z l)

/-- The component of a point of `Q(2a)` in its level set in `Q(a)` is a compact connected set of
diameter at least `a`, proof of Proposition 9.2. -/
lemma long_component (mp : WeakMaximumPrinciple.Stmt) {z : Plane} {a ν : ℝ} {ψ u : Plane → ℝ}
    (a0 : 0 < a) (a8 : a ≤ 1 / 8) (ν0 : 0 < ν) (hu : ContDiffOn ℝ 2 u (openSquare z 1))
    (hψ : ContDiffOn ℝ 1 ψ (openSquare z 1))
    (eq : ∀ x ∈ openSquare z 1, ν * (part 0 (part 0 u) x + part 1 (part 1 u) x) +
      part 1 ψ x * part 0 u x - part 0 ψ x * part 1 u x = 0)
    {x : Plane} (hx : x ∈ innerSquare z (2 * a)) :
    ∃ E ⊆ innerSquare z a, IsCompact E ∧ IsConnected E ∧ a ≤ Metric.diam E ∧
      (∀ y ∈ E, u y = u x) ∧ x ∈ E := by
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  set D := innerSquare z a with hD
  have l0 : 0 < 1 - 2 * a := by linarith
  have DQ : D ⊆ openSquare z 1 := fun y hy i => (hy i).trans_lt (by linarith)
  have Dc : IsCompact D := isCompact_square _ _
  have Dconv : Convex ℝ D := by
    have e : D = closure (openSquare z (1 - 2 * a)) := by
      refine Subset.antisymm (fun w hw => ?_) (closure_minimal (fun w hw i => (hw i).le)
        (isClosed_closedSquare _ _))
      have h : Filter.Tendsto (fun t : ℝ => z + t • (w - z)) (nhdsWithin 1 (Iio 1))
          (nhds w) := by
        have h1 : Continuous fun t : ℝ => z + t • (w - z) := by fun_prop
        have h2 := h1.tendsto 1
        rw [one_smul, add_sub_cancel] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      intro i
      have e : (z + t • (w - z)) i - z i = t * (w i - z i) := by
        change z i + t * (w i - z i) - z i = _
        ring
      rw [e, abs_mul, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_left (hw i) ht.1.le).trans_lt
        (mul_lt_of_lt_one_left (by linarith) ht.2)
    rw [e]
    exact (convex_square z _).closure
  have xD : x ∈ interior D := by
    rw [hD, innerSquare, interior_closedSquare]
    exact fun i => (hx i).trans_lt (by linarith)
  have uD : ContinuousOn u D := hu.continuousOn.mono DQ
  have hmp : ∀ W : Set Plane, IsOpen W → closure W ⊆ interior D → ∀ w ∈ W,
      (∃ y ∈ frontier W, u y ≤ u w) ∧ ∃ y ∈ frontier W, u w ≤ u y := by
    intro W hW hcl w hw
    have cQ : closure W ⊆ openSquare z 1 := hcl.trans (interior_subset.trans DQ)
    have WQ : W ⊆ openSquare z 1 := subset_closure.trans cQ
    set b : Plane → Plane := fun y => !₂[part 1 ψ y, -part 0 ψ y] with hb
    have bc : ContinuousOn b (openSquare z 1) := by
      have d : ∀ i, ContinuousOn (part i ψ) (openSquare z 1) := fun i =>
        (contDiffOn_part Q1o (m := 0) (n := 1) hψ le_rfl i).continuousOn
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      fin_cases i
      · exact d 1
      · exact (d 0).neg
    refine mp W u ν b hW ((Dc.isBounded.subset (subset_closure.trans
      (hcl.trans interior_subset)))) (hu.mono WQ) (hu.continuousOn.mono cQ) ν0 (bc.mono cQ)
      (fun y hy => ?_) w hw
    have hyQ := WQ hy
    have c2 : ContDiffAt ℝ 2 u y := hu.contDiffAt (Q1o.mem_nhds hyQ)
    have e : ⟪b y, gradient u y⟫ = part 1 ψ y * part 0 u y - part 0 ψ y * part 1 u y := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        grad_apply]
      change part 0 u y * part 1 ψ y + part 1 u y * -part 0 ψ y = _
      ring
    rw [laplacian_eq c2, e]
    have := eq y hyQ
    linarith
  have fr : IsConnected (frontier D) := isConnected_frontier_square z l0
  have meet := level_component_meets_frontier Dconv Dc fr uD hmp xD
  set E := connectedComponentIn (D ∩ {w | u w = u x}) x with hE
  have xM : x ∈ D ∩ {w | u w = u x} := ⟨interior_subset xD, rfl⟩
  have Mc : IsCompact (D ∩ {w | u w = u x}) := Dc.of_isClosed_subset
    (uD.preimage_isClosed_of_isClosed Dc.isClosed (isClosed_singleton (x := u x)))
    inter_subset_left
  have EM : E ⊆ D ∩ {w | u w = u x} := connectedComponentIn_subset _ _
  have Ec : IsCompact E := Mc.of_isClosed_subset
    (isClosed_connectedComponentIn_of_isClosed Mc.isClosed x) EM
  refine ⟨E, EM.trans inter_subset_left, Ec, isConnected_connectedComponentIn_iff.2 xM, ?_,
    ⟨fun y hy => (EM hy).2, mem_connectedComponentIn xM⟩⟩
  obtain ⟨w, hwE, hwD⟩ := meet
  have xE : x ∈ E := mem_connectedComponentIn xM
  refine le_trans ?_ (Metric.dist_le_diam_of_mem Ec.isBounded hwE xE)
  rw [hD, innerSquare, mem_frontier_closedSquare_iff] at hwD
  have key : ∀ i, |w i - z i| = (1 - 2 * a) / 2 → a ≤ dist w x := by
    intro i hi
    have h1 : |x i - z i| ≤ (1 - 2 * (2 * a)) / 2 := hx i
    have h2 : a ≤ |w i - x i| := by
      have := abs_sub_abs_le_abs_sub (w i - z i) (x i - z i)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have h3 := PiLp.norm_apply_le (w - x) i
    rw [dist_eq_norm]
    refine h2.trans (le_trans (le_of_eq ?_) h3)
    rfl
  unfold supDist at hwD
  rcases max_choice |w 0 - z 0| |w 1 - z 1| with h | h
  · exact key 0 (h ▸ hwD)
  · exact key 1 (h ▸ hwD)

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines

/-- **Proposition 9.2 for a smooth stream**. -/
theorem NarrowSmooth.proof : NarrowSmooth.Stmt := by
  intro γ a s β lam A hd'
  obtain ⟨C1, M, C10, M0, two⟩ :=
    TwoHeights.proof a s β A hd'.inset hd'.order hd'.holder hd'.sum
  obtain ⟨C2, C20, rem⟩ :=
    RemainingLevels.proof γ a s lam A hd'.gamma hd'.inset hd'.order hd'.area
  refine ⟨C1 + C2, M, add_pos C10 C20, M0, fun z ψ ψ' hfew hψ' hsm ν hν u p hsol hu d hd
    hclose K hK hKc hKconn hosc x hx y hy => ?_⟩
  have a0 : 0 < a := hd'.inset.1
  have a8 : a ≤ 1 / 8 := hd'.inset.2
  have ν0 : 0 < ν := hν.1
  have d0 : 0 < d := hd.1
  have d1 : d ≤ 1 := hd.2.trans (by norm_num)
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  -- `u` is smooth
  have ψLp : MemLp ψ' ∞ (volume.restrict (openSquare z 1)) := by
    obtain ⟨B, hB⟩ := (isCompact_square z 1).exists_bound_of_continuousOn
      hsm.continuous.continuousOn
    refine memLp_top_of_bound hsm.continuous.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem Q1o.measurableSet] with w hw
    exact hB w fun i => (hw i).le
  have usm : ContDiffOn ℝ (⊤ : ℕ∞) u (openSquare z 1) := by
    obtain ⟨w, hw, hwu⟩ :=
      InteriorSmooth.proof _ Q1o ν ν0 ψ' hsm ψLp u p hsol
    have e : EqOn u w (openSquare z 1) :=
      Measure.eqOn_open_of_ae_eq hwu.symm Q1o hu hw.continuousOn
    exact hw.congr e
  have u2 : ContDiffOn ℝ 2 u (openSquare z 1) :=
    usm.of_le (WithTop.coe_le_coe.mpr le_top)
  have u3 : ContDiffOn ℝ 3 u (openSquare z 1) :=
    usm.of_le (WithTop.coe_le_coe.mpr le_top)
  have ψ1 : ContDiffOn ℝ 1 ψ' (openSquare z 1) :=
    (hsm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have eq := strong_equation Q1o hsol u2 ψ1
  obtain ⟨v, v2, hv⟩ := exists_conjugate CurlFreePotential.proof Q1o (convex_square z 1) u3
    ψ1 eq
  -- the two sets of levels
  have T1 := two z ψ' u v hψ' u2 v2 ν hν hv d hd
  have T2 := rem z ψ u hfew hu d hd (ψ x)
  set S1 := {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ w ∈ S, u w = t) ∧
    ∃ w ∈ S, ∃ w' ∈ S, d < ψ' w - ψ' w'} with hS1
  set S2 := {t : ℝ | ∃ E ⊆ innerSquare z a, IsCompact E ∧ IsConnected E ∧ a ≤ Metric.diam E ∧
    ∀ w ∈ E, u w = t ∧ |ψ w - ψ x| ≤ 3 * d} with hS2
  have K2a : K ⊆ innerSquare z a := fun w hw i => (hK hw i).trans (by linarith)
  have Qa1 : innerSquare z a ⊆ closedSquare z 1 := fun w hw i => (hw i).trans (by linarith)
  have KQ : K ⊆ openSquare z 1 := fun w hw i => (hK hw i).trans_lt (by linarith)
  have cover : u '' K ⊆ S1 ∪ S2 := by
    rintro t ⟨w, hw, rfl⟩
    obtain ⟨E, hE, hEc, hEconn, hdiam, hEu, hwE⟩ :=
      long_component WeakMaximumPrinciple.proof a0 a8 ν0 u2 ψ1 eq (hK hw)
    by_cases h : ∃ e ∈ E, ∃ e' ∈ E, d < ψ' e - ψ' e'
    · exact Or.inl ⟨E, hE, hEconn.isPreconnected, hEu, h⟩
    refine Or.inr ⟨E, hE, hEc, hEconn, hdiam, fun e he => ⟨hEu e he, ?_⟩⟩
    push Not at h
    have c1 := abs_le.1 (hclose e (Qa1 (hE he)))
    have c2 := abs_le.1 (hclose w (Qa1 (K2a hw)))
    have o1 := h e he w hwE
    have o2 := h w hwE e he
    have o3 := abs_le.1 (hosc w hw x hx)
    rw [abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, o3.1, o3.2]
  -- the oscillation of `u` on `K` is at most the measure of `u '' K`
  have uK : ContinuousOn u K := hu.mono KQ
  have len : ENNReal.ofReal |u x - u y| ≤ volume (u '' K) := by
    have conn : IsPreconnected (u '' K) := hKconn.isPreconnected.image u uK
    have sub : uIcc (u x) (u y) ⊆ u '' K :=
      conn.ordConnected.uIcc_subset (mem_image_of_mem u hx) (mem_image_of_mem u hy)
    refine le_trans (le_of_eq ?_) (measure_mono sub)
    rw [uIcc, Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  set η := bandExponent γ s lam with hη
  have η1 : η ≤ 1 := min_le_left _ _
  have e1 : d ≤ d ^ η := by
    have := Real.rpow_le_rpow_of_exponent_ge d0 d1 η1
    rwa [Real.rpow_one] at this
  have e2 : d ^ ((2 * s - 2 + lam) / (2 * γ)) ≤ d ^ η :=
    Real.rpow_le_rpow_of_exponent_ge d0 d1 (min_le_right _ _)
  have dM : 0 ≤ d ^ (-M) := Real.rpow_nonneg d0.le _
  have dη : 0 ≤ d ^ η := Real.rpow_nonneg d0.le _
  calc ENNReal.ofReal |u x - u y| ≤ volume S1 + volume S2 :=
        len.trans ((measure_mono cover).trans (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (C1 * d) * hsSize s z u +
          ENNReal.ofReal (C1 * d ^ (-M)) * dissipationRoot ν z (∇ u)) +
          ENNReal.ofReal (C2 * d ^ ((2 * s - 2 + lam) / (2 * γ))) * hsSize s z u :=
        add_le_add T1 T2
    _ ≤ (ENNReal.ofReal (C1 * d ^ η) * hsSize s z u +
          ENNReal.ofReal ((C1 + C2) * d ^ (-M)) * dissipationRoot ν z p) +
          ENNReal.ofReal (C2 * d ^ η) * hsSize s z u := by
        have diss : dissipationRoot ν z (∇ u) = dissipationRoot ν z p := by
          have h : ∫⁻ w in openSquare z 1, ‖∇ u w‖ₑ ^ 2 =
              ∫⁻ w in openSquare z 1, ‖p w‖ₑ ^ 2 :=
            lintegral_congr_ae ((grad_ae_eq Q1o hsol.toIsH1 u2).mono fun w hw => by
              simp only [hw])
          unfold dissipationRoot
          rw [h]
        rw [diss]
        refine add_le_add (add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _))
          (mul_le_mul_left ?_ _)
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e1 C10.le)
        · exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right C20.le) dM)
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e2 C20.le)
    _ = ENNReal.ofReal ((C1 + C2) * d ^ η) * hsSize s z u +
          ENNReal.ofReal ((C1 + C2) * d ^ (-M)) * dissipationRoot ν z p := by
        rw [add_right_comm, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg C10.le dη)
          (mul_nonneg C20.le dη), ← add_mul C1 C2]

end PlanarASD

end
