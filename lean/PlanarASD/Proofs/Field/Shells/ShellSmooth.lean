module

public import PlanarASD.Statements.Field.Shells
import Mathlib.Analysis.Calculus.ContDiff.Operations
import PlanarASD.Proofs.Field.Shells.ShellScaling
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Kernels.LongShells
import PlanarASD.Proofs.Gauss.Kernels.PartField

/-! # One shell is smooth

Proof of `ShellSmooth` (proof of Lemma 4.1). The change of the scale reduces the shell `3 ^ n` to
the shell `1`. The increments of the shell `1` are the difference of the increments of the shells
`l > 1 / 3` and of the shells `l > 1`, and `LongShells` applies to both. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

namespace Shells

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : Plane → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- The increments of the shell `1`, from the shells `l > 1 / 3` and `l > 1`. -/
private theorem increments_eq (hW : IsIsonormal W P) {γ : ℝ} {Y Z Z' : Ω → C(Plane, ℝ)}
    (hY : IsFieldOf (partKernel (shells {0}) (shellKernel γ φ)) W P Y)
    (hZ : IsFieldOf (partKernel (shells (Ioi (-1))) (streamKernel γ φ)) W P Z)
    (hZ' : IsFieldOf (partKernel (shells (Ioi 0)) (streamKernel γ φ)) W P Z') :
    ∀ᵐ ω ∂P, ∀ x, Y ω x = Z ω x - Z' ω x + Y ω 0 := by
  have h1 : ∀ x, ∀ᵐ ω ∂P, Y ω x = Z ω x - Z' ω x + Y ω 0 := fun x => by
    obtain ⟨g, g1, g2⟩ := hY.eval x
    obtain ⟨g₀, g₀1, g₀2⟩ := hY.eval 0
    obtain ⟨a, a1, a2⟩ := hZ.eval x
    obtain ⟨a', a1', a2'⟩ := hZ'.eval x
    have e : g - g₀ = a - a' := by
      refine Lp.ext ?_
      filter_upwards [g1, g₀1, a1, a1', Lp.coeFn_sub g g₀, Lp.coeFn_sub a a']
        with p b1 b2 b3 b4 b5 b6
      rw [b5, b6, Pi.sub_apply, Pi.sub_apply, b1, b2, b3, b4]
      simp only [partKernel, indicator, shells, mem_ofPred_eq, mem_singleton_iff, mem_Ioi,
        streamKernel]
      rcases lt_trichotomy p.1 0 with h | h | h
      · simp [h.ne, h.not_gt, show ¬ -1 < p.1 by omega]
      · simp [h]
      · simp [h.ne', h, show -1 < p.1 by omega]
    have e1 := Chaining.isonormal_sub_ae hW g g₀
    have e2 := Chaining.isonormal_sub_ae hW a a'
    rw [e] at e1
    filter_upwards [g2, g₀2, a2, a2', e1, e2] with ω b1 b2 b3 b4 b5 b6
    rw [b1, b2, b3, b4]
    linarith
  have h2 := ae_all_iff.2 fun i : ℕ => h1 (TopologicalSpace.denseSeq Plane i)
  filter_upwards [h2] with ω hω
  have := (TopologicalSpace.denseRange_denseSeq Plane).equalizer (Y ω).continuous
    (((Z ω).continuous.sub (Z' ω).continuous).add continuous_const) (funext hω)
  exact congrFun this

/-- The derivatives of a function are bounded by those of its increments and its value. -/
private theorem deriv_bound {f A A' : Plane → ℝ} {m : ℕ} {z : Plane} {c a a' : ℝ}
    (hA : ContDiff ℝ m A) (hA' : ContDiff ℝ m A') (hf : ∀ x, f x = A x - A' x + c)
    {s : Set Plane}
    (h : ∀ j ≤ m, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (fun y => A y - A z) x‖ ≤ a)
    (h' : ∀ j ≤ m, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (fun y => A' y - A' z) x‖ ≤ a') :
    ContDiff ℝ m f ∧ ∀ j ≤ m, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ |f z| + a + a' := by
  have e : f = fun x => ((A x - A z) - (A' x - A' z)) + f z := by
    funext x; rw [hf x, hf z]; ring
  have d : ContDiff ℝ m fun y => A y - A z := hA.sub contDiff_const
  have d' : ContDiff ℝ m fun y => A' y - A' z := hA'.sub contDiff_const
  refine ⟨by rw [e]; exact (d.sub d').add contDiff_const, fun j hj x hx => ?_⟩
  have hjm : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
  have hc : ‖iteratedFDeriv ℝ j (fun _ : Plane => f z) x‖ ≤ |f z| := by
    rcases eq_or_ne j 0 with rfl | h0
    · simp
    · rw [iteratedFDeriv_const_of_ne h0]; simp
  have e1 : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j (fun y => A y - A z) x -
      iteratedFDeriv ℝ j (fun y => A' y - A' z) x +
        iteratedFDeriv ℝ j (fun _ : Plane => f z) x := by
    conv_lhs => rw [e]
    have k := (d.of_le hjm).contDiffAt (x := x)
    have k' := (d'.of_le hjm).contDiffAt (x := x)
    exact (iteratedFDeriv_add_apply (k.sub k') contDiffAt_const).trans
      (congrArg (· + _) (iteratedFDeriv_sub_apply k k'))
  rw [e1]
  have := norm_add_le (iteratedFDeriv ℝ j (fun y => A y - A z) x -
    iteratedFDeriv ℝ j (fun y => A' y - A' z) x) (iteratedFDeriv ℝ j (fun _ : Plane => f z) x)
  have := norm_sub_le (iteratedFDeriv ℝ j (fun y => A y - A z) x)
    (iteratedFDeriv ℝ j (fun y => A' y - A' z) x)
  linarith [h j hj x hx, h' j hj x hx]

private theorem add_pow_le (a b c : ℝ≥0∞) (q : ℕ) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  have h : a + b + c ≤ 3 * max (max a b) c := by
    have h1 : a ≤ max (max a b) c := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : b ≤ max (max a b) c := (le_max_right _ _).trans (le_max_left _ _)
    calc a + b + c ≤ max (max a b) c + max (max a b) c + max (max a b) c :=
          add_le_add (add_le_add h1 h2) (le_max_right _ _)
      _ = _ := by ring
  refine (pow_le_pow_left' h q).trans ?_
  rw [mul_pow]
  gcongr
  rcases max_choice (max a b) c with h | h <;> rw [h]
  · rcases max_choice a b with h | h <;> rw [h]
    · exact le_self_add.trans le_self_add
    · exact le_add_self.trans le_self_add
  · exact le_add_self

/-- Smoothness of the shell `1`, with the moments of the derivatives. -/
private theorem unit_shell (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b)
    (m q : ℕ) :
    ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
      ∀ Y : Ω → C(Plane, ℝ), IsFieldOf (partKernel (shells {0}) (shellKernel γ φ)) W P Y →
      (∀ᵐ ω ∂P, ContDiff ℝ m (Y ω)) ∧ ∀ z : Plane, ∃ N : Ω → ℝ, Measurable N ∧
        (∀ᵐ ω ∂P, ∀ j ≤ m, ∀ x ∈ Metric.closedBall z 1, ‖iteratedFDeriv ℝ j (Y ω) x‖ ≤ N ω) ∧
        ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := LongShells.proof φ μ hφ hμ b hb m q 1 1
  obtain ⟨B, -, hB⟩ := exists_partKernel_bound hφ hμ
  obtain ⟨G, hG0, hG⟩ := exists_moment_bound q B
  refine ⟨3 ^ q * (G + |C| * 3 ^ q + |C|), fun γ hγ Ω _ P _ W hW Y hY => ?_⟩
  have hγ1 : |γ| ≤ 1 := abs_le.2 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨Z, hZ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ' _
    (measurableSet_shells (Ioi (-1)))).1
  obtain ⟨Z', hZ'⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ' _
    (measurableSet_shells (Ioi 0))).1
  obtain ⟨s, t⟩ := hC γ hγ Ω P W hW (-1) Z (by norm_num) hZ
  obtain ⟨s', t'⟩ := hC γ hγ Ω P W hW 0 Z' (by norm_num) hZ'
  have hinc := increments_eq hW hY hZ hZ'
  have key : ∀ z : Plane, ∃ N : Ω → ℝ, Measurable N ∧
      (∀ᵐ ω ∂P, ContDiff ℝ m (Y ω) ∧
        ∀ j ≤ m, ∀ x ∈ Metric.closedBall z 1, ‖iteratedFDeriv ℝ j (Y ω) x‖ ≤ N ω) ∧
      ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (3 ^ q * (G + |C| * 3 ^ q + |C|)) := by
    intro z
    obtain ⟨N, n1, n2, n3⟩ := t z
    obtain ⟨N', n1', n2', n3'⟩ := t' z
    have hYm : Measurable fun ω => Y ω z :=
      (continuous_eval_const z).measurable.comp hY.measurable
    refine ⟨fun ω => |Y ω z| + N ω + N' ω, (hYm.norm.add n1).add n1', ?_, ?_⟩
    · filter_upwards [s, s', n2, n2', hinc] with ω b1 b2 b3 b4 b5
      exact deriv_bound b1 b2 b5 b3 b4
    · obtain ⟨g, g1, g2⟩ := hY.eval z
      have m1 : ∫⁻ ω, ‖Y ω z‖ₑ ^ q ∂P ≤ ENNReal.ofReal G := by
        have e : ∀ᵐ ω ∂P, ‖Y ω z‖ₑ ^ q = ‖W g ω‖ₑ ^ q :=
          g2.mono fun ω h => congrArg (fun t : ℝ => ‖t‖ₑ ^ q) h
        rw [lintegral_congr_ae e]
        refine hG hW g ?_
        rw [Lp.enorm_def, eLpNorm_congr_ae g1]
        simpa using hB γ hγ1 0 z
      have m2 : ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (|C| * 3 ^ q) := by
        refine n3.trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg _)
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        nlinarith [mul_nonneg hγ'.1.le (Nat.cast_nonneg (α := ℝ) q)]
      have m3 : ∫⁻ ω, ‖N' ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal |C| := by
        refine n3'.trans (ENNReal.ofReal_le_ofReal ?_)
        simpa using le_abs_self C
      calc ∫⁻ ω, ‖|Y ω z| + N ω + N' ω‖ₑ ^ q ∂P
          ≤ ∫⁻ ω, 3 ^ q * (‖Y ω z‖ₑ ^ q + ‖N ω‖ₑ ^ q + ‖N' ω‖ₑ ^ q) ∂P := by
            refine lintegral_mono fun ω => (pow_le_pow_left' ?_ q).trans (add_pow_le _ _ _ q)
            refine (enorm_add_le _ _).trans (add_le_add_left ((enorm_add_le _ _).trans_eq ?_) _)
            rw [Real.enorm_abs]
        _ = 3 ^ q * (∫⁻ ω, ‖Y ω z‖ₑ ^ q ∂P + ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P + ∫⁻ ω, ‖N' ω‖ₑ ^ q ∂P) := by
            rw [lintegral_const_mul' _ _ (by simp),
              lintegral_add_right _ (n1'.enorm.pow_const q),
              lintegral_add_right _ (n1.enorm.pow_const q)]
        _ ≤ 3 ^ q * (ENNReal.ofReal G + ENNReal.ofReal (|C| * 3 ^ q) + ENNReal.ofReal |C|) := by
            gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (p := 3 ^ q) (by positivity), ENNReal.ofReal_add (by positivity)
              (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨_, _, h, _⟩ := key 0
    exact h.mono fun ω hω => hω.1
  · obtain ⟨N, h1, h2, h3⟩ := key z
    exact ⟨N, h1, h2.mono fun ω hω => hω.2, h3⟩

end Shells

open Shells in
/-- `ShellSmooth`, proof of Lemma 4.1, from `LongShells` and `PartFieldExists`. -/
theorem ShellSmooth.proof : ShellSmooth.Stmt := by
  intro φ μ _ hφ hμ b hb m q
  obtain ⟨C, hC⟩ := unit_shell hφ hμ hb m q
  refine ⟨C, fun γ hγ Ω _ P _ W hW n X hX => ?_⟩
  have hγ1 : |γ| ≤ 1 := abs_le.2 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  obtain ⟨W', hW', hY⟩ := exists_unit_noise hφ hμ hγ1 hW n hX
  obtain ⟨h1, h2⟩ := hC γ hγ Ω P W' hW' _ hY
  set Y : Ω → C(Plane, ℝ) := fun ω =>
    (3 : ℝ) ^ (-(γ * n)) • (X ω).comp ⟨fun x : Plane => (3 : ℝ) ^ n • x, by fun_prop⟩ with hYd
  have e : ∀ ω, (X ω : Plane → ℝ) =
      fun x => (3 : ℝ) ^ (γ * n) • Y ω (((3 : ℝ) ^ n)⁻¹ • x) := fun ω => by
    funext x
    change X ω x = (3 : ℝ) ^ (γ * n) *
      ((3 : ℝ) ^ (-(γ * n)) * X ω ((3 : ℝ) ^ n • ((3 : ℝ) ^ n)⁻¹ • x))
    rw [smul_inv_smul₀ h3.ne', ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel,
      Real.rpow_zero, one_mul]
  refine ⟨h1.mono fun ω hω => ?_, fun z => ?_⟩
  · rw [e]
    exact (hω.comp (contDiff_const_smul _)).const_smul _
  · obtain ⟨N, n1, n2, n3⟩ := h2 (((3 : ℝ) ^ n)⁻¹ • z)
    refine ⟨N, n1, ?_, n3⟩
    filter_upwards [h1, n2] with ω hω hN j hj x hx
    have hYj : ContDiff ℝ j (Y ω) := hω.of_le (by exact_mod_cast hj)
    have hx' : ((3 : ℝ) ^ n)⁻¹ • x ∈ Metric.closedBall (((3 : ℝ) ^ n)⁻¹ • z) 1 := by
      rw [mem_closedBall_iff_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h3.le),
        inv_mul_le_iff₀ h3, mul_one]
      exact mem_closedBall_iff_norm.1 hx
    have hd : ContDiff ℝ j fun x : Plane => Y ω (((3 : ℝ) ^ n)⁻¹ • x) :=
      hYj.comp (contDiff_const_smul _)
    rw [e, iteratedFDeriv_const_smul_apply' hd.contDiffAt,
      iteratedFDeriv_comp_const_smul _ hYj, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_comm (N ω)]
    have e2 : (3 : ℝ) ^ (γ * n) * ((3 : ℝ) ^ n)⁻¹ ^ j = (3 : ℝ) ^ ((γ - j) * n) := by
      rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul_natCast
        (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (hN j hj _ hx') (by positivity)

end PlanarASD
