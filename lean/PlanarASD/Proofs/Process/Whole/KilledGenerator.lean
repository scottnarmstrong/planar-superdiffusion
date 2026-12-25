module

public import PlanarASD.Statements.Background.Process.KilledProcess
public import PlanarASD.Proofs.Process.Whole.Exhaustion
public import PlanarASD.Proofs.Process.Whole.KilledLaw
import PlanarASD.Proofs.Process.Whole.Compare
import PlanarASD.Proofs.Process.Whole.Inner
import PlanarASD.Proofs.Process.Whole.ShortTime
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.Process.Whole.SquareResolvent
import PlanarASD.Proofs.Process.Whole.Survival
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.PDE.Resolvent.Equation

/-! # The killed process has the generator

Proof of `KilledGenerator.Stmt` (§12.1, Definition 12.1, proof of Proposition 12.4).
The law of `X_t` on `t < τ_U` is a semigroup below the transition kernels. It is above the
semigroups of the inner squares (observe the path at dyadic times), and its survival resolvent is at
most the one of `U` (short times and the energy of the positive part). So it is the semigroup of
`U`. This replaces the potentials outside the square in the paper. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

namespace Whole

variable {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane} {P : Kernel Plane Path}
  {K : ℕ → ℝ → Kernel Plane Plane} {T : ℝ → Kernel Plane Plane}

/-- The survival resolvent of an inner square is at most the resolvent of the square. -/
private theorem survival_inner_le (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) (hν : 0 < ν)
    (hψ : Continuous ψ) (hP : IsMarkovFamily P) (hT : IsExhaustion ν ψ K T)
    (hPT : ∀ t : ℝ≥0, 0 < t → ∀ x, (P x).map (fun ω => ω t) = T t x) (hl : 0 < l)
    {k : ℝ → Kernel Plane Plane} (hk : IsSquareKernel ν ψ (openSquare z l) k) (n : ℕ) :
    ∀ᵐ x ∂(volume.restrict (openSquare z l)),
      survival P (openSquare z (innerSide l n)) 1 x ≤
        ENNReal.ofReal (lap k 1 (fun _ => 1) x) := by
  set V := openSquare z (innerSide l n) with hV
  have hVo : IsOpen V := Resolvent.isOpen_openSquare _ _
  obtain ⟨k', hk'⟩ := exists_squareKernel H hν hψ (show 0 < l + 2 by positivity) z
  have hmargin : ∀ x ∈ V, openSquare x (2 * 1) ⊆ openSquare z (l + 2) := by
    intro x hx y hy i
    have h1 := hy i
    have h2 := hx i
    have h3 := innerSide_lt hl n
    have h4 := abs_sub_le (y i) (x i) (z i)
    linarith
  obtain ⟨c, hc, hdef⟩ := hk'.deficit_le H hE hν hψ one_pos hmargin
  have hkP : ∀ t : ℝ≥0, 0 < t → ∀ y, k' t y ≤ (P y).map fun ω => ω t := fun t ht y => by
    rw [hPT t ht y]
    exact hT.square_le H hν hψ hk' ht y
  have hbm : BM fun x => (survival P V 1 x).toReal := hP.bm_survival hVo one_pos
  have hbmn : ∀ m : ℕ, BM fun x => ((m : ℝ) + 1) * (survival P V 1 x).toReal := fun m => by
    simpa using (BM.const 0).add_mul hbm ((m : ℝ) + 1)
  have hC : IsCompact (closure V) :=
    (isCompact_closedBall z |innerSide l n|).closure_of_subset
      (Resolvent.openSquare_subset_closedBall _ _)
  have h1 := le_solution_of_approx (z := z) (l := l + 2) hν hψ one_pos hbm
    (fun x => ENNReal.toReal_nonneg) (V := V) (C := closure V)
    (fun x hx => by rw [hP.survival_off hx, ENNReal.toReal_zero]) subset_closure hC
    (c := 2 * c / 1) (by positivity)
    (fun m => hk'.solution_lap H hν hψ (by positivity) (by positivity) (hbmn m))
    (fun m => ae_of_all _ fun x hx =>
      hP.survival_approx hVo one_pos hk' hkP (hdef x hx) (by positivity))
    (closure_inner_subset hl n) (square_subset (by linarith) z)
    (hk.solution_lap H hν hψ hl one_pos (BM.const 1))
  filter_upwards [h1] with x hx
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hP.survival_le (V := V) one_pos x))]
  exact ENNReal.ofReal_le_ofReal hx

/-- The survival probabilities of the inner squares increase to the one of the square. -/
private theorem survival_eq_iSup (hP : IsMarkovFamily P) (hl : 0 < l) (x : Plane) :
    survival P (openSquare z l) 1 x = ⨆ n, survival P (openSquare z (innerSide l n)) 1 x := by
  have hmono : ∀ t : ℝ≥0, Monotone fun n => stays (openSquare z (innerSide l n)) t :=
    fun t a b hab => stays_mono (square_subset (innerSide_mono hl hab) z) t
  have hU : ∀ t : ℝ≥0, stays (openSquare z l) t =
      ⋃ n, stays (openSquare z (innerSide l n)) t := by
    intro t
    refine Subset.antisymm (fun ω hω => ?_)
      (iUnion_subset fun n => stays_mono (square_subset (innerSide_lt hl n).le z) t)
    have hc : IsCompact (ω '' Icc 0 t) := isCompact_Icc.image ω.continuous
    obtain ⟨n, hn⟩ := (compact_subset_inner hl hc (by
      rintro _ ⟨s, hs, rfl⟩
      exact hω s hs.2)).exists
    exact mem_iUnion.2 ⟨n, fun s hs => hn ⟨s, ⟨bot_le, hs⟩, rfl⟩⟩
  have hm : ∀ n, Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-1 * t)) *
      P x (stays (openSquare z (innerSide l n)) t.toNNReal) := fun n =>
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_id.const_mul (-1)))).mul
      ((hP.measurable_stays (Resolvent.isOpen_openSquare _ _)).comp measurable_prodMk_right)
  simp only [survival]
  rw [← lintegral_iSup hm fun a b hab t => mul_le_mul_right (measure_mono (hmono _ hab)) _]
  refine lintegral_congr fun t => ?_
  rw [hU, (hmono _).measure_iUnion, ENNReal.mul_iSup]

/-- The law of `X_t` on `t < τ_U` is the kernel of the square `U`. -/
theorem killedLaw_eq (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) (hν : 0 < ν)
    (hψ : Continuous ψ) (hP : IsMarkovFamily P) (hT : IsExhaustion ν ψ K T)
    (hPT : ∀ t : ℝ≥0, 0 < t → ∀ x, (P x).map (fun ω => ω t) = T t x) (hl : 0 < l)
    {k : ℝ → Kernel Plane Plane} (hk : IsSquareKernel ν ψ (openSquare z l) k) {t : ℝ}
    (ht : 0 < t) {x : Plane} (hx : x ∈ openSquare z l) :
    killedLaw P (openSquare z l) t.toNNReal x = k t x := by
  have hUo : IsOpen (openSquare z l) := Resolvent.isOpen_openSquare z l
  have hTac : ∀ t, 0 < t → ∀ x, T t x ≪ volume := by
    obtain ⟨C, hC, hn⟩ := IsSquareKernel.nash H.nash
    intro t ht x M hM
    obtain ⟨N, hMN, hN, hN0⟩ := exists_measurable_superset_of_null hM
    refine measure_mono_null hMN ?_
    rw [hT.sup t ht x N hN, ENNReal.iSup_eq_zero]
    intro m
    have h1 := hn ν _ ψ 0 (K m) hν hψ (hT.square m) t ht x (N.indicator 1)
      (measurable_one.indicator hN)
    have h2 : ∫⁻ y, (N.indicator (1 : Plane → ℝ≥0∞) y) ^ 2 = 0 := by
      have : (fun y => (N.indicator (1 : Plane → ℝ≥0∞) y) ^ 2) = N.indicator 1 := by
        funext y
        by_cases hy : y ∈ N <;> simp [hy]
      rw [this, lintegral_indicator_one hN, hN0]
    rw [lintegral_indicator_one hN, h2, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h1
    exact le_antisymm h1 zero_le
  refine hk.eq_of_survival (lam := 1) H hE hν hψ hl one_pos
    (B := fun t x => killedLaw P (openSquare z l) t.toNNReal x)
    (fun n k' hk' t ht x => ?_) (fun t _ x => hP.univ_le_one _ x)
    (fun t _ x => killedLaw_compl hUo _ x) (fun t ht x => ?_) (fun s t hs ht x => ?_) ?_ ?_ ht hx
  · have h1 := hP.kernel_le_killedLaw (Resolvent.isOpen_openSquare _ _).measurableSet
      (closure_inner_subset hl n) hk'.zero (fun s t hs ht => hk'.add H hν hψ hs ht) hk'.compl
      hk'.off (fun t ht y => by
        rw [hPT t ht y]
        exact hT.square_le H hν hψ hk' ht y) (Real.toNNReal_pos.2 ht) x
    rwa [Real.coe_toNNReal t ht.le] at h1
  · have h1 := killedLaw_le (P := P) (U := openSquare z l) t.toNNReal x
    rw [hPT _ (Real.toNNReal_pos.2 ht), Real.coe_toNNReal t ht.le] at h1
    exact (Measure.absolutelyContinuous_of_le h1).trans (hTac t ht x)
  · rw [Real.toNNReal_add hs.le ht.le]
    exact hP.killedLaw_add hUo _ _ x MeasurableSet.univ
  · simp only [killedLaw_univ]
    exact (hP.measurable_stays hUo).indicator (measurableSet_Ioi.prod MeasurableSet.univ)
  · filter_upwards [ae_all_iff.2 fun n => survival_inner_le H hE hν hψ hP hT hPT hl hk n]
      with y hy
    simp only [killedLaw_univ]
    change survival P (openSquare z l) 1 y ≤ _
    rw [survival_eq_iSup hP hl]
    exact iSup_le hy

/-- The kernels of `IsSquareLimit` are determined. -/
theorem eq_of_isSquareLimit (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    (hT : IsExhaustion ν ψ K T) {S : ℝ≥0 → Kernel Plane Plane} (hS : IsSquareLimit ν ψ S)
    {t : ℝ≥0} (ht : 0 < t) (x : Plane) (h1 : IsFiniteMeasure (S t x)) : S t x = T t x := by
  have h2 : IsFiniteMeasure (T t x) :=
    ⟨(hT.le_one t t.2 x).trans_lt ENNReal.one_lt_top⟩
  ext A hA
  have hf : ∀ y, 0 ≤ A.indicator (fun _ => (1 : ℝ)) y ∧ A.indicator (fun _ => (1 : ℝ)) y ≤ 1 :=
    fun y => by by_cases hy : y ∈ A <;> simp [hy]
  have hbm : BM (A.indicator fun _ => (1 : ℝ)) := BM.indicator_one hA
  have hu : ∀ m : ℕ, IsDirichletEvolution ν ψ (openSquare 0 (2 * (m + 1)))
      (A.indicator fun _ => (1 : ℝ))
      (fun t x => ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(K m t x)) ∧
      ContinuousOn (Function.uncurry fun t x => ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(K m t x))
        (Ioi 0 ×ˢ openSquare 0 (2 * (m + 1))) := fun m =>
    ⟨(hT.square m).evolution _ hbm, (hT.square m).continuousOn _ hbm⟩
  have h3 := tendsto_nhds_unique (hS _ hbm.1 hf _ hu t ht x)
    (hT.isSquareLimit H hν hψ _ hbm.1 hf _ hu t ht x)
  rw [IsSquareKernel.integral_indicator_one _ hA, IsSquareKernel.integral_indicator_one _ hA] at h3
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

end Whole

open Whole

/-- The generator of the killed process, from the statements on squares. -/
theorem Whole.killedGenerator_of_facts (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) :
    KilledGenerator.Stmt := by
  intro ν ψ S P hν hψ hS hP hstart hmarkov hmarg z l hl lam hlam f hf hfb
  have hψc : Continuous ψ := by
    obtain ⟨M, β, -, -, h⟩ := hψ
    exact h.1
  have hbm : BM f := ⟨hf, hfb⟩
  obtain ⟨K, T, hT⟩ := exists_exhaustion H hν hψc
  have hPT : ∀ t : ℝ≥0, 0 < t → ∀ x, (P x).map (fun ω => ω t) = T t x := fun t ht x => by
    have h1 : IsFiniteMeasure (S t x) := by
      rw [← hmarg x t]
      infer_instance
    rw [hmarg x t, eq_of_isSquareLimit H hν hψc hT hS ht x h1]
  obtain ⟨k, hk⟩ := exists_squareKernel H hν hψc hl z
  have heq : EqOn (killedResolvent P (openSquare z l) lam f) (lap k lam f) (openSquare z l) := by
    intro x hx
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← integral_killedLaw _ x hf,
      killedLaw_eq H hE hν hψc ⟨hP, hstart, hmarkov⟩ hT hPT hl hk ht hx]
  refine ⟨(hk.continuousOn_lap hlam hbm).congr heq, ?_⟩
  refine solution_congr (hk.solution_lap H hν hψc hl hlam hbm) (EventuallyEq.refl _ _) ?_
  filter_upwards [ae_restrict_mem (Resolvent.isOpen_openSquare z l).measurableSet] with x hx
  exact (heq hx).symm

end PlanarASD
