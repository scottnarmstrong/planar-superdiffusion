module

public import PlanarASD.Proofs.Process.Future
public import PlanarASD.Proofs.Process.LocalMoments
public import MarkovProcess.FiniteTime.Kernel
import MarkovProcess.Continuity.GlobalDyadicFloorModification
import MarkovProcess.Continuity.KolmogorovDenseTimeContinuousSupport
import MarkovProcess.DenseTime.TrajectoryMarginals
import MarkovProcess.DenseTime.TwoPointMarginals
import MarkovProcess.FiniteTime.KernelConcatenation
import MarkovProcess.FiniteTime.KernelRestriction
import MarkovProcess.FiniteTime.ProjectiveFamily
import MarkovProcess.Path.Polish
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A continuous Markov process from kernels with local fourth moments

Tool for the proof of Proposition 12.4. The hypotheses of the Kolmogorov criterion of MarkovProcess
are global in time and uniform in the starting point. Ours are not, so the
criterion is applied to the process stopped at the times `N`, and the finite dimensional laws at
real times are obtained from those at rational times with the second moments of the increments.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology MarkovProcess
  MarkovProcess.SubMarkovKernelSemigroup MarkovProcess.SubMarkovKernelSemigroup.IsConservative
open scoped NNReal ENNReal

namespace PlanarASD.Process

variable {K : SubMarkovKernelSemigroup Plane} {hK : K.IsConservative}

/-- The process at the rational times, from the library. -/
private noncomputable abbrev dense (K : SubMarkovKernelSemigroup Plane)
    (hK : K.IsConservative) : Kernel Plane (DenseTime → Plane) :=
  denseTimeTrajectory K hK DenseTime.enumeration DenseTime.castOrderEmbedding.toEmbedding

/-- Two coordinates of the finite dimensional law at the times of a finite set. -/
private theorem map_pair_finiteSetKernel (hK : K.IsConservative) (J : Finset ℝ≥0) (a b : J)
    (hab : (a : ℝ≥0) < b) (x : Plane) :
    (finiteSetKernel K J x).map (fun z => (z a, z b)) =
      K a x ⊗ₘ K ((b : ℝ≥0) - a) := by
  set i : J → Fin J.card := fun c => (J.orderIsoOfFin rfl).symm c with hi
  have hib : i a < i b := (J.orderIsoOfFin rfl).symm.strictMono hab
  set e : Fin 2 ↪o Fin J.card := OrderEmbedding.ofStrictMono ![i a, i b]
    (by
      intro m n hmn
      fin_cases m <;> fin_cases n <;> simp_all) with he
  have htime : ∀ c : J, finiteSetTimes J (i c) = c := fun c =>
    congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply c)
  have h2 := finiteTimeKernel_two_map_pair K hK ((finiteSetTimes J).restrict e)
  rw [← hK.finiteTimeKernel_map_restrictPath K (finiteSetTimes J) e,
    ← Kernel.map_comp_right _ (FiniteOrderedTimes.measurable_restrictPath e)
      (show Measurable fun path : Fin 2 → Plane => (path 0, path 1) by fun_prop)] at h2
  have h0 : (finiteSetTimes J).restrict e 0 = a := htime a
  have h1 : (finiteSetTimes J).restrict e 1 = b := htime b
  rw [h0, h1] at h2
  have h3 := congrArg (fun κ : Kernel Plane (Plane × Plane) => κ x) h2
  rw [finiteSetKernel_eq_map, Kernel.map_apply _ (measurable_orderedPathToFiniteSet J),
    Measure.map_map (by fun_prop) (measurable_orderedPathToFiniteSet J)]
  have : IsMarkovKernel (K a) := hK.isMarkovKernel a
  have : IsMarkovKernel (K ((b : ℝ≥0) - a)) := hK.isMarkovKernel _
  have hm : Measurable ((fun path : Fin 2 → Plane => (path 0, path 1)) ∘
      FiniteOrderedTimes.restrictPath (α := Plane) e) :=
    (show Measurable fun path : Fin 2 → Plane => (path 0, path 1) by fun_prop).comp
      (FiniteOrderedTimes.measurable_restrictPath e)
  rw [Kernel.map_apply _ hm, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.sectR_prodMkLeft] at h3
  exact h3

/-- A finite dimensional law of the dense time process at finitely many rational times. -/
private theorem map_dense (hK : K.IsConservative) {n : ℕ} (u : FiniteOrderedTimes n)
    (r : Fin n → DenseTime) (hr : ∀ i, DenseTime.castOrderEmbedding (r i) = u i) (x : Plane) :
    (dense K hK x).map (fun d i => d (r i)) = finiteTimeKernel K u x := by
  set e := DenseTime.enumeration
  set ι := DenseTime.castOrderEmbedding.toEmbedding
  set m : ℕ := Finset.univ.sup (fun i => e.symm (r i) + 1) with hm
  have hlt : ∀ i, e.symm (r i) < m := fun i =>
    Finset.le_sup (f := fun i => e.symm (r i) + 1) (Finset.mem_univ i)
  set J := denseTimePhysicalPrefix e ι m with hJ
  have hmem : ∀ i, u i ∈ J := fun i => by
    have h := denseTime_mem_physicalPrefix e ι m ⟨_, hlt i⟩
    simp only [e.apply_symm_apply] at h
    exact (hr i) ▸ h
  set idx : Fin n → Fin J.card := fun i => (J.orderIsoOfFin rfl).symm ⟨u i, hmem i⟩ with hidx
  set f : Fin n ↪o Fin J.card := OrderEmbedding.ofStrictMono idx
    (fun i j hij => (J.orderIsoOfFin rfl).symm.strictMono (u.strictMono hij)) with hf
  have hu : (finiteSetTimes J).restrict f = u := by
    refine DFunLike.ext _ _ fun i => ?_
    exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨u i, hmem i⟩)
  set S : (Fin m → Plane) → (Fin n → Plane) := fun z i => z ⟨_, hlt i⟩ with hS
  have hSm : Measurable S := Measurable.of_eval fun i => measurable_pi_apply _
  have hdm : Measurable (denseTimeTrajectoryPrefix (α := Plane) e m) :=
    measurable_denseTimeTrajectoryPrefix e m
  have h1 : (fun d : DenseTime → Plane => fun i => d (r i)) =
      S ∘ denseTimeTrajectoryPrefix e m := by
    funext d i
    simp [hS, denseTimeTrajectoryPrefix, e.apply_symm_apply]
  have h2 : S ∘ denseTimePrefixReindex e ι m ∘ orderedPathToFiniteSet J =
      FiniteOrderedTimes.restrictPath f := by
    funext z i
    refine congrArg z (congrArg (J.orderIsoOfFin rfl).symm (Subtype.ext ?_))
    change DenseTime.castOrderEmbedding (e (e.symm (r i))) = u i
    rw [e.apply_symm_apply, hr]
  have hre := measurable_denseTimePrefixReindex (α := Plane) e ι m
  have hop := measurable_orderedPathToFiniteSet (α := Plane) J
  have h3 := congrArg (fun κ : Kernel Plane (Fin m → Plane) => κ x)
    (denseTimeTrajectory_map_prefix K hK e ι m)
  rw [Kernel.map_apply _ hdm, denseTimePrefixKernel_eq_map, Kernel.map_apply _ hre,
    finiteSetKernel_eq_map, Kernel.map_apply _ hop] at h3
  rw [h1, ← Measure.map_map hSm hdm, h3, Measure.map_map hSm hre,
    Measure.map_map (hSm.comp hre) hop, Function.comp_assoc, h2,
    ← hu, ← hK.finiteTimeKernel_map_restrictPath K (finiteSetTimes J) f,
    Kernel.map_apply _ (FiniteOrderedTimes.measurable_restrictPath f)]

/-! ### Continuous paths -/

section Continuity

variable {T : ℝ≥0 → Kernel Plane Plane} [∀ t, IsMarkovKernel (T t)]

private theorem cast_le_natCast {q : DenseTime} {N : ℕ} (h : q ≤ (N : DenseTime)) :
    DenseTime.castOrderEmbedding q ≤ (N : ℝ≥0) := by
  have := DenseTime.castOrderEmbedding.monotone h
  simpa [DenseTime.castOrderEmbedding, NNRat.castOrderEmbedding_apply] using this

/-- The process stopped at time `N` satisfies the Kolmogorov criterion of the library. -/
private theorem isKolmogorovProcess_stopped (hK : K.IsConservative) (x : Plane) (N : ℕ) {M : ℝ≥0}
    (hM : ∀ s h : ℝ≥0, s + h ≤ N →
      ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(K h y) ∂(K s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)) :
    IsKolmogorovProcess (fun (q : DenseTime) (d : DenseTime → Plane) => d (min q N))
      (dense K hK x) 4 2 M := by
  have key : ∀ a b : DenseTime, a ≤ b → b ≤ (N : DenseTime) →
      ∫⁻ d, edist (d a) (d b) ^ (4 : ℝ) ∂(dense K hK x) ≤ M * edist a b ^ (2 : ℝ) := by
    intro a b hab hbN
    rcases hab.lt_or_eq with hab | rfl
    swap
    · simp
    have hlt : DenseTime.castOrderEmbedding a < DenseTime.castOrderEmbedding b :=
      DenseTime.castOrderEmbedding.strictMono hab
    have hpair := denseTimeTrajectory_map_pair K hK DenseTime.enumeration
      DenseTime.castOrderEmbedding.toEmbedding (d := a) (d' := b) hlt
    have h1 := congrArg (fun κ : Kernel Plane (Plane × Plane) => κ x) hpair
    have : IsMarkovKernel (K (DenseTime.castOrderEmbedding a)) := hK.isMarkovKernel _
    have : IsMarkovKernel
        (K (DenseTime.castOrderEmbedding b - DenseTime.castOrderEmbedding a)) :=
      hK.isMarkovKernel _
    have hm : Measurable fun d : DenseTime → Plane => (d a, d b) := by fun_prop
    rw [Kernel.map_apply _ hm, Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.sectR_prodMkLeft] at h1
    calc ∫⁻ d, edist (d a) (d b) ^ (4 : ℝ) ∂(dense K hK x)
        = ∫⁻ p, edist p.1 p.2 ^ (4 : ℝ) ∂((dense K hK x).map fun d => (d a, d b)) :=
          (lintegral_map (show Measurable fun p : Plane × Plane => edist p.1 p.2 ^ (4 : ℝ) by
            fun_prop) hm).symm
      _ = ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(K (DenseTime.castOrderEmbedding b -
            DenseTime.castOrderEmbedding a) y) ∂(K (DenseTime.castOrderEmbedding a) x) := by
          rw [h1]
          exact Measure.lintegral_compProd (by fun_prop)
      _ ≤ M * edist a b ^ (2 : ℝ) := by
          rw [DenseTime.edist_eq_castOrderEmbedding_sub hab.le]
          refine hM _ _ ?_
          rw [add_tsub_cancel_of_le hlt.le]
          exact cast_le_natCast hbN
  have hdist : ∀ a b : DenseTime, a ≤ b → edist (min a N) (min b N) ≤ edist a b := by
    intro a b hab
    have c : ∀ {u v : DenseTime}, u ≤ v → ((u : ℚ) : ℝ) ≤ ((v : ℚ) : ℝ) := fun huv => by
      exact_mod_cast huv
    have h : dist (min a (N : DenseTime)) (min b N) ≤ dist a b := by
      have h1 := c hab
      simp only [NNRat.dist_eq, Rat.dist_eq]
      rw [abs_sub_comm (((a : ℚ) : ℝ)), abs_of_nonneg (sub_nonneg.2 h1)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (c (min_le_min_right _ hab)))]
      rcases le_total b (N : DenseTime) with hb | hb
      · rw [min_eq_left hb, min_eq_left (hab.trans hb)]
      · rw [min_eq_right hb]
        rcases le_total a (N : DenseTime) with ha | ha
        · rw [min_eq_left ha]
          exact sub_le_sub_right (c hb) _
        · rw [min_eq_right ha, sub_self]
          exact sub_nonneg.2 h1
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal h
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun _ => measurable_pi_apply _) (fun a b => ?_) (by norm_num) (by norm_num)
  have main : ∀ a b : DenseTime, a ≤ b →
      ∫⁻ d, edist (d (min a N)) (d (min b N)) ^ (4 : ℝ) ∂(dense K hK x) ≤
        M * edist a b ^ (2 : ℝ) := fun a b hab =>
    (key _ _ (min_le_min_right _ hab) (min_le_right _ _)).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hdist a b hab) (by norm_num)) _)
  rcases le_total a b with hab | hab
  · exact main a b hab
  · simpa only [edist_comm] using main b a hab

/-- The dense time process has continuous paths. -/
private theorem isSupportedOnContinuousPaths_dense (hK : K.IsConservative)
    (hmom : LocalMoments fun t => K t) :
    Kernel.IsSupportedOnContinuousPaths (dense K hK) := by
  intro x
  set Z : ℕ → (DenseTime → Plane) → ℝ≥0 → Plane := fun N d =>
    continuousGlobalDyadicFloorLimit (fun q d => d (min q (N : DenseTime))) d with hZ
  have hgood : ∀ᵐ d ∂(dense K hK x), ∀ (N : ℕ) (q : DenseTime),
      d (min q N) = Z N d (DenseTime.castOrderEmbedding q) := by
    rw [ae_all_iff]
    intro N
    rw [ae_all_iff]
    intro q
    obtain ⟨M, hM⟩ := hmom x N
    exact MarkovProcess.IsKolmogorovProcess.ae_eq_continuousGlobalDyadicFloorLimit
      (isKolmogorovProcess_stopped hK x N hM) (γ := 1 / 8) (by norm_num) (by norm_num) q
  filter_upwards [hgood] with d hd
  have hZc : ∀ N, Continuous (Z N d) := fun N => continuous_continuousGlobalDyadicFloorLimit _ _
  have hval : ∀ (N : ℕ) (q : DenseTime), DenseTime.castOrderEmbedding q < (N : ℝ≥0) →
      Z N d (DenseTime.castOrderEmbedding q) = d q := by
    intro N q hq
    have hqN : q ≤ (N : DenseTime) := by
      refine (DenseTime.castOrderEmbedding.le_iff_le).1 (hq.le.trans (le_of_eq ?_))
      simp [DenseTime.castOrderEmbedding, NNRat.castOrderEmbedding_apply]
    rw [← hd N q, min_eq_left hqN]
  have hagree : ∀ N N' : ℕ, N ≤ N' → EqOn (Z N d) (Z N' d) (Iio (N : ℝ≥0)) := by
    intro N N' hNN'
    have h : EqOn (Z N d) (Z N' d)
        (Iio (N : ℝ≥0) ∩ range DenseTime.castOrderEmbedding) := by
      rintro _ ⟨hlt, q, rfl⟩
      rw [hval N q hlt, hval N' q (lt_of_lt_of_le hlt (by exact_mod_cast hNN'))]
    exact (h.closure (hZc N) (hZc N')).mono
      (ContinuousPath.denseRange_castOrderEmbedding.open_subset_closure_inter isOpen_Iio)
  have hfl : ∀ t : ℝ≥0, t < (⌊t⌋₊ + 1 : ℕ) := fun t => by
    push_cast
    exact Nat.lt_floor_add_one t
  set γ : ℝ≥0 → Plane := fun t => Z (⌊t⌋₊ + 1) d t with hγ
  have hγN : ∀ N : ℕ, EqOn γ (Z N d) (Iio (N : ℝ≥0)) := by
    intro N t ht
    rcases le_total (⌊t⌋₊ + 1) N with h | h
    · exact hagree _ _ h (hfl t)
    · exact (hagree _ _ h ht).symm
  have hγc : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine (hZc (⌊t⌋₊ + 1)).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (hfl t)] with s hs using (hγN _ hs).symm
  refine ⟨⟨γ, hγc⟩, funext fun q => ?_⟩
  change γ (DenseTime.castOrderEmbedding q) = d q
  rw [hγN _ (hfl _), hval _ q (hfl _)]

end Continuity

/-! ### The path kernel and its finite dimensional laws -/

/-- The law of the continuous process. -/
private noncomputable def pathLaw (K : SubMarkovKernelSemigroup Plane) (hK : K.IsConservative) :
    Kernel Plane Path :=
  Kernel.toContinuousPathKernel (dense K hK) (ContinuousMap.const ℝ≥0 (0 : Plane))

private instance : IsMarkovKernel (pathLaw K hK) :=
  Kernel.isMarkovKernel_toContinuousPathKernel _ _

private theorem measurable_evalTimes {n : ℕ} (u : Fin n → ℝ≥0) :
    Measurable fun (ω : Path) i => ω (u i) :=
  Measurable.of_eval fun _ => ContinuousMap.measurable_eval _

private theorem map_pathLaw_rational (hmom : LocalMoments fun t => K t) {n : ℕ}
    (u : FiniteOrderedTimes n) (hu : ∀ i, u i ∈ range DenseTime.castOrderEmbedding)
    (x : Plane) :
    (pathLaw K hK x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x := by
  choose r hr using hu
  have hsupp := (isSupportedOnContinuousPaths_dense hK hmom).map_denseRestriction
    (dense K hK) (ContinuousMap.const ℝ≥0 (0 : Plane))
  have hd : Measurable (ContinuousPath.denseRestriction (alpha := Plane)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hx := congrArg (fun κ : Kernel Plane (DenseTime → Plane) => κ x) hsupp
  rw [Kernel.map_apply _ hd] at hx
  have h1 : (fun (ω : Path) i => ω (u i)) =
      (fun d i => d (r i)) ∘ ContinuousPath.denseRestriction := by
    funext ω i
    rw [← hr i]
    rfl
  have h2 : Measurable fun (d : DenseTime → Plane) i => d (r i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [h1, ← Measure.map_map h2 hd]
  change ((Kernel.toContinuousPathKernel (dense K hK) _ x).map _).map _ = _
  rw [hx]
  exact map_dense hK u r hr x

/-- The finite dimensional laws at all times are those of the semigroup. -/
private theorem map_pathLaw (hmom : LocalMoments fun t => K t) {n : ℕ}
    (u : FiniteOrderedTimes n) (x : Plane) :
    (pathLaw K hK x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x := by
  classical
  have : ∀ t, IsMarkovKernel (K t) := fun t => hK.isMarkovKernel t
  have : IsMarkovKernel (finiteTimeKernel K u) := hK.isMarkovKernel_finiteTimeKernel K u
  -- rational times which increase to `u`
  have happ : ∀ i, ∃ q : ℕ → DenseTime,
      Tendsto (fun k => DenseTime.castOrderEmbedding (q k)) atTop (𝓝 (u i)) := by
    intro i
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1
      (ContinuousPath.denseRange_castOrderEmbedding (u i))
    choose q hq using hy
    exact ⟨q, by simpa only [hq] using hlim⟩
  choose q hq using happ
  set v : ℕ → Fin n → ℝ≥0 := fun k i => DenseTime.castOrderEmbedding (q i k) with hv
  have hvlim : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (u i)) := hq
  have hmono : ∀ᶠ k in atTop, StrictMono (v k) := by
    have h : ∀ᶠ k in atTop, ∀ i j : Fin n, i < j → v k i < v k j := by
      simp only [eventually_all]
      intro i j hij
      exact (hvlim i).eventually_lt (hvlim j) (u.strictMono hij)
    exact h.mono fun k hk i j hij => hk i j hij
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, u i < N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Finset.univ.sup fun i => u i)
    exact ⟨N, fun i => (Finset.le_sup (f := fun i => u i) (Finset.mem_univ i)).trans_lt hN⟩
  obtain ⟨M, hM⟩ := hmom x N
  have hvN : ∀ᶠ k in atTop, ∀ i, v k i < N := by
    rw [eventually_all]
    exact fun i => (hvlim i).eventually_lt_const (hN i)
  have hum := measurable_evalTimes (fun i => u i)
  have hprob : IsProbabilityMeasure ((pathLaw K hK x).map (fun ω i => ω (u i))) :=
    (Measure.isProbabilityMeasure_map_iff hum.aemeasurable).2 inferInstance
  let μ₁ : ProbabilityMeasure (Fin n → Plane) := ⟨_, hprob⟩
  let μ₂ : ProbabilityMeasure (Fin n → Plane) := ⟨finiteTimeKernel K u x, inferInstance⟩
  suffices h : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₂) from
    congrArg (fun m : ProbabilityMeasure (Fin n → Plane) => (m : Measure (Fin n → Plane)))
      (tendsto_nhds_unique tendsto_const_nhds h)
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨C, hC⟩ ⟨L, hF⟩
  simp only [tendsto_const_nhds_iff]
  change ∫ z, F z ∂(pathLaw K hK x).map (fun ω i => ω (u i)) = ∫ z, F z ∂finiteTimeKernel K u x
  symm
  have hFc := hF.continuous
  have hFb : ∀ z, ‖F z‖ ≤ ‖F 0‖ + C := by
    intro z
    have h1 := hC z 0
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (F z) (F 0)]
  -- the rational times give the right hand side in the limit
  have hright : Tendsto (fun k => ∫ ω, F (fun i => ω (v k i)) ∂(pathLaw K hK x)) atTop
      (𝓝 (∫ ω, F (fun i => ω (u i)) ∂(pathLaw K hK x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F 0‖ + C)
      (fun k => (hFc.measurable.comp (measurable_evalTimes (v k))).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun ω => hFb _)
      (Eventually.of_forall fun ω => (hFc.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_))
    exact (ω.continuous.tendsto _).comp (hvlim i)
  -- and the left hand side
  set err : ℕ → ℝ := fun k =>
    L * ∑ i, ((M : ℝ) * (dist (u i) (v k i)) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ with herr
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have h : ∀ i, Tendsto (fun k => ((M : ℝ) * (dist (u i) (v k i)) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹)
        atTop (𝓝 0) := by
      intro i
      have h1 : Tendsto (fun k => dist (u i) (v k i)) atTop (𝓝 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := u i)).dist (hvlim i)
      have h2 := ((h1.rpow_const (p := 2) (Or.inr (by norm_num))).const_mul (M : ℝ)).rpow_const
        (p := (4 : ℝ)⁻¹) (Or.inr (by norm_num))
      simpa [Real.zero_rpow] using h2
    simpa only [herr, Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => h i).const_mul (L : ℝ)
  have hbound : ∀ᶠ k in atTop, dist (∫ z, F z ∂finiteTimeKernel K u x)
      (∫ ω, F (fun i => ω (v k i)) ∂(pathLaw K hK x)) ≤ err k := by
    filter_upwards [hmono, hvN] with k hk hkN
    set w : FiniteOrderedTimes n := OrderEmbedding.ofStrictMono (v k) hk with hw
    set J : Finset ℝ≥0 := Finset.univ.image (fun i => u i) ∪ Finset.univ.image (v k) with hJ
    have huJ : ∀ i, u i ∈ J := fun i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hvJ : ∀ i, v k i ∈ J := fun i =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    set μ : Measure (J → Plane) := finiteSetKernel K J x with hμ
    have : IsMarkovKernel (finiteSetKernel K J) := hK.isMarkovKernel_finiteSetKernel K J
    have hproj : ∀ (w' : FiniteOrderedTimes n) (hw' : ∀ i, w' i ∈ J),
        μ.map (fun z i => z ⟨w' i, hw' i⟩) = finiteTimeKernel K w' x := by
      intro w' hw'
      set f : Fin n ↪o Fin J.card := OrderEmbedding.ofStrictMono
        (fun i => (J.orderIsoOfFin rfl).symm ⟨w' i, hw' i⟩)
        (fun i j hij => (J.orderIsoOfFin rfl).symm.strictMono (w'.strictMono hij)) with hf
      have hres : (finiteSetTimes J).restrict f = w' := by
        refine DFunLike.ext _ _ fun i => ?_
        exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨w' i, hw' i⟩)
      have hm : Measurable fun (z : J → Plane) i => z ⟨w' i, hw' i⟩ :=
        Measurable.of_eval fun _ => measurable_pi_apply _
      have hres' := hK.finiteTimeKernel_map_restrictPath K (finiteSetTimes J) f
      rw [hres] at hres'
      rw [hμ, finiteSetKernel_eq_map,
        Kernel.map_apply _ (measurable_orderedPathToFiniteSet J),
        Measure.map_map hm (measurable_orderedPathToFiniteSet J), ← hres',
        Kernel.map_apply _ (FiniteOrderedTimes.measurable_restrictPath f)]
      rfl
    have hmu : Measurable fun (z : J → Plane) i => z ⟨u i, huJ i⟩ :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hmv : Measurable fun (z : J → Plane) i => z ⟨v k i, hvJ i⟩ :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have h1 : ∫ z, F z ∂finiteTimeKernel K u x = ∫ z, F (fun i => z ⟨u i, huJ i⟩) ∂μ := by
      rw [← hproj u huJ, integral_map hmu.aemeasurable hFc.aestronglyMeasurable]
    have h2 : ∫ ω, F (fun i => ω (v k i)) ∂(pathLaw K hK x) =
        ∫ z, F (fun i => z ⟨v k i, hvJ i⟩) ∂μ := by
      have hw1 := map_pathLaw_rational (hK := hK) hmom w (fun i => ⟨q i k, rfl⟩) x
      have hw2 := hproj w hvJ
      rw [← integral_map (measurable_evalTimes (v k)).aemeasurable hFc.aestronglyMeasurable,
        ← integral_map hmv.aemeasurable hFc.aestronglyMeasurable]
      exact congrArg (fun m : Measure (Fin n → Plane) => ∫ z, F z ∂m) (hw1.trans hw2.symm)
    have hpair : ∀ a b : J, (a : ℝ≥0) < N → (b : ℝ≥0) < N →
        Integrable (fun z : J → Plane => dist (z a) (z b)) μ ∧
          ∫ z, dist (z a) (z b) ∂μ ≤
            ((M : ℝ) * (dist (a : ℝ≥0) b) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ := by
      intro a b ha hb
      wlog hab : (a : ℝ≥0) ≤ b generalizing a b
      · have h := this b a hb ha (le_of_not_ge hab)
        have e : (fun z : J → Plane => dist (z a) (z b)) = fun z => dist (z b) (z a) :=
          funext fun _ => dist_comm _ _
        rw [e, dist_comm (a : ℝ≥0)]
        exact h
      rcases hab.lt_or_eq with hab | hab
      swap
      · obtain rfl : a = b := Subtype.ext hab
        simp [Real.zero_rpow]
      have hsum : (a : ℝ≥0) + ((b : ℝ≥0) - a) = b := add_tsub_cancel_of_le hab.le
      obtain ⟨hint, hle⟩ := integral_dist_pair_le (T := fun t => K t) x a ((b : ℝ≥0) - a) M
        (hM _ _ (hsum.le.trans hb.le))
      have hm : Measurable fun z : J → Plane => (z a, z b) := by fun_prop
      have hlaw := map_pair_finiteSetKernel hK J a b hab x
      rw [← hμ] at hlaw
      rw [← hlaw] at hint hle
      have hd : Measurable fun p : Plane × Plane => dist p.1 p.2 := by fun_prop
      refine ⟨(integrable_map_measure hd.aestronglyMeasurable hm.aemeasurable).1 hint, ?_⟩
      rw [integral_map hm.aemeasurable hd.aestronglyMeasurable] at hle
      refine hle.trans (le_of_eq ?_)
      rw [dist_comm, NNReal.dist_eq, NNReal.coe_sub hab.le,
        abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hab.le))]
    have hint : ∀ i, Integrable (fun z : J → Plane =>
        dist (z ⟨u i, huJ i⟩) (z ⟨v k i, hvJ i⟩)) μ :=
      fun i => (hpair ⟨u i, huJ i⟩ ⟨v k i, hvJ i⟩ (hN i) (hkN i)).1
    have hFi : ∀ (g : (J → Plane) → (Fin n → Plane)), Measurable g →
        Integrable (fun z => F (g z)) μ := fun g hg =>
      Integrable.of_bound (hFc.measurable.comp hg).aestronglyMeasurable (‖F 0‖ + C)
        (Eventually.of_forall fun _ => hFb _)
    rw [h1, h2, dist_eq_norm, ← integral_sub (hFi _ hmu) (hFi _ hmv)]
    refine (norm_integral_le_of_norm_le
      ((integrable_finsetSum Finset.univ fun i _ => hint i).const_mul
      (L : ℝ)) (Eventually.of_forall fun z => ?_)).trans ?_
    · rw [← dist_eq_norm]
      refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 fun i => ?_
      exact Finset.single_le_sum (f := fun j => dist (z ⟨u j, huJ j⟩) (z ⟨v k j, hvJ j⟩))
        (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    · rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint i]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (hpair ⟨u i, huJ i⟩ ⟨v k i, hvJ i⟩ (hN i) (hkN i)).2) L.2
  have hleft : Tendsto (fun k => ∫ ω, F (fun i => ω (v k i)) ∂(pathLaw K hK x)) atTop
      (𝓝 (∫ z, F z ∂finiteTimeKernel K u x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hbound.mono fun k hk => ?_) herr0
    rwa [dist_comm]
  rw [integral_map hum.aemeasurable hFc.aestronglyMeasurable]
  exact tendsto_nhds_unique hleft hright

/-- A conservative semigroup of the plane with local fourth moments is realized by a Markov kernel
into continuous paths, with its finite dimensional laws at all real times. -/
theorem exists_continuous_process (K : SubMarkovKernelSemigroup Plane) (hK : K.IsConservative)
    (hmom : LocalMoments fun t => K t) :
    ∃ P : Kernel Plane Path, IsMarkovKernel P ∧
      ∀ (n : ℕ) (u : FiniteOrderedTimes n) (x : Plane),
        (P x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x :=
  ⟨pathLaw K hK, inferInstance, fun _ u x => map_pathLaw hmom u x⟩

end PlanarASD.Process
