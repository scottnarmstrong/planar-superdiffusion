module

public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.TransitionKernels
public import PlanarASD.Proofs.Process.Density.Particle
import PlanarASD.Proofs.PDE.Spaces.Basic

/-! # Densities of the diffusion

Proposition 12.4: the continuous transition density and its bound, duality, the equation of Chapman
and Kolmogorov, invariance of Lebesgue measure, and the density of the killed particle. The
hypotheses are statements which are proved in other files. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

namespace Density

variable {ν C : ℝ} {ψ : Plane → ℝ} {P P' : Kernel Plane Path}

private theorem isSublinear_neg (h : IsSublinear ψ) : IsSublinear fun x => -ψ x := by
  obtain ⟨M, β, h0, h1, hc, hb⟩ := h
  exact ⟨M, β, h0, h1, hc.neg, fun x => by rw [abs_neg]; exact hb x⟩

private theorem continuous_of_sublinear (h : IsSublinear ψ) : Continuous ψ := by
  obtain ⟨M, β, -, -, hc, -⟩ := h
  exact hc

/-- The hypotheses give the pair of semigroups for any diffusion of `ψ` and of `-ψ`. -/
private theorem exists_pair (hG : GeneratorTimeForm.Stmt) (hN : EvolutionNash.Stmt)
    (hD : EvolutionDuality.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ) (ψ : Plane → ℝ)
      (P P' : Kernel Plane Path), 0 < ν → IsSublinear ψ → IsDiffusion ν ψ P →
      IsDiffusion ν (fun x => -ψ x) P' → Pair C ν ψ P P' := by
  obtain ⟨C, hC, hN⟩ := hN
  refine ⟨C, hC, fun ν ψ P P' hν hψ h h' => ?_⟩
  have hc := continuous_of_sublinear hψ
  exact ⟨hν, hC.le, h, h', (hG ν ψ P hν hc h.isMarkovKernel h.start).1 h.generator,
    (hG ν _ P' hν hc.neg h'.isMarkovKernel h'.start).1 h'.generator, hc, hD, hN⟩

/-- Two continuous densities of the same laws are equal. -/
private theorem density_unique {p q : ℝ → Plane → Plane → ℝ} (hp : IsTransitionDensity P p)
    (hq : IsTransitionDensity P q) {t : ℝ} (ht : 0 < t) (x y : Plane) : p t x y = q t x y := by
  have cont : ∀ {r : ℝ → Plane → Plane → ℝ}, IsTransitionDensity P r →
      Continuous fun y => r t x y := fun hr =>
    continuousOn_univ.1 (hr.continuousOn.comp (f := fun y : Plane => (t, x, y)) (by fun_prop)
      fun y _ => ⟨ht, mem_univ _⟩)
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have h := (hp.law _ ht' x).symm.trans (hq.law _ ht' x)
  rw [Real.coe_toNNReal t ht.le] at h
  have ae := (withDensity_eq_iff_of_sigmaFinite (μ := volume)
    (cont hp).measurable.ennreal_ofReal.aemeasurable
    (cont hq).measurable.ennreal_ofReal.aemeasurable).1 h
  have ae' : (fun y => p t x y) =ᵐ[volume] fun y => q t x y := ae.mono fun y hy =>
    (ENNReal.ofReal_eq_ofReal_iff (hp.nonneg t ht x y) (hq.nonneg t ht x y)).1 hy
  exact congrFun (Measure.eq_of_ae_eq ae' (cont hp) (cont hq)) y

/-- The densities of a pair. -/
private theorem exists_transitionDensity (h : Pair C ν ψ P P') :
    ∃ p, IsTransitionDensity P p ∧ IsTransitionDensity P' (fun t x y => p t y x) ∧
      ∀ t, 0 < t → ∀ x y, p t x y ≤ 2 * (C / √ν) ^ 2 / t := by
  obtain ⟨p, hc, hb, -, h1, h2⟩ :=
    NashSemigroup.exists_density h.plane h.symm.plane h.dual_plane
  rw [univ_prod_univ] at hc
  refine ⟨p, ⟨hc, fun t ht x y => (hb t ht x y).1, fun t ht x => ?_⟩,
    ⟨?_, fun t ht x y => (hb t ht y x).1, fun t ht y => ?_⟩, fun t ht x y => (hb t ht x y).2⟩
  · have := h1 t (NNReal.coe_pos.2 ht) x
    rwa [timeKer_apply, Real.toNNReal_coe] at this
  · exact hc.comp (f := fun q : ℝ × Plane × Plane => (q.1, q.2.2, q.2.1)) (by fun_prop)
      fun q hq => ⟨hq.1, mem_univ _⟩
  · have := h2 t (NNReal.coe_pos.2 ht) y
    rwa [timeKer_apply, Real.toNNReal_coe] at this

/-- A density of the laws integrates to one. -/
private theorem lintegral_density {p : ℝ → Plane → Plane → ℝ} (hP : IsMarkovKernel P)
    (hp : IsTransitionDensity P p) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (p t x y) = 1 := by
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have h := congrArg (fun μ : Measure Plane => μ univ) (hp.law _ ht' x)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Real.coe_toNNReal t ht.le] at h
  rw [← h, Measure.map_apply (measurable_eval _) MeasurableSet.univ, preimage_univ, measure_univ]

/-- Agreement in `U` for `t ≥ 0` is enough for an evolution. -/
private theorem isDirichletEvolution_congr {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    {u v : ℝ → Plane → ℝ} (h : IsDirichletEvolution ν ψ U f u)
    (e : ∀ t, 0 ≤ t → ∀ y ∈ U, u t y = v t y) : IsDirichletEvolution ν ψ U f v := by
  obtain ⟨g, hg⟩ := h
  have ae : ∀ t, 0 ≤ t → u t =ᵐ[volume.restrict U] v t := fun t ht => by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy using e t ht y hy
  refine ⟨g, ⟨fun t ht => (hg.memLp t ht).ae_eq (ae t ht), hg.gradMeasurable, ?_, hg.gradSq,
    fun φ hφ t ht => ?_⟩⟩
  · filter_upwards [hg.isH10, ae_restrict_mem measurableSet_Ioi] with t h1 ht
    exact IsH10.congr_ae h1 (ae t (le_of_lt ht)) EventuallyEq.rfl
  · rw [← hg.eqn φ hφ t ht]
    refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
    simp only [e t ht y hy]

end Density

open Density

/-- **Proposition 12.4 (i)**: the continuous density, conservation and the bound of Nash. -/
theorem DiffusionDensity.proof_of (hG : GeneratorTimeForm.Stmt) (hE : DiffusionExists.Stmt)
    (hN : EvolutionNash.Stmt) (hD : EvolutionDuality.Stmt) : DiffusionDensity.Stmt := by
  obtain ⟨C, hC, hpair⟩ := exists_pair hG hN hD
  refine ⟨2 * C ^ 2, by positivity, fun ν ψ P hν hψ hP => ?_⟩
  obtain ⟨P', hP', -⟩ := hE ν _ hν (isSublinear_neg hψ)
  obtain ⟨p, hp, hp', hb⟩ := exists_transitionDensity (hpair ν ψ P P' hν hψ hP hP')
  refine ⟨p, hp, fun t ht => ⟨fun x y => (hb t ht x y).trans_eq ?_,
    fun x => lintegral_density hP.isMarkovKernel hp ht x,
    fun y => lintegral_density hP'.isMarkovKernel hp' ht y⟩⟩
  rw [div_pow, Real.sq_sqrt hν.le]
  field_simp

/-- The duality (12.8) of the densities for `ψ` and `-ψ`, §12.1, Proposition 12.4. -/
theorem DensityDuality.proof_of (hG : GeneratorTimeForm.Stmt) (hN : EvolutionNash.Stmt)
    (hD : EvolutionDuality.Stmt) : DensityDuality.Stmt := by
  obtain ⟨C, -, hpair⟩ := exists_pair hG hN hD
  intro ν ψ P P' p p' hν hψ hP hP' hp hp' t ht x y
  obtain ⟨r, hr, hr', -⟩ := exists_transitionDensity (hpair ν ψ P P' hν hψ hP hP')
  rw [density_unique hp hr ht, density_unique hp' hr' ht]

/-- The equation of Chapman and Kolmogorov. -/
theorem DensityChapmanKolmogorov.proof_of (hG : GeneratorTimeForm.Stmt)
    (hE : DiffusionExists.Stmt) (hN : EvolutionNash.Stmt) (hD : EvolutionDuality.Stmt) :
    DensityChapmanKolmogorov.Stmt := by
  obtain ⟨C, -, hpair⟩ := exists_pair hG hN hD
  intro ν ψ P p hν hψ hP hp s t hs ht x y
  obtain ⟨P', hP', -⟩ := hE ν _ hν (isSublinear_neg hψ)
  have h := hpair ν ψ P P' hν hψ hP hP'
  obtain ⟨r, hr, -, hb⟩ := exists_transitionDensity h
  have := hP.isMarkovKernel
  have law : ∀ a : ℝ, 0 < a → ∀ z, timeKer P a z =
      volume.withDensity (fun w => ENNReal.ofReal (r a z w)) := fun a ha z => by
    have := hr.law _ (Real.toNNReal_pos.2 ha) z
    rwa [Real.coe_toNNReal a ha.le, ← timeKer_apply] at this
  have key := chapman_kolmogorov (U := univ) (κ := timeKer P) (M := 2 * (C / √ν) ^ 2) (p := r)
    isOpen_univ (fun _ _ z => (timeKer_univ z).le)
    (fun _ _ ha hb z _ => timeKer_add hP ha hb z)
    (by rw [univ_prod_univ]; exact hr.continuousOn)
    (fun a ha z w => ⟨hr.nonneg a ha z w, hb a ha z w⟩)
    (fun _ _ z w h => (h.elim (fun h => h (mem_univ z)) fun h => h (mem_univ w)).elim)
    law hs ht (mem_univ x) (mem_univ y)
  rw [density_unique hp hr (add_pos hs ht), key]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [density_unique hp hr hs, density_unique hp hr ht]

/-- Lebesgue measure is invariant, §1.1. -/
theorem DiffusionInvariant.proof_of (hG : GeneratorTimeForm.Stmt) (hE : DiffusionExists.Stmt)
    (hN : EvolutionNash.Stmt) (hD : EvolutionDuality.Stmt) : DiffusionInvariant.Stmt := by
  obtain ⟨C, -, hpair⟩ := exists_pair hG hN hD
  intro ν ψ P hν hψ hP t
  change (volume : Measure Plane).bind (P.map fun ω : Path => ω t) = volume
  have := hP.isMarkovKernel
  rcases eq_zero_or_pos t with rfl | ht
  · have e : ∀ x, (P.map fun ω : Path => ω 0) x = Measure.dirac x := fun x => by
      rw [Kernel.map_apply _ (measurable_eval 0),
        Measure.map_congr (g := fun _ => x) (hP.start x), Measure.map_const, measure_univ,
        one_smul]
    rw [show ⇑(P.map fun ω : Path => ω 0) = Measure.dirac from funext e]
    exact Measure.bind_dirac
  obtain ⟨P', hP', -⟩ := hE ν _ hν (isSublinear_neg hψ)
  obtain ⟨p, hp, hp', -⟩ := exists_transitionDensity (hpair ν ψ P P' hν hψ hP hP')
  have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have m : Measurable fun q : Plane × Plane => p t q.1 q.2 :=
    (continuousOn_univ.1 (hp.continuousOn.comp (f := fun q : Plane × Plane => ((t : ℝ), q.1, q.2))
      (by fun_prop) fun _ _ => ⟨htr, mem_univ _⟩)).measurable
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  calc ∫⁻ x, (P.map fun ω : Path => ω t) x A
      = ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (p t x y) := lintegral_congr fun x => by
        rw [Kernel.map_apply _ (measurable_eval t), hp.law t ht x, withDensity_apply _ hA]
    _ = ∫⁻ y in A, ∫⁻ x, ENNReal.ofReal (p t x y) :=
        lintegral_lintegral_swap m.ennreal_ofReal.aemeasurable
    _ = volume A := by
        rw [← setLIntegral_one]
        exact lintegral_congr fun y => lintegral_density hP'.isMarkovKernel hp' htr y

/-- **Proposition 12.4 (ii)**: the density of the killed particle. -/
theorem KilledDensity.proof_of (hG : GeneratorTimeForm.Stmt) (hE : DiffusionExists.Stmt)
    (hN : EvolutionNash.Stmt) (hD : EvolutionDuality.Stmt) : KilledDensity.Stmt := by
  obtain ⟨C, -, hpair⟩ := exists_pair hG hN hD
  intro ν l ψ P p z x hν hψ hP hp hl hx
  obtain ⟨P', hP', -⟩ := hE ν _ hν (isSublinear_neg hψ)
  have h := hpair ν ψ P P' hν hψ hP hP'
  have := hP.isMarkovKernel
  have := hP'.isMarkovKernel
  have hU := Spaces.isOpen_openSquare z l
  obtain ⟨r, hc, hb, hoff, h1, h2⟩ := NashSemigroup.exists_density (h.square z hl)
    (h.symm.square z hl) (h.dual_square z hl)
  set U := openSquare z l with hUdef
  set q : ℝ → Plane → ℝ := fun t y => if 0 < t then r t x y else 0 with hq
  have qpos : ∀ t, 0 < t → ∀ y, q t y = r t x y := fun t ht y => ite_eq_left ht
  have qc : ContinuousOn (Function.uncurry q) (Ioi 0 ×ˢ U) :=
    (hc.comp (f := fun a : ℝ × Plane => (a.1, x, a.2)) (by fun_prop)
      fun a ha => ⟨ha.1, hx, ha.2⟩).congr fun a ha => qpos a.1 ha.1 a.2
  have cy : ∀ t, 0 < t → ContinuousOn (fun y => r t x y) U := fun t ht =>
    hc.comp (f := fun y : Plane => (t, x, y)) (by fun_prop) fun y hy => ⟨ht, hx, hy⟩
  refine ⟨q, ⟨qc, fun t y hy => ?_, fun t ht y => ?_, fun t ht => ?_, fun s hs => ?_⟩,
    fun t ht y => ?_⟩
  · by_cases ht : 0 < t
    · rw [qpos t ht, hoff t ht x y (Or.inr hy)]
    · exact ite_eq_right ht
  · rw [qpos t ht]
    exact (hb t ht x y).1
  · have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
    have e := h1 t htr x
    rw [killedKer_apply, Real.toNNReal_coe] at e
    simp only [qpos _ htr]
    exact e
  · -- the evolution of `-ψ` from the time `s`
    have qs : q s = fun y => r s x y := funext (qpos s hs)
    have qm : Measurable (q s) := by
      have e : q s = U.indicator (q s) := by
        funext y
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, qs]
          exact hoff s hs x y (Or.inr hy)
      have c : ContinuousOn (q s) U := by
        rw [qs]
        exact cy s hs
      classical
      rw [e, ← piecewise_eq_indicator]
      exact c.measurable_piecewise continuousOn_const hU.measurableSet
    have qb : ∃ D, ∀ y, |q s y| ≤ D := ⟨2 * (C / √ν) ^ 2 / s, fun y => by
      rw [qs, abs_of_nonneg (hb s hs x y).1]
      exact (hb s hs x y).2⟩
    refine isDirichletEvolution_congr hU (h.time' z l hl (q s) qm qb).2 fun t ht y hy => ?_
    rcases ht.eq_or_lt with rfl | ht
    · -- at time zero the particle is where it starts
      have start : ∀ᵐ ω ∂(P' y), ω 0 = y := hP'.start y
      have mem : (P' y).restrict (stays U 0) = P' y := by
        refine Measure.restrict_eq_self_of_ae_mem (start.mono fun ω hω r hr => ?_)
        rw [nonpos_iff_eq_zero.1 hr, hω]
        exact hy
      rw [add_zero, Real.toNNReal_zero]
      change ∫ ω in stays U 0, q s (ω 0) ∂(P' y) = q s y
      rw [mem, integral_congr_ae (g := fun _ => q s y) (start.mono fun ω hω => by
        simp only [hω])]
      simp
    · have hst : 0 < s + t := add_pos hs ht
      have ck := chapman_kolmogorov (U := U) (κ := killedKer P hU) (M := 2 * (C / √ν) ^ 2)
        (p := r) hU (fun _ _ w => killedKer_univ_le hU w)
        (fun _ _ ha hb w _ => killedKer_add hP hU ha hb w) hc hb hoff h1 hs ht hx hy
      rw [← integral_killedKer hU y qm, qpos _ hst, ck, h2 t ht y,
        integral_withDensity_eq_integral_toReal_smul]
      · refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [ENNReal.toReal_ofReal (hb t ht v y).1, qs, smul_eq_mul]
        exact mul_comm _ _
      · have c : ContinuousOn (fun v => r t v y) U :=
          hc.comp (f := fun v : Plane => (t, v, y)) (by fun_prop) fun v hv => ⟨ht, hv, hy⟩
        have e : (fun v => r t v y) = U.indicator fun v => r t v y := by
          funext v
          by_cases hv : v ∈ U
          · rw [indicator_of_mem hv]
          · rw [indicator_of_notMem hv]
            exact hoff t ht v y (Or.inl hv)
        refine Measurable.ennreal_ofReal ?_
        classical
        rw [e, ← piecewise_eq_indicator]
        exact c.measurable_piecewise continuousOn_const hU.measurableSet
      · exact ae_of_all _ fun v => ENNReal.ofReal_lt_top
  · -- the bound by the density of the particle
    by_cases hy : y ∈ U
    swap
    · rw [qpos t ht, hoff t ht x y (Or.inr hy)]
      exact hp.nonneg t ht x y
    rw [qpos t ht]
    have cp : Continuous fun y => p t x y :=
      continuousOn_univ.1 (hp.continuousOn.comp (f := fun y : Plane => (t, x, y)) (by fun_prop)
        fun y _ => ⟨ht, mem_univ _⟩)
    have rm : Measurable fun y => ENNReal.ofReal (r t x y) := by
      have e : (fun y => r t x y) = U.indicator fun y => r t x y := by
        funext w
        by_cases hw : w ∈ U
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw]
          exact hoff t ht x w (Or.inr hw)
      refine Measurable.ennreal_ofReal ?_
      change Measurable fun y => r t x y
      classical
      rw [e, ← piecewise_eq_indicator]
      exact (cy t ht).measurable_piecewise continuousOn_const hU.measurableSet
    have le : volume.withDensity (fun y => ENNReal.ofReal (r t x y)) ≤
        volume.withDensity (fun y => ENNReal.ofReal (p t x y)) := by
      have e := hp.law _ (Real.toNNReal_pos.2 ht) x
      rw [Real.coe_toNNReal t ht.le, ← timeKer_apply] at e
      rw [← h1 t ht x, ← e]
      exact killedKer_le hU x
    have ae : ∀ᵐ y ∂(volume : Measure Plane),
        ENNReal.ofReal (r t x y) ≤ ENNReal.ofReal (p t x y) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite rm fun A hA _ => ?_
      have := le A
      rwa [withDensity_apply _ hA, withDensity_apply _ hA] at this
    have ae' : (fun y => max (r t x y) (p t x y)) =ᵐ[volume.restrict U] fun y => p t x y :=
      ae_restrict_of_ae (ae.mono fun y hy =>
        max_eq_right ((ENNReal.ofReal_le_ofReal_iff (hp.nonneg t ht x y)).1 hy))
    exact max_eq_right_iff.1 (Measure.eqOn_open_of_ae_eq ae' hU ((cy t ht).sup cp.continuousOn)
      cp.continuousOn hy)

end PlanarASD
