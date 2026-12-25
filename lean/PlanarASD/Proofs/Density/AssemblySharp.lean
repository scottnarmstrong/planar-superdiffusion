module

public import PlanarASD.Proofs.Density.AssemblySmallBalls
public import PlanarASD.Proofs.Exits.Moments
public import PlanarASD.Statements.Section3.Motion

/-! The assembly of Proposition 3.7(i), from Proposition
12.10(ii) and (12.22). Every hypothesis is a statement by name. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- (12.22) in the original units, proof of Proposition 3.7: a bound for every distance `a > 0`. -/
theorem exitOne_scaled (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt) (hS : StreamSublinear.Stmt)
    (h : ExitOne.Stmt) :
    ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
      ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ (ν : ℝ) (t : ℝ≥0),
        0 < ν → ν ^ ((2 - γ) / γ) ≤ t → ∀ a : ℝ, 0 < a →
          MeanProbLE Pr ν ψ 0 (fun _ => reaches 0 a t)
            (ENNReal.ofReal (C * ((t : ℝ) ^ (1 / (2 - γ)) / a) ^ N)) := by
  intro φ μ _ hφ hμ γ hγ hb N hN
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ hb N hN
  refine ⟨max C 1 * 9 ^ N, by positivity, fun Ω _ P _ ψ hψ ν t hν ht a ha Q hQ => ⟨?_, ?_⟩⟩
  · exact aemeasurable_prob hK hU hν hψ.measurable (hS φ μ hφ hμ γ hγ Ω P ψ hψ) hQ
      (E := {q | q.2 ∈ reaches 0 a t}) (measurable_snd (measurableSet_reaches 0 a t)) 0
  have h2 : 1 < 2 - γ := by linarith [hγ.2]
  have h20 : 0 < 2 - γ := by linarith
  obtain ⟨n, h1, h2', h3, h4⟩ := exists_unit_scale hγ hν ht
  have ht0 : (0 : ℝ) < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL0 : 0 < L := by positivity
  set R := (t : ℝ) ^ (1 / (2 - γ)) with hRdef
  have hR0 : 0 < R := by positivity
  have hLR : L ≤ 9 * R := by
    refine (Real.rpow_le_rpow_iff hL0.le (by positivity) h20).1 (h4.trans ?_)
    rw [Real.mul_rpow (by norm_num) hR0.le, hRdef, ← Real.rpow_mul ht0.le,
      one_div_mul_cancel h20.ne', Real.rpow_one]
    gcongr
    calc (9 : ℝ) = 9 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ 9 ^ (2 - γ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2.le
  have hfin : max C 1 * (L / a) ^ N ≤ max C 1 * 9 ^ N * (R / a) ^ N := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), ← mul_div_assoc]
    gcongr
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hfin)
  rcases le_or_gt L a with hLa | hLa
  · have hE : MeasurableSet (reaches 0 (a / L) 1) := measurableSet_reaches _ _ _
    have H := (h Ω P _ ((hR φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 n) _ h2' (a / L)
      (by rwa [one_le_div hL0])).of_rebase hs hν hL0 0 hE rfl
    have hsub : reaches 0 a t ⊆ rebasePath γ 0 L ⁻¹' reaches 0 (a / L) 1 := by
      rintro X ⟨s, hst, hX⟩
      have hc : (0 : ℝ≥0) < (L ^ (2 - γ)).toNNReal := Real.toNNReal_pos.2 (by positivity)
      refine ⟨s / (L ^ (2 - γ)).toNNReal, ?_, ?_⟩
      · rw [div_le_one hc]
        exact hst.trans (NNReal.le_toNNReal_of_coe_le h3)
      · rw [rebasePath_apply, mul_div_cancel₀ _ hc.ne', sub_zero, norm_smul, norm_inv,
          Real.norm_of_nonneg hL0.le, inv_mul_eq_div]
        gcongr
    refine ((lintegral_mono fun ω => measure_mono hsub).trans (H Q hQ).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    gcongr
    exact le_max_left _ _
  · calc ∫⁻ ω, Q ω 0 (reaches 0 a t) ∂P ≤ ∫⁻ _, 1 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ] with ω hω
          have := hω.isMarkovKernel
          exact prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 1 ≤ (L / a) ^ N := Real.one_le_rpow ((one_le_div ha).2 hLa.le) hN.le
          nlinarith [le_max_right C 1]

/-- The lower bound, proof of Proposition 3.7. -/
theorem le_spread_of_smallBall {L : Kernel Plane Path} [IsMarkovKernel L] {A κ R p : ℝ} {t : ℝ≥0}
    (hA : 1 ≤ A) (hκ : 0 < κ) (hR : 0 < R) (hp : 0 < p)
    (h : ∀ y : Plane, ∀ b ∈ Ioc (0 : ℝ) 1,
      L 0 {X | ‖X t - y‖ ≤ b * R} ≤ ENNReal.ofReal (A * b ^ κ)) :
    ENNReal.ofReal ((2 ^ (1 / p) * (2 * A) ^ (1 / κ))⁻¹ * R) ≤ spread L p t := by
  have hA0 : 0 < A := by linarith
  refine le_iInf fun y => ?_
  set b := ((2 * A) ^ (1 / κ))⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
  have e : A * b ^ κ = 2⁻¹ := by
    rw [hb, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hκ.ne', Real.rpow_one]
    field_simp
  have h1 := h y b ⟨hb0, hb1⟩
  rw [e, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h1
  refine le_trans (le_of_eq ?_) (le_eLpNorm_of_measure_le
    ((measurable_path_eval t).sub_const y) hp (by positivity) h1)
  rw [Real.inv_rpow (by norm_num), mul_inv, mul_assoc]

/-- The upper bound, proof of Proposition 3.7, with the random variable
`(1 + R^{-r} 𝐄[sup |X|^r])^{1/r}`. -/
theorem exists_maximal_bound (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt) (hS : StreamSublinear.Stmt)
    (h : ExitOne.Stmt) :
    ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
      ∀ p q : ℝ, 0 < p → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
        ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
          ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
            ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
            ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L →
              maximal L p t ≤ ENNReal.ofReal (A ω * (t : ℝ) ^ (1 / (2 - γ))) := by
  intro φ μ _ hφ hμ γ hγ hb p q hp hq
  set r := max p q
  have hr : 0 < r := lt_max_of_lt_left hp
  obtain ⟨C, hC, h⟩ := exitOne_scaled hR hs hK hU hS h φ μ hφ hμ γ hγ hb (r + 1) (by positivity)
  refine ⟨1 + (1 + r * C), by positivity, fun Ω _ P _ ψ hψ ν t hν ht => ?_⟩
  have ht0 : (0 : ℝ) < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  have hsub := hS φ μ hφ hμ γ hγ Ω P ψ hψ
  obtain ⟨K, hK⟩ := hK ν hν
  have hKm := hK.isMarkovKernel
  set R := (t : ℝ) ^ (1 / (2 - γ))
  have hR0 : 0 < R := by positivity
  have hI := lintegral_runMax_le hK hψ.measurable hsub hr hR0 hC.le (h Ω P ψ hψ ν t hν ht)
  set I : Ω → ℝ≥0∞ := fun ω => ∫⁻ X, ENNReal.ofReal (runMax t X ^ r) ∂(K (ψ ω, 0)) with hIdef
  have hc : Measurable fun ω => (ψ ω, (0 : Plane)) := hψ.measurable.prodMk measurable_const
  have hIm : Measurable I :=
    (((measurable_runMax t).pow_const r).ennreal_ofReal.lintegral_kernel (κ := K)).comp hc
  have hIfin : ∀ᵐ ω ∂P, I ω < ∞ :=
    ae_lt_top hIm (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hRr : 0 < R ^ r := by positivity
  have hbase : ∀ ω, 1 ≤ 1 + (I ω).toReal / R ^ r := fun ω => by
    have : 0 ≤ (I ω).toReal / R ^ r := by positivity
    linarith
  have hA1 : ∀ ω, 1 ≤ (1 + (I ω).toReal / R ^ r) ^ (1 / r) := fun ω =>
    Real.one_le_rpow (hbase ω) (by positivity)
  refine ⟨fun ω => (1 + (I ω).toReal / R ^ r) ^ (1 / r),
    ((hIm.ennreal_toReal.div_const _).const_add 1).pow_const _, hA1, ?_, ?_⟩
  · have hle : ∀ ω, ENNReal.ofReal (((1 + (I ω).toReal / R ^ r) ^ (1 / r)) ^ q) ≤
        1 + ENNReal.ofReal (R ^ r)⁻¹ * I ω := by
      intro ω
      calc _ ≤ ENNReal.ofReal (((1 + (I ω).toReal / R ^ r) ^ (1 / r)) ^ r) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_exponent_le (hA1 ω) (le_max_right _ _))
        _ = 1 + ENNReal.ofReal (R ^ r)⁻¹ * ENNReal.ofReal (I ω).toReal := by
            rw [← Real.rpow_mul (by linarith [hbase ω]), one_div_mul_cancel hr.ne', Real.rpow_one,
              ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, div_eq_inv_mul,
              ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by gcongr; exact ENNReal.ofReal_toReal_le
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ hIm, lintegral_const,
      measure_univ, mul_one, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    gcongr
    refine (mul_le_mul_right hI _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  · filter_upwards [hsub, hIfin] with ω hω hfin L hL
    have hLm := hL.isMarkovKernel
    have hLK : L 0 = K (ψ ω, 0) := by
      rw [hU ν _ _ _ hν (ψ ω).continuous hL (hK.isDiffusion _ hω)]
      rfl
    refine (maximal_mono_exponent L (le_max_left p q) t).trans ?_
    have e0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
    rw [maximal_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal e0 ENNReal.ofReal_ne_top
        (measurable_runMax t).aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.le, lintegral_enorm_rpow_runMax _ hr, hLK]
    change I ω ^ (1 / r) ≤ _
    have e1 : I ω ^ (1 / r) = ENNReal.ofReal ((I ω).toReal ^ (1 / r)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hfin.ne]
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (I ω).toReal ^ (1 / r) = ((I ω).toReal / R ^ r) ^ (1 / r) * R := by
          rw [Real.div_rpow ENNReal.toReal_nonneg hRr.le, ← Real.rpow_mul hR0.le,
            mul_one_div_cancel hr.ne', Real.rpow_one, div_mul_cancel₀ _ hR0.ne']
      _ ≤ _ := by gcongr; linarith

theorem lintegral_enorm_sq_eq (L : Kernel Plane Path) (t : ℝ≥0) :
    ∫⁻ X, ‖X t‖ₑ ^ 2 ∂(L 0) = displacement L 2 t ^ 2 := by
  rw [displacement, ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top (measurable_path_eval t).aestronglyMeasurable, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

/-- **Proposition 3.7(i)**. -/
theorem MotionSharp.proof_of (hE : DiffusionExistsUnique.Stmt) (hR : StreamRebase.Stmt)
    (hs : DiffusionScaling.Stmt) (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (h1 : SmallBalls.Stmt) (h2 : ExitOne.Stmt) :
    MotionSharp.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb
  have hγ0 := hγ.1
  have hsharp : ∀ p q : ℝ, 0 < p → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
      ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
      ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
        ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂Pr, ∀ P, IsDiffusion ν (ψ ω) P →
          ENNReal.ofReal ((A ω)⁻¹ * (t : ℝ) ^ (1 / (2 - γ))) ≤ spread P p t ∧
          spread P p t ≤ maximal P p t ∧
          maximal P p t ≤ ENNReal.ofReal (A ω * (t : ℝ) ^ (1 / (2 - γ))) := by
    intro p q hp hq
    have hκ : 0 < γ / 2 := by positivity
    obtain ⟨C₁, hC₁, h1⟩ := h1 φ μ hφ hμ γ hγ hb (1 / (γ / 2) * q) (by positivity)
    obtain ⟨C₂, hC₂, h2⟩ := exists_maximal_bound hR hs hK hU hS h2 φ μ hφ hμ γ hγ hb p q hp hq
    set c : ℝ := 2 ^ (1 / p) * 2 ^ (1 / (γ / 2)) with hc
    have hc0 : 0 < c := by positivity
    refine ⟨c ^ q * C₁ + C₂, by positivity, fun Ω _ P _ ψ hψ ν t hν ht => ?_⟩
    have ht0 : (0 : ℝ) < t := (Real.rpow_pos_of_pos hν _).trans_le ht
    obtain ⟨A₁, m1, o1, b1, h1⟩ := h1 Ω P ψ hψ ν t hν ht
    obtain ⟨A₂, m2, o2, b2, h2⟩ := h2 Ω P ψ hψ ν t hν ht
    have hA₁ : ∀ ω, 0 < A₁ ω := fun ω => one_pos.trans_le (o1 ω)
    have hmA : Measurable fun ω => c * A₁ ω ^ (1 / (γ / 2)) := (m1.pow_const _).const_mul _
    refine ⟨fun ω => max (c * A₁ ω ^ (1 / (γ / 2))) (A₂ ω), hmA.max m2,
      fun ω => (o2 ω).trans (le_max_right _ _), ?_, ?_⟩
    · have hle : ∀ ω, ENNReal.ofReal (max (c * A₁ ω ^ (1 / (γ / 2))) (A₂ ω) ^ q) ≤
          ENNReal.ofReal (c ^ q) * ENNReal.ofReal (A₁ ω ^ (1 / (γ / 2) * q)) +
            ENNReal.ofReal (A₂ ω ^ q) := by
        intro ω
        have h0 := hA₁ ω
        rcases max_cases (c * A₁ ω ^ (1 / (γ / 2))) (A₂ ω) with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e, Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul h0.le,
            ENNReal.ofReal_mul (by positivity)]
          exact le_self_add
        · rw [e]; exact le_add_self
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_add_right _ (m2.pow_const q).ennreal_ofReal,
        lintegral_const_mul _ (m1.pow_const _).ennreal_ofReal,
        ENNReal.ofReal_add (by positivity) hC₂.le, ENNReal.ofReal_mul (by positivity)]
      gcongr
    · filter_upwards [h1, h2] with ω h1 h2 L hL
      have := hL.isMarkovKernel
      have h0 := hA₁ ω
      refine ⟨?_, (spread_le_displacement _ _ _).trans (displacement_le_maximal _ _ _),
        (h2 L hL).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_spread_of_smallBall (o1 ω) hκ
          (by positivity : 0 < (t : ℝ) ^ (1 / (2 - γ))) hp (h1 L hL))
        rw [Real.mul_rpow (by norm_num) h0.le, ← mul_assoc, ← hc]
        gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  refine ⟨fun Ω _ P _ ψ hψ => ?_, hsharp, ?_⟩
  · filter_upwards [hS φ μ hφ hμ γ hγ Ω P ψ hψ] with ω hω ν hν
    obtain ⟨L, hL, -, hu⟩ := hE ν _ hν hω
    exact ⟨L, hL, hu⟩
  -- the second moment, proof of Proposition 3.7
  obtain ⟨C, hC, hsharp⟩ := hsharp 2 2 two_pos two_pos
  refine ⟨C, hC, fun Ω _ P _ ψ hψ ν t hν ht Q hQ => ?_⟩
  have ht0 : (0 : ℝ) < t := (Real.rpow_pos_of_pos hν _).trans_le ht
  obtain ⟨A, hAm, hA1, hAC, hA⟩ := hsharp Ω P ψ hψ ν t hν ht
  have hme : AEMeasurable (fun ω => ∫⁻ X, ‖X t‖ₑ ^ 2 ∂(Q ω 0)) P :=
    aemeasurable_lintegral hK hU hν hψ.measurable (hS φ μ hφ hμ γ hγ Ω P ψ hψ) hQ
      (F := fun a => ‖a.2 t‖ₑ ^ 2)
      (((measurable_path_eval t).comp measurable_snd).enorm.pow_const 2) 0
  set R := (t : ℝ) ^ (1 / (2 - γ)) with hRdef
  have hR0 : 0 < R := by positivity
  have hR2 : (t : ℝ) ^ (2 / (2 - γ)) = R ^ 2 := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  have hAC : ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
    simpa only [Real.rpow_two] using hAC
  have hb : ∀ᵐ ω ∂P, ENNReal.ofReal ((A ω)⁻¹ ^ 2) * ENNReal.ofReal (R ^ 2) ≤
      ∫⁻ X, ‖X t‖ₑ ^ 2 ∂(Q ω 0) ∧
      ∫⁻ X, ‖X t‖ₑ ^ 2 ∂(Q ω 0) ≤ ENNReal.ofReal (A ω ^ 2) * ENNReal.ofReal (R ^ 2) := by
    filter_upwards [hA, hQ] with ω h1 h2
    obtain ⟨h3, -, h4⟩ := h1 _ h2
    have h0 : 0 < A ω := one_pos.trans_le (hA1 ω)
    rw [lintegral_enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_pow,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    exact ⟨pow_le_pow_left' (h3.trans (spread_le_displacement _ _ _)) 2,
      pow_le_pow_left' ((displacement_le_maximal _ _ _).trans h4) 2⟩
  have hm2 : Measurable fun ω => ENNReal.ofReal (A ω ^ 2) := (hAm.pow_const 2).ennreal_ofReal
  have hmi : Measurable fun ω => ENNReal.ofReal ((A ω)⁻¹ ^ 2) :=
    (hAm.inv.pow_const 2).ennreal_ofReal
  rw [hR2]
  refine ⟨hme, ?_, ?_⟩
  · -- `a⁻² + C⁻² a² ≥ 2 C⁻¹` replaces Jensen's inequality
    have hj : ENNReal.ofReal C⁻¹ ≤ ∫⁻ ω, ENNReal.ofReal ((A ω)⁻¹ ^ 2) ∂P := by
      have h5 : ENNReal.ofReal C⁻¹ + ENNReal.ofReal C⁻¹ ≤
          ∫⁻ ω, ENNReal.ofReal ((A ω)⁻¹ ^ 2) ∂P + ENNReal.ofReal C⁻¹ := by
        calc _ = ∫⁻ _, ENNReal.ofReal (C⁻¹ + C⁻¹) ∂P := by
              rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add] <;> positivity
          _ ≤ ∫⁻ ω, (ENNReal.ofReal ((A ω)⁻¹ ^ 2) +
              ENNReal.ofReal (C⁻¹ ^ 2) * ENNReal.ofReal (A ω ^ 2)) ∂P := by
              refine lintegral_mono fun ω => ?_
              have h0 : 0 < A ω := one_pos.trans_le (hA1 ω)
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have e : (A ω)⁻¹ * (C⁻¹ * A ω) = C⁻¹ := by field_simp
              nlinarith [sq_nonneg ((A ω)⁻¹ - C⁻¹ * A ω)]
          _ = ∫⁻ ω, ENNReal.ofReal ((A ω)⁻¹ ^ 2) ∂P +
              ENNReal.ofReal (C⁻¹ ^ 2) * ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P := by
              rw [lintegral_add_left hmi, lintegral_const_mul _ hm2]
          _ ≤ _ := by
              gcongr
              refine (mul_le_mul_right hAC _).trans ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              field_simp
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
    rw [ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ (∫⁻ ω, ENNReal.ofReal ((A ω)⁻¹ ^ 2) ∂P) * ENNReal.ofReal (R ^ 2) := by gcongr
      _ = ∫⁻ ω, ENNReal.ofReal ((A ω)⁻¹ ^ 2) * ENNReal.ofReal (R ^ 2) ∂P :=
          (lintegral_mul_const _ hmi).symm
      _ ≤ _ := lintegral_mono_ae (hb.mono fun ω h => h.1)
  · rw [ENNReal.ofReal_mul hC.le]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) * ENNReal.ofReal (R ^ 2) ∂P :=
          lintegral_mono_ae (hb.mono fun ω h => h.2)
      _ = (∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P) * ENNReal.ofReal (R ^ 2) :=
          lintegral_mul_const _ hm2
      _ ≤ _ := by gcongr

end PlanarASD
