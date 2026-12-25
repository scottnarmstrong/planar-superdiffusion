module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Statements.Density.RandomTime

/-! The assembly of Proposition 12.6, and of (12.22),
§12.3. Every hypothesis is a statement by name. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient

namespace PlanarASD

theorem IsSplitBound.mono {γ ζ M M' : ℝ} {z : Plane} {f : Plane → ℝ} {Y : ℕ → Plane → ℝ}
    (h : IsSplitBound γ ζ M z f Y) (hM : M ≤ M') : IsSplitBound γ ζ M' z f Y where
  contDiff := h.contDiff
  small j x hx := (h.small j x hx).trans (by gcongr)
  smooth j x hx := (h.smooth j x hx).trans (by gcongr)

/-- The squares `k + [0,1]² ⊆ [-m, m]²`, §12.2. -/
theorem mem_of_meshSquare_subset {m : ℕ} {k : Fin 2 → ℤ}
    (h : meshSquare 1 k ⊆ closedSquare 0 (2 * m)) :
    k ∈ Fintype.piFinset fun _ : Fin 2 => Finset.Ico (-(m : ℤ)) m := by
  have h1 : meshCentre 1 k ∈ closedSquare 0 (2 * m) := h (by
    intro i
    simp)
  rw [Fintype.mem_piFinset]
  intro i
  have h2 := h1 i
  simp only [meshCentre, PiLp.zero_apply, sub_zero] at h2
  have h3 := abs_le.1 h2
  rw [Finset.mem_Ico]
  constructor
  · have : (-(m : ℤ) : ℝ) < k i + 1 := by push_cast; linarith [h3.1]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  · have : (k i : ℝ) < (m : ℤ) := by push_cast; linarith [h3.2]
    exact_mod_cast this

theorem exists_mesh_finset (m : ℕ) : ∃ F : Finset (Fin 2 → ℤ),
    (∀ k, meshSquare 1 k ⊆ closedSquare 0 (2 * m) → k ∈ F) ∧ (F.card : ℝ) = (2 * m) ^ 2 := by
  refine ⟨_, fun k hk => mem_of_meshSquare_subset hk, ?_⟩
  rw [Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : ((m : ℤ) - -(m : ℤ)).toNat = 2 * m := by omega
  rw [this, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A power is at most a threshold plus a higher power; this replaces Hölder's inequality. -/
theorem le_add_rpow {a T k : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (hk : 1 ≤ k) :
    a ≤ T + T ^ (1 - k) * a ^ k := by
  rcases le_or_gt a T with h | h
  · have : 0 ≤ T ^ (1 - k) * a ^ k := by positivity
    linarith
  · have ha0 : 0 < a := hT.trans h
    calc a = a ^ (1 - k) * a ^ k := by rw [← Real.rpow_add ha0]; simp
      _ ≤ T ^ (1 - k) * a ^ k := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hT h.le (by linarith)) (Real.rpow_nonneg ha _)
      _ ≤ _ := le_add_of_nonneg_left hT.le

/-- One random variable that bounds finitely many, with its moment: the norm in `ℓ^q`. -/
theorem exists_common_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Finset ι) {B : ι → Ω → ℝ≥0∞} {M : ι → Ω → ℝ}
    (hBm : ∀ k, Measurable (B k)) (hBf : ∀ k ω, B k ω ≠ ∞) (hMm : ∀ k, Measurable (M k))
    (hM0 : ∀ k ω, 0 ≤ M k ω) {q C₁ C₂ : ℝ} (hq : 0 < q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ k, ∫⁻ ω, B k ω ^ q ∂P ≤ ENNReal.ofReal C₁)
    (h2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (M k ω ^ q) ∂P ≤ ENNReal.ofReal C₂) :
    ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
      (∀ ω, ∀ k ∈ F, B k ω ≤ ENNReal.ofReal (A ω) ∧ M k ω ≤ A ω) ∧
      ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂P ≤ ENNReal.ofReal (1 + F.card * (C₁ + C₂)) := by
  set S : Ω → ℝ := fun ω => 1 + ∑ k ∈ F, ((B k ω).toReal ^ q + M k ω ^ q) with hS
  have hB0 : ∀ ω k, 0 ≤ (B k ω).toReal ^ q := fun ω k => by positivity
  have hMq : ∀ ω k, 0 ≤ M k ω ^ q := fun ω k => Real.rpow_nonneg (hM0 k ω) _
  have hterm : ∀ ω k, 0 ≤ (B k ω).toReal ^ q + M k ω ^ q := fun ω k =>
    add_nonneg (hB0 ω k) (hMq ω k)
  have hS1 : ∀ ω, 1 ≤ S ω := fun ω =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hterm ω k)
  have hSk : ∀ ω, ∀ k ∈ F, (B k ω).toReal ^ q + M k ω ^ q ≤ S ω := fun ω k hk =>
    (Finset.single_le_sum (fun k _ => hterm ω k) hk).trans (le_add_of_nonneg_left zero_le_one)
  have hroot : ∀ ω, ∀ x : ℝ, 0 ≤ x → x ^ q ≤ S ω → x ≤ S ω ^ (1 / q) := fun ω x hx h => by
    calc x = (x ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (by positivity)
  have hSm : Measurable S := (Finset.measurable_sum _ fun k _ =>
    ((hBm k).ennreal_toReal.pow_const q).add ((hMm k).pow_const q)).const_add 1
  refine ⟨fun ω => S ω ^ (1 / q), hSm.pow_const _,
    fun ω => Real.one_le_rpow (hS1 ω) (by positivity), fun ω k hk => ⟨?_, ?_⟩, ?_⟩
  · rw [← ENNReal.ofReal_toReal (hBf k ω)]
    exact ENNReal.ofReal_le_ofReal (hroot ω _ ENNReal.toReal_nonneg
      ((le_add_of_nonneg_right (hMq ω k)).trans (hSk ω k hk)))
  · exact hroot ω _ (hM0 k ω) ((le_add_of_nonneg_left (hB0 ω k)).trans (hSk ω k hk))
  · have e : ∀ ω, ENNReal.ofReal ((S ω ^ (1 / q)) ^ q) =
        1 + ∑ k ∈ F, (B k ω ^ q + ENNReal.ofReal (M k ω ^ q)) := by
      intro ω
      rw [← Real.rpow_mul (zero_le_one.trans (hS1 ω)), one_div_mul_cancel hq.ne', Real.rpow_one]
      simp only [hS]
      rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => hterm ω k),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun k _ => hterm ω k]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_add (hB0 ω k) (hMq ω k),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal (hBf _ _)]
    have hm' : ∀ k, Measurable fun ω => ENNReal.ofReal (M k ω ^ q) := fun k =>
      ((hMm k).pow_const q).ennreal_ofReal
    simp only [e]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum (f := fun k ω => B k ω ^ q + ENNReal.ofReal (M k ω ^ q)) _
        fun k _ => ((hBm k).pow_const q).add (hm' k)]
    have hk : ∀ k ∈ F, ∫⁻ ω, (B k ω ^ q + ENNReal.ofReal (M k ω ^ q)) ∂P ≤
        ENNReal.ofReal (C₁ + C₂) := fun k _ => by
      rw [lintegral_add_right _ (hm' k), ENNReal.ofReal_add hC₁ hC₂]
      exact add_le_add (h1 k) (h2 k)
    refine (add_le_add le_rfl (Finset.sum_le_sum hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]

theorem measurable_section {Ω β δ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace δ] {F : Plane → β → δ} (h : Measurable fun q : Plane × β => F q.1 q.2)
    {ψ : Ω → β} (hψ : Measurable ψ) (z : Plane) : Measurable fun ω => F z (ψ ω) :=
  h.comp (measurable_const.prodMk hψ)

/-- The random constant `A` of §12.2 with its high moment, proof of Proposition 12.6: a sum over at
most `R²` squares, as a norm of the numbers `A_P` and `M_P`. -/
theorem exists_localConstant (hm : LocalBoundMeasurable.Stmt) (hA : LocalInverse.Stmt)
    (hM : LocalSplitting.Stmt) :
    ForModels fun φ μ γ => ∀ σ ∈ Ioc 0 γ, ∀ K : ℝ → ℝ, ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧
      EveryStream φ μ γ fun {Ω} _ P ψ => ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H →
        HasInverseMoments P ψ ν H σ K → ∀ m : ℕ, 1 ≤ m →
          ∃ (Y : ℕ → Ω → C(Plane, ℝ)) (A : Ω → ℝ), Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
            (∀ᵐ ω ∂P, IsLocalConstant γ σ ν H m (ψ ω) (fun j => Y j ω) (A ω)) ∧
            ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂P ≤ ENNReal.ofReal (C * (2 * m) ^ 2) := by
  intro φ μ _ hφ hμ γ hγ σ hσ K q hq
  obtain ⟨C₁, hC₁, hA⟩ := hA φ μ hφ hμ γ hγ σ hσ K q hq
  obtain ⟨C₂, hC₂, hM⟩ := hM φ μ hφ hμ γ hγ q hq
  refine ⟨1 + (C₁ + C₂), by positivity, fun Ω _ P _ ψ hψ ν hν H hH hmom m hm1 => ?_⟩
  obtain ⟨Y, hM⟩ := hM Ω P ψ hψ
  choose M hMm hM1 hMs hMq using hM
  have hζ : 0 ≤ localGap γ := by
    have h1 := hγ.1
    have h2 : 0 < 1 - γ := by linarith [hγ.2]
    rw [localGap]; positivity
  obtain ⟨hbm, hbf⟩ := hm ν H σ (localGap γ) hν.1 (by linarith) (by linarith [hσ.1])
  obtain ⟨F, hFm, hF⟩ := exists_mesh_finset m
  have b1 : ∀ z, Measurable fun ω => localBound ν H σ (localGap γ) z (ψ ω) :=
    measurable_section (F := fun z (f : C(Plane, ℝ)) => localBound ν H σ (localGap γ) z f) hbm
      hψ.measurable
  have b2 : ∀ z ω, localBound ν H σ (localGap γ) z (ψ ω) ≠ ∞ := fun z ω => (hbf (ψ ω) z).2.2.ne
  have b3 : ∀ z, ∫⁻ ω, localBound ν H σ (localGap γ) z (ψ ω) ^ q ∂P ≤ ENNReal.ofReal C₁ :=
    hA Ω P ψ hψ ν hν H hH hmom
  have b4 : ∀ z ω, 0 ≤ M z ω := fun z ω => zero_le_one.trans (hM1 z ω)
  clear hA hbm hbf hmom
  obtain ⟨A, hAm, hA1, hAb, hAq⟩ := exists_common_bound F (fun k => b1 (meshCentre 1 k))
    (fun k => b2 (meshCentre 1 k)) (fun k => hMm (meshCentre 1 k)) (fun k => b4 (meshCentre 1 k))
    hq hC₁.le hC₂.le (fun k => b3 (meshCentre 1 k)) (fun k => hMq (meshCentre 1 k))
  refine ⟨Y, A, hAm, hA1, ?_, hAq.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · filter_upwards [ae_all_iff.2 fun k : Fin 2 → ℤ => hMs (meshCentre 1 k)] with ω hω
    refine ⟨hA1 ω, fun k hk => ?_⟩
    have h := hAb ω k (hFm k hk)
    exact ⟨h.1, (hω k).mono h.2⟩
  · rw [hF]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h2 : (1 : ℝ) ≤ (2 * m) ^ 2 := one_le_pow₀ (by linarith)
    linarith

/-- **Proposition 12.6**. -/
theorem ExitLarge.proof_of (hm : LocalBoundMeasurable.Stmt) (hA : LocalInverse.Stmt)
    (hM : LocalSplitting.Stmt) (hL : ExitLaplace.Stmt) (hE : ExitEquation.Stmt)
    (hD : ExitDecay.Stmt) (hS : ExitMeanStart.Stmt) (hK : StreamKernelExists.Stmt)
    (hU : DiffusionUnique.Stmt) (hsub : StreamSublinear.Stmt) : ExitLarge.Stmt := by
  intro φ μ _ hφ hμ γ hγ σ hσ K N ε hN hε
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (1 + ε) * N)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨D, hD0, hD⟩ := hD γ hγ σ hσ n
  -- the exponents
  set η : ℝ := ε / (1 + ε) * (n / 2) with hη
  have hη0 : 0 < η := by positivity
  set k : ℝ := 1 + 2 / η with hk
  have hk1 : 1 ≤ k := by
    have : 0 < 2 / η := by positivity
    linarith
  set s : ℝ := 11 * n / 2 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨C, hC, hA⟩ := exists_localConstant hm hA hM φ μ hφ hμ γ hγ σ hσ K (s * k) (by positivity)
  set C' : ℝ := Real.exp 1 * (√D * 4 ^ ((n : ℝ) / 2) * (1 + C)) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨max C' (4 ^ N), by positivity, fun Ω _ P _ ψ hψ ν hν H hH hmom R hR Q hQ => ?_⟩
  have hH0 : 0 < H := by linarith
  have hR0 : 0 < R := by linarith
  have hT : 0 < H.toNNReal := Real.toNNReal_pos.2 hH0
  have hx0 : 0 < H ^ (1 + ε) / R := by positivity
  refine ⟨aemeasurable_prob hK hU hν.1 hψ.measurable (hsub φ μ hφ hμ γ hγ Ω P ψ hψ) hQ
    (E := {q | q.2 ∈ reaches 0 R H.toNNReal}) (measurable_snd (measurableSet_reaches 0 R _)) 0, ?_⟩
  -- the trivial cases, proof of Proposition 12.6
  have htriv : 1 ≤ max C' (4 ^ N) * (H ^ (1 + ε) / R) ^ N →
      ∫⁻ ω, Q ω 0 (reaches 0 R H.toNNReal) ∂P ≤
        ENNReal.ofReal (max C' (4 ^ N) * (H ^ (1 + ε) / R) ^ N) := fun h => by
    calc _ ≤ ∫⁻ _, 1 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ] with ω hω
          have := hω.isMarkovKernel
          exact prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have h4N : (1 : ℝ) ≤ 4 ^ N := Real.one_le_rpow (by norm_num) hN.le
  rcases lt_or_ge R 4 with hR4 | hR4
  · refine htriv ?_
    have h1 : 1 ≤ 4 * (H ^ (1 + ε) / R) := by
      rw [← mul_div_assoc, one_le_div hR0]
      linarith [Real.one_le_rpow hH (by positivity : 0 ≤ 1 + ε)]
    calc (1 : ℝ) ≤ (4 * (H ^ (1 + ε) / R)) ^ N := Real.one_le_rpow h1 hN.le
      _ = 4 ^ N * (H ^ (1 + ε) / R) ^ N := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ _ := by gcongr; exact le_max_right _ _
  rcases lt_or_ge R (H ^ (1 + ε)) with hRH | hRH
  · refine htriv ?_
    have h1 : 1 ≤ (H ^ (1 + ε) / R) ^ N := Real.one_le_rpow ((one_le_div hR0).2 hRH.le) hN.le
    exact one_le_mul_of_one_le_of_one_le (h4N.trans (le_max_right _ _)) h1
  -- the scale `m`
  set m := ⌊R / 2⌋₊ with hmdef
  have hm2 : (m : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
  have hm3 : R / 2 < m + 1 := Nat.lt_floor_add_one _
  have hm4 : R ≤ 4 * m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hHR : H ≤ R := by
    refine le_trans ?_ hRH
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  obtain ⟨Y, A, hAm, hA1, hAl, hAq⟩ := hA Ω P ψ hψ ν hν H hH hmom m hm1
  refine (hS φ μ hφ hμ γ hγ Ω P ψ hψ ν R H.toNNReal m hν.1 hT hm1 (by linarith) Q hQ).2.trans ?_
  rw [Real.coe_toNNReal _ hH0.le]
  -- one stream, proof of Proposition 12.6
  have hω : ∀ᵐ ω ∂P, ENNReal.ofReal √(⨍ x in openSquare 0 (m / 2),
      exitLaplace (Q ω) (openSquare 0 (2 * m)) H⁻¹ x ^ 2) ≤
      ENNReal.ofReal (√D * (H / m) ^ ((n : ℝ) / 2)) * ENNReal.ofReal (A ω ^ s) := by
    filter_upwards [hQ, hAl] with ω h1 h2
    obtain ⟨p, hp⟩ := hE ν (2 * m) H⁻¹ (ψ ω) (Q ω) 0 hν.1 (ψ ω).continuous h1 (by positivity)
      (by positivity)
    have hw := (hL ν (2 * m) H⁻¹ (ψ ω) (Q ω) 0 hν.1 (ψ ω).continuous h1 (by positivity)
      (by positivity)).2.1
    have h3 := hD ν hν H hH m hm1 (hHR.trans hm4) (ψ ω) (fun j => Y j ω) (A ω) h2 _ p
      (fun x => abs_le.2 ⟨by linarith [(hw x).1], (hw x).2⟩) hp
    have h0 : 0 < A ω := one_pos.trans_le (hA1 ω)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h3).trans (le_of_eq ?_))
    rw [Real.sqrt_mul hD0.le, mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
      mul_comm]
    congr 2
    · ring
    · rw [hs]; push_cast; ring
  -- the moment of `A`, proof of Proposition 12.6
  have hmo : ∫⁻ ω, ENNReal.ofReal (A ω ^ s) ∂P ≤ ENNReal.ofReal ((1 + C) * R ^ η) := by
    have hT0 : 0 < R ^ η := by positivity
    have hle : ∀ ω, ENNReal.ofReal (A ω ^ s) ≤ ENNReal.ofReal (R ^ η) +
        ENNReal.ofReal ((R ^ η) ^ (1 - k)) * ENNReal.ofReal (A ω ^ (s * k)) := fun ω => by
      have h0 : 0 < A ω := one_pos.trans_le (hA1 ω)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), Real.rpow_mul h0.le]
      exact ENNReal.ofReal_le_ofReal (le_add_rpow (by positivity) hT0 hk1)
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (hAm.pow_const _).ennreal_ofReal]
    refine (add_le_add le_rfl (mul_le_mul_right hAq _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (R ^ η) ^ (1 - k) = (R ^ 2)⁻¹ := by
      rw [← Real.rpow_mul hR0.le,
        show η * (1 - k) = -(2 : ℕ) by rw [hk]; push_cast; field_simp; ring,
        Real.rpow_neg hR0.le, Real.rpow_natCast]
    have h5 : (2 * (m : ℝ)) ^ 2 ≤ R ^ 2 := by gcongr; linarith
    have h6 : (1 : ℝ) ≤ R ^ η := Real.one_le_rpow hR hη0.le
    rw [e]
    calc R ^ η + (R ^ 2)⁻¹ * (C * (2 * m) ^ 2) ≤ R ^ η + (R ^ 2)⁻¹ * (C * R ^ 2) := by gcongr
      _ = R ^ η + C * 1 := by field_simp
      _ ≤ R ^ η + C * R ^ η := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_right (lintegral_mono_ae hω) _).trans ?_
  rw [lintegral_const_mul _ (hAm.pow_const s).ennreal_ofReal]
  refine (mul_le_mul_right (mul_le_mul_right hmo _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the exponents, proof of Proposition 12.6
  have h7 : (H / R) ^ ((n : ℝ) / 2) * R ^ η = (H ^ (1 + ε) / R) ^ (n / (2 * (1 + ε))) := by
    rw [Real.div_rpow hH0.le hR0.le, Real.div_rpow (by positivity) hR0.le, ← Real.rpow_mul hH0.le,
      div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc,
      ← Real.rpow_add hR0]
    congr 2
    · field_simp
    · rw [hη]; field_simp; ring
  have h8 : (H ^ (1 + ε) / R) ^ (n / (2 * (1 + ε))) ≤ (H ^ (1 + ε) / R) ^ N :=
    Real.rpow_le_rpow_of_exponent_ge hx0 ((div_le_one hR0).2 hRH)
      (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h9 : (H / m) ^ ((n : ℝ) / 2) ≤ 4 ^ ((n : ℝ) / 2) * (H / R) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ hm0 hR0]
    nlinarith
  calc Real.exp 1 * (√D * (H / m) ^ ((n : ℝ) / 2) * ((1 + C) * R ^ η)) ≤
        Real.exp 1 * (√D * (4 ^ ((n : ℝ) / 2) * (H / R) ^ ((n : ℝ) / 2)) *
          ((1 + C) * R ^ η)) := by gcongr
    _ = C' * ((H / R) ^ ((n : ℝ) / 2) * R ^ η) := by rw [hC']; ring
    _ ≤ C' * (H ^ (1 + ε) / R) ^ N := by rw [h7]; gcongr
    _ ≤ _ := by gcongr; exact le_max_left _ _

/-- (12.22), §12.3: Proposition 12.6 with `H = 1` and `σ = γ`. -/
theorem ExitOne.proof_of (h1 : BoundedMoments.Stmt) (h2 : ExitLarge.Stmt) : ExitOne.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb N hN
  obtain ⟨K, h1⟩ := h1 φ μ hφ hμ γ hγ hb
  obtain ⟨C, hC, h2⟩ := h2 φ μ hφ hμ γ hγ γ ⟨hγ.1, le_rfl⟩ K N 1 hN one_pos
  refine ⟨C, hC, fun Ω _ P _ ψ hψ ν hν R hR => ?_⟩
  have h := h2 Ω P ψ hψ ν hν 1 le_rfl (h1 Ω P ψ hψ ν hν) R hR
  rwa [Real.toNNReal_one, Real.one_rpow, one_div, Real.inv_rpow (by linarith),
    ← Real.rpow_neg (by linarith)] at h

end PlanarASD
