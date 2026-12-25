module

public import PlanarASD.Proofs.Exits.Tests.Barrier
public import PlanarASD.Proofs.Barrier.Trial.Ring
public import PlanarASD.Proofs.Exits.Spread.Rebase
public import PlanarASD.Proofs.Inverse.AssemblyLaw
public import PlanarASD.Statements.Crossings.Quasi

/-! `TestsLarge.Stmt`: Lemma 13.6 for the mesh squares of side `l ≥ r^{1-2ζ}`: a barrier in one of
many small squares. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.ExitTests

/-- The places `c_1, …, c_m` of the proof of Lemma 13.6, on the horizontal segment in the middle of
the square. -/
private noncomputable def place (z : Plane) (l : ℝ) (m i : ℕ) : Plane :=
  z + (-(l / 4) + ((i : ℝ) + 1 / 2) * (l / (2 * m))) • EuclideanSpace.single 0 1

private theorem abs_offset_le {l : ℝ} (hl : 0 < l) {m i : ℕ} (hi : i < m) :
    |-(l / 4) + ((i : ℝ) + 1 / 2) * (l / (2 * m))| ≤ l / 4 := by
  have hm : (0 : ℝ) < m := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le i) hi
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have h1 : ((i : ℝ) + 1 / 2) * (l / (2 * m)) ≤ (m : ℝ) * (l / (2 * m)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (m : ℝ) * (l / (2 * m)) = l / 2 := by field_simp
  have h3 : 0 ≤ ((i : ℝ) + 1 / 2) * (l / (2 * m)) := by positivity
  rw [abs_le]
  constructor <;> linarith

private theorem openSquare_place_subset {z : Plane} {l s : ℝ} (hl : 0 < l) (hs : 7 * s ≤ l)
    {m i : ℕ} (hi : i < m) : openSquare (place z l m i) (3 * s) ⊆ openSquare z l := by
  intro x hx e
  have h1 := hx e
  have h2 : |place z l m i e - z e| ≤ l / 4 := by
    have : place z l m i e - z e = (-(l / 4) + ((i : ℝ) + 1 / 2) * (l / (2 * m))) *
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) e := by
      rw [place, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [this, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_offset_le hl hi)
    rw [PiLp.single_apply]
    split <;> simp
  have h3 := abs_sub_le (x e) (place z l m i e) (z e)
  linarith

private theorem le_norm_place_sub (z : Plane) {l : ℝ} (hl : 0 < l) {m i j : ℕ} (hm : 0 < m)
    (hij : i ≠ j) : l / (2 * m) ≤ ‖place z l m i - place z l m j‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : place z l m i - place z l m j =
      (((i : ℝ) - j) * (l / (2 * m))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [place, place, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
    exact_mod_cast this
  rw [h, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ l / (2 * m) by positivity)]
  exact le_mul_of_one_le_left (by positivity) h1

/-- The products of Lemma 4.9 for the events that a rescaled stream misses a set `R` which depends
on the increments in `{1/2 ≤ |x| ≤ 3/2}`, proof of Lemma 13.6. -/
private theorem measure_all_miss {γ Cp : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψm : Measurable ψ) {R : Set C(Plane, ℝ)} (hR : MeasurableSet R)
    (hdep : DependsOnInc 0 {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} (· ∈ R))
    (hprod : ∀ (n : ℕ) (F : Fin n → C(Plane, ℝ) → ℝ≥0∞) (q : ℝ), 1 ≤ n → (∀ i, Measurable (F i)) →
      ∀ (s k : ℝ) (z : Fin n → Plane), 0 < s → 20 ≤ k →
        (∀ i j, i ≠ j → k * s ≤ ‖z i - z j‖) →
        (∀ i, DependsOnInc (z i) (closedSquare (z i) s) (F i)) →
        1 + Cp * (n : ℝ) ^ (1 - min γ (1 - γ) / 2) * k ^ (-min γ (1 - γ)) ≤ q →
        ∫⁻ ω, ∏ i, F i (ψ ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q))
    {m : ℕ} (hm : 1 ≤ m) {s k q q₀ p : ℝ} (hs : 0 < s) (hk : 20 ≤ k) (z : Fin m → Plane)
    (hsep : ∀ i j, i ≠ j → k * (3 * s) ≤ ‖z i - z j‖)
    (hq : 1 + Cp * (m : ℝ) ^ (1 - min γ (1 - γ) / 2) * k ^ (-min γ (1 - γ)) ≤ q)
    (hq0 : 0 < q) (hqq : q ≤ q₀) (hp : 0 ≤ p)
    (hprob : ∀ i, ENNReal.ofReal p ≤ P {ω | rebase γ (z i) s (ψ ω) ∈ R}) :
    P {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R} ≤ ENNReal.ofReal (Real.exp (-(p * m / q₀))) := by
  set A : Fin m → Set C(Plane, ℝ) := fun i => (rebase γ (z i) s ⁻¹' R)ᶜ with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    ((InverseAsm.continuous_rebase γ (z i) s).measurable hR).compl
  set F : Fin m → C(Plane, ℝ) → ℝ≥0∞ := fun i => (A i).indicator 1 with hF
  have hFm : ∀ i, Measurable (F i) := fun i => measurable_one.indicator (hAm i)
  have hFd : ∀ i, DependsOnInc (z i) (closedSquare (z i) (3 * s)) (F i) := by
    intro i f g hfg
    have key : (rebase γ (z i) s f ∈ R) = (rebase γ (z i) s g ∈ R) := by
      refine hdep _ _ fun x hx => ?_
      have hx' : z i + s • x ∈ closedSquare (z i) (3 * s) := by
        intro e
        rw [PiLp.add_apply, PiLp.smul_apply, add_sub_cancel_left, smul_eq_mul, abs_mul,
          abs_of_pos hs]
        have h1 : |x e| ≤ 3 / 2 := (PiLp.norm_apply_le x e).trans hx.2
        have := mul_le_mul_of_nonneg_left h1 hs.le
        linarith
      have e := hfg _ hx'
      change s ^ (-γ) * (f (z i + s • x) - f (z i)) - s ^ (-γ) * (f (z i + s • 0) - f (z i)) =
        s ^ (-γ) * (g (z i + s • x) - g (z i)) - s ^ (-γ) * (g (z i + s • 0) - g (z i))
      rw [e, smul_zero, add_zero, sub_self, sub_self]
    have : f ∈ A i ↔ g ∈ A i := not_congr (iff_of_eq key)
    by_cases h : f ∈ A i
    · rw [hF]
      simp only [indicator_of_mem h, indicator_of_mem (this.1 h), Pi.one_apply]
    · rw [hF]
      simp only [indicator_of_notMem h, indicator_of_notMem (mt this.2 h)]
  have h := hprod m F q hm hFm (3 * s) k z (mul_pos three_pos hs) hk hsep hFd hq
  have hpow : ∀ i f, F i f ^ q = F i f := by
    intro i f
    by_cases hf : f ∈ A i
    · simp only [hF, indicator_of_mem hf, Pi.one_apply, ENNReal.one_rpow]
    · simp only [hF, indicator_of_notMem hf, ENNReal.zero_rpow_of_pos hq0]
  have hint : ∀ i, ∫⁻ ω, F i (ψ ω) ^ q ∂P ≤ ENNReal.ofReal (Real.exp (-p)) := by
    intro i
    have e : (fun ω => F i (ψ ω) ^ q) = (ψ ⁻¹' A i).indicator 1 := by
      funext ω
      rw [hpow]
      rfl
    have hm' : MeasurableSet (ψ ⁻¹' (rebase γ (z i) s ⁻¹' R)) :=
      hψm ((InverseAsm.continuous_rebase γ (z i) s).measurable hR)
    rw [e, lintegral_indicator_one (hψm (hAm i)), hA, preimage_compl,
      prob_compl_eq_one_sub hm', tsub_le_iff_right]
    refine le_trans ?_ (add_le_add le_rfl (hprob i))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hp, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-p)])
  have hleft : ∫⁻ ω, ∏ i, F i (ψ ω) ∂P = P {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R} := by
    have e : (fun ω => ∏ i, F i (ψ ω)) =
        {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R}.indicator 1 := by
      funext ω
      by_cases hω : ∀ i, rebase γ (z i) s (ψ ω) ∉ R
      · rw [indicator_of_mem (show ω ∈ {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R} from hω)]
        refine Finset.prod_eq_one fun i _ => ?_
        have : ψ ω ∈ A i := hω i
        simp only [hF, indicator_of_mem this, Pi.one_apply]
      · rw [indicator_of_notMem (show ω ∉ {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R} from hω)]
        obtain ⟨i, hi⟩ := not_forall.1 hω
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have : ψ ω ∉ A i := hi
        simp only [hF, indicator_of_notMem this]
    have hm' : MeasurableSet {ω | ∀ i, rebase γ (z i) s (ψ ω) ∉ R} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => hψm (hAm i)
    rw [e, lintegral_indicator_one hm']
  rw [hleft] at h
  refine h.trans ?_
  have hfac : ∀ i ∈ Finset.univ, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (Real.exp (-(p / q₀))) := by
    intro i _
    refine (ENNReal.rpow_le_rpow (hint i) (one_div_nonneg.2 hq0.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_one_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hp hq0 hqq)
  refine (Finset.prod_le_prod hfac).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

end PlanarASD.ExitTests

namespace PlanarASD

open PlanarASD.ExitTests

/-- **Lemma 13.6**, the squares of side `l ≥ r^{1-2ζ}`. -/
theorem TestsLarge.proof_of (hB : Barrier.Stmt) (hD : DimensionGtOne.Stmt) : TestsLarge.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ξ N ζ hξ hξ1 hN hζ hζ'
  have hζξ : ζ < ξ / 10 := hζ'.trans_le (min_le_left _ _)
  have hζγ : ζ < γ / 2 := hζ'.trans_le (min_le_right _ _)
  have hγ0 : 0 < γ := hγ.1
  have hγ1 : γ < 1 := hγ.2
  have hζ2 : ζ < 1 / 2 := by linarith
  have hdim : α < 1 - γ := hD φ μ hφ hμ γ hγ α hα
  set F := excess γ α with hFdef
  have hσ : 0 ≤ γ - F := by
    rw [hFdef, excess]
    linarith
  have hmax : max (excess γ α) 0 = F := max_eq_left hF
  -- the constants of the barrier, of the ring event and of the products
  obtain ⟨V, q, hgood, -, hloc⟩ := hB φ μ hφ hμ γ hγ α hα
  obtain ⟨C, r₀, R, hC, hr₀, -, hRring, hRm, hRdep, hRP, hRcost⟩ :=
    hloc (γ / 2) ⟨half_pos hγ0, half_lt_self hγ0⟩ (ξ / 2) (half_pos hξ)
  obtain ⟨p, hp, hring⟩ := RingPositive.proof φ μ hφ hμ γ hγ
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ0 (by linarith)
  have hb1 : b ≤ 1 / 2 := by
    have h1 : b ≤ γ := min_le_left _ _
    have h2 : b ≤ 1 - γ := min_le_right _ _
    linarith
  obtain ⟨Cp, hCp, hProd⟩ := ProductSquares.proof φ μ hφ hμ b hb0
  set ξ₀ := b / 2 with hξ₀
  have hξ₀0 : 0 < ξ₀ := half_pos hb0
  have hξ₀1 : ξ₀ ≤ 1 / 4 := by linarith
  set q₀ := 1 + 6 * Cp with hq₀
  have hq₀0 : 0 < q₀ := by linarith
  have hp2 : 0 < p / 2 := half_pos hp
  set c₀ := p / 2 / q₀ / 2 with hc₀
  have hc₀0 : 0 < c₀ := half_pos (div_pos hp2 hq₀0)
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 / 27 ∧ 3 * r ^ ζ ≤ min r₀ (1 / 27) ∧ 7 * r ^ ζ ≤ 1 ∧
      2 * r ^ (ζ * ξ₀) ≤ 1 ∧ 120 * r ^ (ζ * (1 - ξ₀)) ≤ 1 ∧
      98 * Real.exp (-(c₀ * r ^ (-(ζ * ξ₀)))) ≤ r ^ (N + 7) ∧ 9 * r ^ (ξ - 2 * ζ) ≤ 1 ∧
      9 * C * r ^ (ξ / 2) ≤ 1 := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num)))
      ((eventually_mul_rpow_le hζ 3 (lt_min hr₀ (by norm_num))).and
        ((eventually_mul_rpow_le hζ 7 one_pos).and
          ((eventually_mul_rpow_le (mul_pos hζ hξ₀0) 2 one_pos).and
            ((eventually_mul_rpow_le (mul_pos hζ (by linarith)) 120 one_pos).and
              ((eventually_exp_le hc₀0 (mul_pos hζ hξ₀0) _ _).and
                ((eventually_mul_rpow_le (by linarith) 9 one_pos).and
                  (eventually_mul_rpow_le (half_pos hξ) _ one_pos)))))))
  obtain ⟨r₁, hr₁, hr⟩ := exists_threshold ev
  refine ⟨r₁, hr₁, ?_⟩
  intro Ω _ P _ ψ hψ r hrt hrr ν hν
  have hr0 : 0 < r := IsTriadic.pos hrt
  obtain ⟨hr27, hrs, hr7, hrm, hrk, hrexp, hrV, hrC⟩ := hr r hr0 hrr
  have hr1 : r ≤ 1 := hr27.trans (by norm_num)
  have hψm : Measurable ψ := by
    obtain ⟨W, -, hW⟩ := hψ
    exact hW.measurable
  -- the streams in the units of a small square
  have hRprob : ∀ (c : Plane) (n : ℤ),
      ENNReal.ofReal (p / 2) ≤ P {ω | rebase γ c ((3 : ℝ) ^ n) (ψ ω) ∈ R} := by
    intro c n
    have hψ' := (StreamRebase.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 c n
    refine le_trans ?_ (hRP Ω P _ hψ')
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (hring Ω P _ hψ') _)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  -- the sides of the squares, the small sides and the number of places
  obtain ⟨n, hn⟩ := hrt
  have hn0 : n ≤ 0 := by
    by_contra h
    have h1 : (3 : ℝ) ^ (1 : ℤ) ≤ 3 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_one, ← hn] at h1
    linarith
  set n₀ := (-n).toNat with hn₀
  have hrn : r = (3 : ℝ) ^ (-(n₀ : ℤ)) := by
    rw [hn]
    congr 1
    omega
  have hn₀r : (n₀ : ℝ) + 1 ≤ 2 * r⁻¹ := by
    have h1 : (n₀ : ℝ) ≤ (3 : ℝ) ^ n₀ := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have h2 : r⁻¹ = (3 : ℝ) ^ n₀ := by
      rw [hrn, zpow_neg, inv_inv, zpow_natCast]
    have h3 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
    linarith
  set L : ℕ → ℝ := fun j => (3 : ℝ) ^ (-(j : ℤ)) with hL
  have hL0 : ∀ j, 0 < L j := fun j => zpow_pos three_pos _
  have hL1 : ∀ j, L j ≤ 1 := fun j => zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hLr : ∀ j ∈ Finset.range (n₀ + 1), r ≤ L j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hrn]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  set s : ℕ → ℝ := fun j => triadicFloor (r ^ ζ * L j) with hs
  have hrζ : 0 < r ^ ζ := Real.rpow_pos_of_pos hr0 _
  have hsj : ∀ j, IsTriadic (s j) ∧ s j ≤ r ^ ζ * L j ∧ r ^ ζ * L j < 3 * s j := fun j =>
    triadicFloor_spec (mul_pos hrζ (hL0 j))
  have hs0 : ∀ j, 0 < s j := fun j => IsTriadic.pos (hsj j).1
  set m := ⌊r ^ (-(ζ * ξ₀))⌋₊ with hm
  have hrneg : r ^ (-(ζ * ξ₀)) = (r ^ (ζ * ξ₀))⁻¹ := Real.rpow_neg hr0.le _
  have hrzx : 0 < r ^ (ζ * ξ₀) := Real.rpow_pos_of_pos hr0 _
  have hbig : 2 ≤ r ^ (-(ζ * ξ₀)) := by
    rw [hrneg, le_inv_comm₀ two_pos hrzx]
    linarith
  have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmle : (m : ℝ) ≤ r ^ (-(ζ * ξ₀)) := Nat.floor_le (Real.rpow_nonneg hr0.le _)
  have hmge : r ^ (-(ζ * ξ₀)) / 2 ≤ m := by
    have := (Nat.sub_one_lt_floor (r ^ (-(ζ * ξ₀)))).le
    rw [← hm] at this
    linarith
  set c : ℕ → (Fin 2 → ℤ) → Fin m → Plane := fun j k i => place (meshCentre (L j) k) (L j) m i
    with hc
  set bad : ℕ → (Fin 2 → ℤ) → Set Ω := fun j k =>
    {ω | ∀ i, rebase γ (c j k i) (s j) (ψ ω) ∉ R} with hbad
  set R2 : ℝ := (r ^ 2)⁻¹ with hR2
  set B : Set Ω := ⋃ j ∈ Finset.range (n₀ + 1), ⋃ k ∈ meshBox R2 (L j),
    ⋃ (_ : r ^ (1 - 2 * ζ) ≤ L j), bad j k with hBdef
  have hbadm : ∀ j k, MeasurableSet (bad j k) := by
    intro j k
    rw [hbad]
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (hψm ((InverseAsm.continuous_rebase γ (c j k i) (s j)).measurable hRm)).compl
  have hBm : MeasurableSet B := by
    refine (Finset.range (n₀ + 1)).measurableSet_biUnion fun j _ => ?_
    refine (meshBox R2 (L j)).measurableSet_biUnion fun k _ => ?_
    exact MeasurableSet.iUnion fun _ => hbadm j k
  refine ⟨B, hBm, ?_, fun ω hω => ?_⟩
  · -- the probability
    set e := Real.exp (-(c₀ * r ^ (-(ζ * ξ₀)))) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hbadP : ∀ j k, r ^ (1 - 2 * ζ) ≤ L j → P (bad j k) ≤ ENNReal.ofReal e := by
      intro j k hjl
      set l := L j with hl
      have hl0 : 0 < l := hL0 j
      set kk := l / (6 * m * s j) with hkk
      have hrm1 : 0 < r ^ (-(ζ * (1 - ξ₀))) := Real.rpow_pos_of_pos hr0 _
      have hkk1 : r ^ (-(ζ * (1 - ξ₀))) / 6 ≤ kk := by
        rw [hkk, div_le_div_iff₀ (by norm_num) (mul_pos (mul_pos (by norm_num) hm0) (hs0 j))]
        have h1 : (m : ℝ) * s j ≤ r ^ (-(ζ * ξ₀)) * (r ^ ζ * l) :=
          mul_le_mul hmle (hsj j).2.1 (hs0 j).le (Real.rpow_nonneg hr0.le _)
        have h2 : r ^ (-(ζ * (1 - ξ₀))) * (r ^ (-(ζ * ξ₀)) * r ^ ζ) = 1 := by
          rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
          ring_nf
          exact Real.rpow_zero r
        calc r ^ (-(ζ * (1 - ξ₀))) * (6 * m * s j)
            = 6 * (r ^ (-(ζ * (1 - ξ₀))) * (m * s j)) := by ring
          _ ≤ 6 * (r ^ (-(ζ * (1 - ξ₀))) * (r ^ (-(ζ * ξ₀)) * (r ^ ζ * l))) := by gcongr
          _ = 6 * l * (r ^ (-(ζ * (1 - ξ₀))) * (r ^ (-(ζ * ξ₀)) * r ^ ζ)) := by ring
          _ = l * 6 := by rw [h2]; ring
      have hkk20 : 20 ≤ kk := by
        refine le_trans ?_ hkk1
        have h1 : 120 ≤ r ^ (-(ζ * (1 - ξ₀))) := by
          rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _),
            inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 120), mul_comm]
          exact hrk
        linarith
      have hkk0 : 0 < kk := lt_of_lt_of_le (by norm_num) hkk20
      set qe := 1 + Cp * (m : ℝ) ^ (1 - min γ (1 - γ) / 2) * kk ^ (-min γ (1 - γ)) with hqe
      have hqe0 : 0 < qe := by
        have : 0 ≤ Cp * (m : ℝ) ^ (1 - min γ (1 - γ) / 2) * kk ^ (-min γ (1 - γ)) :=
          mul_nonneg (mul_nonneg (zero_le_one.trans hCp) (Real.rpow_nonneg hm0.le _))
            (Real.rpow_nonneg hkk0.le _)
        linarith
      have hqq : qe ≤ q₀ := by
        have e1 : 1 - min γ (1 - γ) / 2 = 1 - ξ₀ := by rw [← hb]
        have e2 : -min γ (1 - γ) = -(2 * ξ₀) := by rw [← hb, hξ₀]; ring
        have h1 : (m : ℝ) ^ (1 - ξ₀) ≤ r ^ (-(ζ * ξ₀) * (1 - ξ₀)) := by
          rw [Real.rpow_mul hr0.le]
          exact Real.rpow_le_rpow hm0.le hmle (by linarith)
        have h2 : kk ^ (-(2 * ξ₀)) ≤ 6 * r ^ (ζ * (1 - ξ₀) * (2 * ξ₀)) := by
          have h3 : kk ^ (-(2 * ξ₀)) ≤ (r ^ (-(ζ * (1 - ξ₀))) / 6) ^ (-(2 * ξ₀)) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hrm1 (by norm_num)) hkk1 (by linarith)
          refine h3.trans ?_
          rw [Real.div_rpow hrm1.le (by norm_num), ← Real.rpow_mul hr0.le, neg_mul_neg,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6), div_inv_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * ξ₀ ≤ 1)).trans
            (Real.rpow_one _).le
        have h4 : (m : ℝ) ^ (1 - ξ₀) * kk ^ (-(2 * ξ₀)) ≤ 6 := by
          refine (mul_le_mul h1 h2 (Real.rpow_nonneg hkk0.le _)
            (Real.rpow_nonneg hr0.le _)).trans ?_
          rw [mul_left_comm, ← Real.rpow_add hr0]
          refine mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one hr0.le hr1 ?_)
          have : 0 ≤ ζ * ξ₀ * (1 - ξ₀) := mul_nonneg (mul_nonneg hζ.le hξ₀0.le) (by linarith)
          linarith
        rw [hqe, e1, e2, hq₀, mul_assoc]
        have := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hCp)
        linarith
      have hsep : ∀ i i' : Fin m, i ≠ i' → kk * (3 * s j) ≤ ‖c j k i - c j k i'‖ := by
        intro i i' h
        have e1 : kk * (3 * s j) = l / (2 * m) := by
          have := (hs0 j).ne'
          rw [hkk]
          field_simp
          ring
        rw [e1]
        exact le_norm_place_sub _ hl0 hm1 (Fin.val_injective.ne h)
      obtain ⟨ns, hns⟩ := (hsj j).1
      have h := measure_all_miss (γ := γ) (Cp := Cp) (P := P) hψm hRm (hRdep 0)
        (fun n' F' q' h1 h2 => (hProd γ ⟨min_le_left _ _, by
          have : b ≤ 1 - γ := min_le_right _ _
          linarith⟩ Ω P ψ hψ n' F' q' h1 h2).2)
        hm1 (hs0 j) hkk20 (c j k) hsep le_rfl hqe0 hqq hp2.le
        (fun i => by rw [hns]; exact hRprob _ _)
      refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      have h1 := mul_le_mul_of_nonneg_left hmge (div_nonneg hp2.le hq₀0.le)
      calc c₀ * r ^ (-(ζ * ξ₀)) = p / 2 / q₀ * (r ^ (-(ζ * ξ₀)) / 2) := by rw [hc₀]; ring
        _ ≤ p / 2 / q₀ * m := h1
        _ = p / 2 * m / q₀ := by ring
    have hcard : ∀ j ∈ Finset.range (n₀ + 1),
        ((meshBox R2 (L j)).card : ℝ) ≤ 49 * (r ^ 6)⁻¹ := by
      intro j hj
      have hR0 : 0 ≤ R2 := by positivity
      refine (card_meshBox_le hR0 (hL0 j)).trans ?_
      have h1 : R2 / L j ≤ (r ^ 3)⁻¹ := by
        refine (div_le_div_of_nonneg_left hR0 hr0 (hLr j hj)).trans_eq ?_
        rw [hR2]
        field_simp
      have h2 : 1 ≤ (r ^ 3)⁻¹ := (one_le_inv₀ (pow_pos hr0 3)).2 (pow_le_one₀ hr0.le hr1)
      have h3 : 2 * (R2 / L j) + 5 ≤ 7 * (r ^ 3)⁻¹ := by linarith
      refine (pow_le_pow_left₀ (by have := div_nonneg hR0 (hL0 j).le; linarith) h3 2).trans_eq ?_
      field_simp
      ring
    have hj : ∀ j ∈ Finset.range (n₀ + 1),
        P (⋃ k ∈ meshBox R2 (L j), ⋃ (_ : r ^ (1 - 2 * ζ) ≤ L j), bad j k) ≤
          ENNReal.ofReal (49 * (r ^ 6)⁻¹ * e) := by
      intro j hj
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ k ∈ meshBox R2 (L j),
          P (⋃ (_ : r ^ (1 - 2 * ζ) ≤ L j), bad j k) ≤ ENNReal.ofReal e := by
        intro k _
        by_cases h : r ^ (1 - 2 * ζ) ≤ L j
        · simp only [h, iUnion_true]
          exact hbadP j k h
        · simp only [h, iUnion_false, measure_empty]
          exact zero_le
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcard j hj) he0)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : r⁻¹ * (r ^ 6)⁻¹ * r ^ (N + 7) = r ^ N := by
      rw [Real.rpow_add hr0, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h8 : (0 : ℝ) ≤ 49 * (r ^ 6)⁻¹ * e := mul_nonneg (by positivity) he0
    calc ((n₀ + 1 : ℕ) : ℝ) * (49 * (r ^ 6)⁻¹ * e)
        ≤ 2 * r⁻¹ * (49 * (r ^ 6)⁻¹ * e) := by
          refine mul_le_mul_of_nonneg_right ?_ h8
          push_cast
          exact hn₀r
      _ = r⁻¹ * (r ^ 6)⁻¹ * (98 * e) := by ring
      _ ≤ r⁻¹ * (r ^ 6)⁻¹ * r ^ (N + 7) := mul_le_mul_of_nonneg_left hrexp (by positivity)
      _ = r ^ N := h7
  · -- the test functions
    intro l k hlt hl1 hlI hsub
    have hl0 : 0 < l := IsTriadic.pos hlt
    have hlr : r ^ (1 - 2 * ζ) ≤ l := hlI
    have hrl : r ≤ l := by
      refine le_trans ?_ hlr
      conv_lhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    obtain ⟨j, hj, hjl⟩ : ∃ j ∈ Finset.range (n₀ + 1), L j = l := by
      obtain ⟨a, ha⟩ := hlt
      have ha0 : a ≤ 0 := by
        by_contra h
        have h1 : (3 : ℝ) ^ (1 : ℤ) ≤ 3 ^ a := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_one, ← ha] at h1
        linarith
      have ha1 : -(n₀ : ℤ) ≤ a := by
        rw [hrn, ha] at hrl
        exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hrl
      refine ⟨(-a).toNat, Finset.mem_range.2 (by omega), ?_⟩
      rw [ha]
      change (3 : ℝ) ^ (-(((-a).toNat : ℕ) : ℤ)) = 3 ^ a
      congr 1
      omega
    subst hjl
    have hk : k ∈ meshBox R2 (L j) := mem_meshBox hl0 hsub
    have hgoodk : ∃ i, rebase γ (c j k i) (s j) (ψ ω) ∈ R := by
      by_contra h
      rw [not_exists] at h
      refine hω (mem_biUnion hj (mem_biUnion hk (mem_iUnion.2 ⟨hlr, h⟩)))
    obtain ⟨i, hi⟩ := hgoodk
    set f := rebase γ (c j k i) (s j) (ψ ω) with hf
    have hsl : s j ≤ r ^ ζ * L j := (hsj j).2.1
    have hsl7 : 7 * s j ≤ L j := by
      have := mul_le_mul_of_nonneg_right hr7 hl0.le
      linarith
    have hs1 : s j ≤ 1 := by
      have := hL1 j
      linarith [hs0 j]
    set rs := r / s j with hrsdef
    have hrs0 : 0 < rs := div_pos hr0 (hs0 j)
    have hrst : IsTriadic rs := by
      obtain ⟨ns, hns⟩ := (hsj j).1
      exact ⟨n - ns, by rw [hrsdef, hns, hn, zpow_sub₀ (by norm_num)]⟩
    have hrsle : rs ≤ 3 * r ^ ζ := by
      rw [hrsdef, div_le_iff₀ (hs0 j)]
      have h1 : r ^ ζ * r ≤ r ^ ζ * L j := mul_le_mul_of_nonneg_left hrl hrζ.le
      have h2 := (hsj j).2.2
      have h3 : r = r ^ ζ * r * (r ^ ζ)⁻¹ := by field_simp
      have h4 : r ^ ζ * r ≤ 3 * s j := by linarith
      have h5 : r ≤ r ^ (1 - ζ) * r ^ ζ := by
        rw [← Real.rpow_add hr0]
        rw [sub_add_cancel, Real.rpow_one]
      have h6 : r ^ (1 - ζ) ≤ 3 * s j := by
        have h7 : r ^ ζ * r ^ (1 - 2 * ζ) = r ^ (1 - ζ) := by
          rw [← Real.rpow_add hr0]
          ring_nf
        have h8 := mul_le_mul_of_nonneg_left hlr hrζ.le
        linarith
      have h9 := mul_le_mul_of_nonneg_right h6 hrζ.le
      linarith
    have hrs27 : rs ≤ 1 / 27 := hrsle.trans (hrs.trans (min_le_right _ _))
    have hrsr₀ : rs ≤ r₀ := hrsle.trans (hrs.trans (min_le_left _ _))
    have hrs1 : rs ≤ 1 := hrs27.trans (by norm_num)
    have hbp := (hgood rs hrst hrs27 f (hRring hi)).1
    have hlc := hRcost f hi rs hrst hrsr₀
    have hsγ : 0 < s j ^ (-γ) := Real.rpow_pos_of_pos (hs0 j) _
    have hνs : s j ^ (-γ) * ν ∈ band γ rs := by
      have e1 : rs ^ γ = s j ^ (-γ) * r ^ γ := by
        rw [hrsdef, Real.div_rpow hr0.le (hs0 j).le, Real.rpow_neg (hs0 j).le, div_eq_inv_mul]
      have e2 : (3 * rs) ^ γ = s j ^ (-γ) * (3 * r) ^ γ := by
        rw [hrsdef, ← mul_div_assoc, Real.div_rpow (by positivity) (hs0 j).le,
          Real.rpow_neg (hs0 j).le, div_eq_inv_mul]
      refine ⟨?_, ?_⟩
      · rw [e1]
        exact mul_le_mul_of_nonneg_left hν.1 hsγ.le
      · rw [e2]
        exact mul_lt_mul_of_pos_left hν.2 hsγ
    have hν0 : 0 ≤ ν := (Real.rpow_nonneg hr0.le _).trans hν.1
    set K := C * rs ^ (F - ξ / 2) with hKdef
    have hK : ∀ z : Plane, ∫ x in closedSquare z 1, costDensity (s j ^ (-γ) * ν)
        (rebase γ (c j k i) (s j) (ψ ω)) (∇ (V rs f)) (q rs f) x ≤ K := by
      intro z
      have := hlc.square _ hνs z 1 hrs1 le_rfl
      rwa [Real.one_rpow, mul_one] at this
    have hplace := openSquare_place_subset (z := meshCentre (L j) k) hl0 hsl7 i.isLt
    obtain ⟨Vn, qn, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ :=
      barrier_square hν0 (hs0 j) (ψ ω) (c j k i) hplace hbp hK
    refine ⟨Vn, qn, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · refine le_trans ?_ h7
      have h10 : r ^ ζ * L j / 3 ≤ s j := by
        have := (hsj j).2.2
        linarith
      have h11 := pow_le_pow_left₀ (by positivity) h10 2
      refine le_trans ?_ h11
      have h12 : r ^ ξ = r ^ (ξ - 2 * ζ) * (r ^ ζ) ^ 2 := by
        rw [← Real.rpow_natCast (r ^ ζ), ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
        push_cast
        ring_nf
      rw [h12, div_pow, mul_pow]
      have h13 : 0 ≤ (r ^ ζ) ^ 2 * L j ^ 2 := by positivity
      have h14 := mul_le_mul_of_nonneg_right hrV h13
      linarith
    · refine h9.trans ?_
      set l := L j with hl
      have hH : unitTime γ α r = r ^ (-F) := by rw [unitTime, hmax]
      have hσ' : timeGap γ α = γ - F := by rw [timeGap, hmax]
      have hrF : 0 < r ^ F := Real.rpow_pos_of_pos hr0 _
      have hlσ : 0 < l ^ (γ - F) := Real.rpow_pos_of_pos hl0 _
      have hT : r ^ F * l ^ (γ - F) ≤ l ^ 2 / relaxTime γ α r l := by
        have hT0 : 0 < relaxTime γ α r l := by
          unfold relaxTime unitTime
          exact mul_pos (pow_pos hl0 2) (lt_min (Real.rpow_pos_of_pos hr0 _)
            (mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hl0 _)))
        have hT1 : relaxTime γ α r l ≤ l ^ 2 * (r ^ (-F) * l ^ (-(γ - F))) := by
          rw [relaxTime, hH, hσ']
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg l)
        rw [le_div_iff₀ hT0]
        refine (mul_le_mul_of_nonneg_left hT1 (mul_nonneg hrF.le hlσ.le)).trans_eq ?_
        rw [Real.rpow_neg hr0.le, Real.rpow_neg hl0.le]
        have := hrF.ne'
        have := hlσ.ne'
        field_simp
      have e1 : s j ^ γ * rs ^ (F - ξ / 2) =
          r ^ F * r ^ (-(ξ / 2)) * (s j ^ (γ - F) * s j ^ (ξ / 2)) := by
        have h1 : rs ^ (F - ξ / 2) = r ^ F * r ^ (-(ξ / 2)) / s j ^ (F - ξ / 2) := by
          rw [hrsdef, Real.div_rpow hr0.le (hs0 j).le, sub_eq_add_neg F, Real.rpow_add hr0,
            ← sub_eq_add_neg]
        have h2 : s j ^ γ = s j ^ (γ - F) * s j ^ (ξ / 2) * s j ^ (F - ξ / 2) := by
          rw [← Real.rpow_add (hs0 j), ← Real.rpow_add (hs0 j)]
          ring_nf
        have := (Real.rpow_pos_of_pos (hs0 j) (F - ξ / 2)).ne'
        rw [h1, h2]
        field_simp
        exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (hs0 j) _).ne'
      have h2 : s j ^ (γ - F) * s j ^ (ξ / 2) ≤ l ^ (γ - F) := by
        have hsle : s j ≤ l := by linarith [hs0 j]
        refine (mul_le_of_le_one_right (Real.rpow_nonneg (hs0 j).le _)
          (Real.rpow_le_one (hs0 j).le hs1 (half_pos hξ).le)).trans ?_
        exact Real.rpow_le_rpow (hs0 j).le hsle hσ
      have h3 : 9 * C * r ^ (-(ξ / 2)) ≤ r ^ (-ξ) := by
        have e : r ^ (-(ξ / 2)) = r ^ (ξ / 2) * r ^ (-ξ) := by
          rw [← Real.rpow_add hr0]
          ring_nf
        have := mul_le_mul_of_nonneg_right hrC (Real.rpow_nonneg hr0.le (-ξ))
        rw [e]
        linarith
      have hrx : 0 ≤ r ^ (-(ξ / 2)) := Real.rpow_nonneg hr0.le _
      calc s j ^ γ * (9 * K) = 9 * C * (s j ^ γ * rs ^ (F - ξ / 2)) := by rw [hKdef]; ring
        _ = 9 * C * r ^ (-(ξ / 2)) * (r ^ F * (s j ^ (γ - F) * s j ^ (ξ / 2))) := by
            rw [e1]; ring
        _ ≤ r ^ (-ξ) * (r ^ F * l ^ (γ - F)) :=
            mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hrF.le)
              (mul_nonneg hrF.le (mul_nonneg (Real.rpow_nonneg (hs0 j).le _)
                (Real.rpow_nonneg (hs0 j).le _))) (Real.rpow_nonneg hr0.le _)
        _ ≤ r ^ (-ξ) * (l ^ 2 / relaxTime γ α r l) :=
            mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hr0.le _)

end PlanarASD
