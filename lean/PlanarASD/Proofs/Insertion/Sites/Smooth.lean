module

public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyStream
import PlanarASD.Proofs.Gauss.Kernels.FieldLaw
import PlanarASD.Proofs.Gauss.Kernels.LongShells
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Insertion.Sites.Diff
import PlanarASD.Proofs.Insertion.Sites.Fields
import PlanarASD.Proofs.Insertion.Sites.Shifts

/-! # The smooth part, at most radii (proof of Lemma 10.5)

Proof of `TypicalSmooth.Stmt`. On the disk of radius `3/2`, the function
`ψ̃_{y,R} - Y_{y,R}` is the long range part `Z_{y,R}` of the field, up to a constant. The first two
derivatives of `Z_{y,R}` are measured by `diffNorm`; scaling and (4.4) bound its mean, the
shifts of the shells change it little, and (10.10) does the rest. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

variable {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

/-- `ψ - ψ z` is a field of `k x - k z`. -/
private theorem field_sub_const (hW : IsIsonormal W P) {k : Plane → NoisePoint → ℝ}
    {ψ : Ω → C(Plane, ℝ)} (h : IsFieldOf k W P ψ) (z : Plane) :
    IsFieldOf (fun x p => k x p - k z p) W P fun ω => ψ ω - ContinuousMap.const Plane (ψ ω z) := by
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun x => ?_, fun x => ?_⟩
  · exact (ContinuousMap.measurable_iff_eval.1 h.measurable x).sub
      (ContinuousMap.measurable_iff_eval.1 h.measurable z)
  · obtain ⟨g, hg, hx⟩ := h.eval x
    obtain ⟨g', hg', hz⟩ := h.eval z
    refine ⟨g - g', ?_, ?_⟩
    · filter_upwards [Lp.coeFn_sub g g', hg, hg'] with p a b c
      rw [a, Pi.sub_apply, b, c]
    · filter_upwards [hx, hz, hW.sub_ae g g'] with ω a b c
      rw [c, ← a, ← b]; rfl

/-- The change of the noise point that belongs to `x ↦ z + 3 ^ n x`. -/
private noncomputable def moveNoise' (n : ℤ) (z : Plane) (p : NoisePoint) : NoisePoint :=
  (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ n * scale p)⁻¹ • z)

private theorem measurePreserving_moveNoise' (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ)
    (z : Plane) : MeasurePreserving (moveNoise' n z) (noiseMeasure μ) (noiseMeasure μ) := by
  have h1 : MeasurePreserving (fun j : ℤ => j + n) Measure.count Measure.count :=
    measurePreserving_add_right _ n
  have hs : ∀ j : ℤ, Measurable fun u : ℝ => ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z := fun j => by
    fun_prop
  refine h1.skew_product (g := fun (j : ℤ) (q : ℝ × Plane) =>
    (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) ?_
    (Filter.Eventually.of_forall fun j => ?_)
  · refine measurable_from_prod_countable_right fun j => ?_
    exact measurable_fst.prodMk (measurable_snd.add ((hs j).comp measurable_fst))
  · have h2 : MeasurePreserving (fun q : ℝ × Plane =>
        (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) (μ.prod volume)
        (μ.prod volume) :=
      (MeasurePreserving.id μ).skew_product
        (g := fun u y => y + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z)
        (measurable_snd.add ((hs j).comp measurable_fst))
        (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
    exact h2.map_eq

private theorem shellKernel_move {γ : ℝ} {φ : Plane → ℝ} (n : ℤ) (z x : Plane) {p : NoisePoint}
    (hs : 0 < scale p) :
    ((3 : ℝ) ^ n) ^ (-γ) * shellKernel γ φ (z + (3 : ℝ) ^ n • x) (moveNoise' n z p) =
      shellKernel γ φ x p := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hsc : scale (moveNoise' n z p) = 3 ^ n * scale p := by
    simp only [scale, moveNoise']
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
  have e1 : (3 ^ n * scale p)⁻¹ • (z + (3 : ℝ) ^ n • x) - (moveNoise' n z p).2.2 =
      (scale p)⁻¹ • x - p.2.2 := by
    simp only [moveNoise', smul_add, smul_smul]
    rw [show (3 ^ n * scale p)⁻¹ * (3 : ℝ) ^ n = (scale p)⁻¹ by field_simp]
    abel
  rw [shellKernel, hsc, e1, shellKernel, Real.mul_rpow h3.le hs.le, Real.rpow_neg h3.le]
  have : ((3 : ℝ) ^ n) ^ γ ≠ 0 := (Real.rpow_pos_of_pos h3 _).ne'
  field_simp

/-- **Scaling of the long range part**, proof of Lemma 10.5. -/
private theorem map_rebase_long [IsFiniteMeasure μ] [IsProbabilityMeasure P] {γ : ℝ}
    {φ : Plane → ℝ} (hμ : IsScaleMeasure μ) (hW : IsIsonormal W P) (m n : ℤ) (y : Plane)
    {Z Z₀ : Ω → C(Plane, ℝ)}
    (hZ : IsFieldOf (partKernel (shells (Ioi (m + n))) (streamKernel γ φ)) W P Z)
    (hZ₀ : IsFieldOf (partKernel (shells (Ioi n)) (streamKernel γ φ)) W P Z₀) :
    P.map (fun ω => rebase γ y ((3 : ℝ) ^ m) (Z ω)) = P.map Z₀ := by
  have hF := hZ.affine hW (((3 : ℝ) ^ m) ^ (-γ))
    ⟨fun x : Plane => y + (3 : ℝ) ^ m • x, by fun_prop⟩
  have hG := field_sub_const hW hF 0
  have e : (fun ω => rebase γ y ((3 : ℝ) ^ m) (Z ω)) = fun ω =>
      (((3 : ℝ) ^ m) ^ (-γ) • (Z ω).comp ⟨fun x : Plane => y + (3 : ℝ) ^ m • x, by fun_prop⟩) -
        ContinuousMap.const Plane ((((3 : ℝ) ^ m) ^ (-γ) •
          (Z ω).comp ⟨fun x : Plane => y + (3 : ℝ) ^ m • x, by fun_prop⟩ : C(Plane, ℝ)) 0) := by
    funext ω
    ext x
    change ((3 : ℝ) ^ m) ^ (-γ) * (Z ω (y + (3 : ℝ) ^ m • x) - Z ω y) =
      ((3 : ℝ) ^ m) ^ (-γ) * Z ω (y + (3 : ℝ) ^ m • x) -
        ((3 : ℝ) ^ m) ^ (-γ) * Z ω (y + (3 : ℝ) ^ m • (0 : Plane))
    rw [smul_zero, add_zero]; ring
  rw [e]
  refine FieldLaw.proof μ Ω Ω P P W W hW hW _ _ _ Z₀ hG hZ₀ fun a b => ?_
  have hT := measurePreserving_moveNoise' μ m y
  set k : Plane → NoisePoint → ℝ := fun x p =>
    ((3 : ℝ) ^ m) ^ (-γ) * partKernel (shells (Ioi (m + n))) (streamKernel γ φ)
        (y + (3 : ℝ) ^ m • x) p -
      ((3 : ℝ) ^ m) ^ (-γ) * partKernel (shells (Ioi (m + n))) (streamKernel γ φ)
        (y + (3 : ℝ) ^ m • (0 : Plane)) p with hk
  have hker : ∀ x : Plane, ∀ᵐ p ∂noiseMeasure μ,
      k x (moveNoise' m y p) = partKernel (shells (Ioi n)) (streamKernel γ φ) x p := by
    intro x
    filter_upwards [hμ.ae_mem] with p hp
    have hs : 0 < scale p := mul_pos (by positivity) (by linarith [hp.1])
    have hiff : moveNoise' m y p ∈ shells (Ioi (m + n)) ↔ p ∈ shells (Ioi n) := by
      change m + n < p.1 + m ↔ n < p.1
      omega
    simp only [hk, smul_zero, add_zero, partKernel]
    by_cases hJ : p ∈ shells (Ioi n)
    · rw [indicator_of_mem (hiff.2 hJ), indicator_of_mem (hiff.2 hJ), indicator_of_mem hJ,
        streamKernel, streamKernel, streamKernel]
      have h1 := shellKernel_move (γ := γ) (φ := φ) m y x hs
      have h2 := shellKernel_move (γ := γ) (φ := φ) m y 0 hs
      rw [smul_zero, add_zero] at h2
      linear_combination h1 - h2
    · rw [indicator_of_notMem (fun h => hJ (hiff.1 h)),
        indicator_of_notMem (fun h => hJ (hiff.1 h)), indicator_of_notMem hJ]
      ring
  have hm := ((hG.memLp a).integrable_mul (hG.memLp b)).aestronglyMeasurable
  change ∫ p, k a p * k b p ∂noiseMeasure μ = _
  nth_rw 1 [← hT.map_eq]
  rw [integral_map hT.aemeasurable (by rw [hT.map_eq]; exact hm)]
  refine integral_congr_ae ?_
  filter_upwards [hker a, hker b] with p ha hb
  exact congrArg₂ (· * ·) ha hb

/-- The two exponents: `R^{j-γ} l^{γ-j} ≤ λ^{-3} min(l/R, R/l)^{1-γ}` for `l > λR`, proof of Lemma
10.5. -/
private theorem exponent_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {n d : ℤ} (hn : n ≤ 0) (hd : n < d)
    {j : ℝ} (hj : j = 1 ∨ j = 2) :
    (3 : ℝ) ^ ((γ - j) * (d : ℝ)) ≤ ((3 : ℝ) ^ n) ^ (-3 : ℝ) * weight (1 - γ) d := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  rw [weight, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
  rcases le_or_gt 0 d with h | h
  · have h' : (0 : ℝ) ≤ d := by exact_mod_cast h
    rw [abs_of_nonneg h']
    rcases hj with rfl | rfl <;> nlinarith
  · have h' : (d : ℝ) < 0 := by exact_mod_cast h
    have h'' : (n : ℝ) < d := by exact_mod_cast hd
    rw [abs_of_neg h']
    rcases hj with rfl | rfl <;> nlinarith

/-- **The shifts change the long range part by little**, proof of Lemma 10.5. -/
private theorem exists_shift_smooth [IsFiniteMeasure μ] {γ Cs : ℝ} {φ : Plane → ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hCs : 0 < Cs)
    (hshell : ∀ h : NoiseSpace μ, ∃ F, ShellFns γ Cs φ h F) {m n : ℤ} (hn : n ≤ 0) (y : Plane)
    {Z : Ω → C(Plane, ℝ)}
    (hZ : IsFieldOf (partKernel (shells (Ioi (m + n))) (streamKernel γ φ)) W P Z)
    (h : NoiseSpace μ) :
    ∃ G : C(Plane, ℝ),
      (∀ x, ∫ p, partKernel (shells (Ioi (m + n))) (streamKernel γ φ) x p * h p ∂noiseMeasure μ =
        G x) ∧
      diffNorm (rebase γ y ((3 : ℝ) ^ m) G) ≤ ENNReal.ofReal
        (2 * Cs * ((3 : ℝ) ^ n) ^ (-3 : ℝ) *
          ∑' j : ℤ, shellNorm h j * weight (1 - γ) (j - m)) := by
  have hγ1 := hγ.2
  have hκ : 0 < 1 - γ := by linarith
  set R : ℝ := (3 : ℝ) ^ m with hR
  have hR0 : 0 < R := by positivity
  set lm : ℝ := ((3 : ℝ) ^ n) ^ (-3 : ℝ) with hlm
  have hlm0 : 0 < lm := Real.rpow_pos_of_pos (by positivity) _
  set S : ℝ := ∑' j : ℤ, shellNorm h j * weight (1 - γ) (j - m) with hS
  obtain ⟨F, hF⟩ := hshell h
  set G : Plane → ℝ := fun x =>
    ∫ p, partKernel (shells (Ioi (m + n))) (streamKernel γ φ) x p * h p ∂noiseMeasure μ with hG
  set g : ℤ → Plane → ℝ := fun j x => if m + n < j then F j x - F j 0 else 0 with hg
  have hsum : ∀ x, HasSum (fun j => g j x) (G x) := by
    intro x
    have h1 := hasSum_shellPart (hZ.memLp x) h
    have e : ∀ j, (∫ p, partKernel (shells (Ioi (m + n))) (streamKernel γ φ) x p *
        shellPart h j p ∂noiseMeasure μ) = g j x := by
      intro j
      by_cases hj : m + n < j
      · rw [hg]
        simp only [ite_eq_left hj]
        rw [← hF.stream]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_shellPart h j] with p a
        rw [a, partKernel]
        by_cases hp : p ∈ shells {j}
        · rw [indicator_of_mem (show p ∈ shells (Ioi (m + n)) by
            change m + n < p.1
            rw [show p.1 = j from hp]; exact hj)]
        · rw [indicator_of_notMem hp, mul_zero, mul_zero]
      · rw [hg]
        simp only [ite_eq_right hj]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [coeFn_shellPart h j] with p a
        rw [a, partKernel, Pi.zero_apply]
        by_cases hp : p ∈ shells {j}
        · rw [indicator_of_notMem (show p ∉ shells (Ioi (m + n)) from fun c => hj (by
            have : m + n < p.1 := c
            rwa [show p.1 = j from hp] at this)), zero_mul]
        · rw [indicator_of_notMem hp, mul_zero]
    rwa [funext e] at h1
  set B : ℤ → ℝ := fun j => Cs * lm * (shellNorm h j * weight (1 - γ) (j - m)) with hB
  have hBs : HasSum B (Cs * lm * S) := (summable_shellNorm_mul h hκ m).hasSum.mul_left _
  have hB0 : ∀ j, 0 ≤ B j := fun j => mul_nonneg (mul_nonneg hCs.le hlm0.le)
    (mul_nonneg (shellNorm_nonneg h j) (weight_pos _ _).le)
  -- the two estimates of one shell
  have hscale : ∀ (j : ℤ) (i : ℝ), (i = 1 ∨ i = 2) → m + n < j →
      R ^ (-γ) * R ^ i * (Cs * (3 : ℝ) ^ ((γ - i) * j) * shellNorm h j) ≤ B j := by
    intro j i hi hj
    have e : R ^ (-γ) * R ^ i * (3 : ℝ) ^ ((γ - i) * j) =
        (3 : ℝ) ^ ((γ - i) * ((j - m : ℤ) : ℝ)) := by
      rw [← Real.rpow_add hR0, hR, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have h1 := exponent_le hγ hn (show n < j - m by omega) hi
    rw [← e] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hCs.le (shellNorm_nonneg h j))
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
    rw [hB]; ring
  have d1 : ∀ (j : ℤ) (z : Plane), ‖fderiv ℝ (F j) z‖ ≤
      Cs * (3 : ℝ) ^ ((γ - 1) * j) * shellNorm h j := by
    intro j z
    rw [← norm_iteratedFDeriv_one]
    exact_mod_cast hF.deriv j 1 (by norm_num) z
  have d2 : ∀ (j : ℤ) (z : Plane), ‖fderiv ℝ (fderiv ℝ (F j)) z‖ ≤
      Cs * (3 : ℝ) ^ ((γ - 2) * j) * shellNorm h j := by
    intro j z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact_mod_cast hF.deriv j 2 le_rfl z
  have hsm : ∀ j, ContDiff ℝ 2 (F j) := fun j => (hF.smooth j).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have E1 : ∀ a v : Plane, |R ^ (-γ) * (G (a + R • v) - G a)| ≤ Cs * lm * S * ‖v‖ := by
    intro a v
    have h1 := ((hsum (a + R • v)).sub (hsum a)).mul_left (R ^ (-γ))
    rw [← h1.tsum_eq, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hBs.mul_right ‖v‖) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ R ^ (-γ) by positivity)]
    by_cases hj : m + n < j
    · simp only [hg, ite_eq_left hj, sub_sub_sub_cancel_right]
      have h2 := (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hsm j).differentiable two_ne_zero z) (fun z _ => d1 j z)
        (mem_univ a) (mem_univ (a + R • v))
      rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR0.le] at h2
      have h3 := hscale j 1 (Or.inl rfl) hj
      rw [Real.rpow_one] at h3
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
    · simp only [hg, ite_eq_right hj, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (hB0 j) (norm_nonneg v)
  have E2 : ∀ a u v : Plane, |R ^ (-γ) * (G (a + R • u + R • v) - G (a + R • u) - G (a + R • v) +
      G a)| ≤ Cs * lm * S * (‖u‖ * ‖v‖) := by
    intro a u v
    have h1 := ((((hsum (a + R • u + R • v)).sub (hsum (a + R • u))).sub (hsum (a + R • v))).add
      (hsum a)).mul_left (R ^ (-γ))
    rw [← h1.tsum_eq, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hBs.mul_right (‖u‖ * ‖v‖)) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ R ^ (-γ) by positivity)]
    by_cases hj : m + n < j
    · have e : g j (a + R • u + R • v) - g j (a + R • u) - g j (a + R • v) + g j a =
          F j (a + R • u + R • v) - F j (a + R • u) - F j (a + R • v) + F j a := by
        simp only [hg, ite_eq_left hj]; ring
      rw [e]
      have h2 := abs_diff₂_le' (hsm j) (d2 j) a (R • u) (R • v)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hR0.le] at h2
      have h3 := hscale j 2 (Or.inr rfl) hj
      rw [Real.rpow_two] at h3
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      refine le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right h3 (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
    · simp only [hg, ite_eq_right hj, sub_self, add_zero, abs_zero, mul_zero]
      exact mul_nonneg (hB0 j) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  have hS0 : 0 ≤ S := tsum_nonneg fun j =>
    mul_nonneg (shellNorm_nonneg h j) (weight_pos _ _).le
  have hK : 0 ≤ Cs * lm * S := mul_nonneg (mul_nonneg hCs.le hlm0.le) hS0
  have hGc : Continuous G := by
    refine (LipschitzWith.of_dist_le' (K := R ^ γ * (Cs * lm * S) * R⁻¹) fun a b => ?_).continuous
    have h1 := E1 b (R⁻¹ • (a - b))
    rw [smul_inv_smul₀ hR0.ne', add_sub_cancel, abs_mul,
      abs_of_nonneg (show 0 ≤ R ^ (-γ) by positivity), norm_smul, norm_inv,
      Real.norm_of_nonneg hR0.le] at h1
    have e : R ^ γ * R ^ (-γ) = 1 := by
      rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R ^ γ by positivity)
    rw [← mul_assoc, e, one_mul] at h2
    rw [Real.dist_eq, dist_eq_norm]
    exact h2.trans_eq (by ring)
  refine ⟨⟨G, hGc⟩, fun x => rfl, ?_⟩
  have hfin : 2 * Cs * lm * S = Cs * lm * S + Cs * lm * S := by ring
  rw [hfin]
  have hpt : ∀ x v : Plane, y + R • (x + v) = y + R • x + R • v := fun x v => by
    rw [smul_add, add_assoc]
  refine diffNorm_le hK hK (fun x v _ _ => ?_) (fun x u v _ _ _ _ => ?_)
  · change |R ^ (-γ) * (G (y + R • (x + v)) - G y) - R ^ (-γ) * (G (y + R • x) - G y)| ≤ _
    rw [← mul_sub, sub_sub_sub_cancel_right, hpt]
    exact E1 _ _
  · change |R ^ (-γ) * (G (y + R • (x + u + v)) - G y) - R ^ (-γ) * (G (y + R • (x + u)) - G y) -
      R ^ (-γ) * (G (y + R • (x + v)) - G y) + R ^ (-γ) * (G (y + R • x) - G y)| ≤ _
    have e : y + R • (x + u + v) = y + R • x + R • u + R • v := by rw [hpt, hpt]
    rw [e, hpt, hpt]
    refine le_trans (le_of_eq (congrArg abs ?_)) (E2 (y + R • x) u v)
    ring

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- Step `u.typ.Z`, proof of Lemma 10.5. -/
theorem TypicalSmooth.proof : TypicalSmooth.Stmt := by
  intro φ μ _ hφ hμ γ hγ A₀ hA₀ hsupp ρ₀ hρ lam hlam hlam27 hA
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  obtain ⟨n, rfl⟩ := hlam
  have hn : n ≤ 0 := by
    have h1 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (0 : ℤ) := by rw [zpow_zero]; linarith
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ0 (by linarith)
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨C, hC⟩ := LongShells.proof φ μ hφ hμ b hb0 2 1 (-n).toNat 2
  obtain ⟨Cs, hCs, hshell⟩ := exists_shellFns (μ := μ) hφ hμ hγ
  have hκ0 : 0 < 1 - γ := by linarith
  obtain ⟨T, hT, hMR⟩ := exists_mostRadii hκ0
  set M₀ : ℝ := 2 * (max C 1 * (3 : ℝ) ^ (-((1 - γ) * (1 : ℕ) * n))) with hM₀
  set A₁ : ℝ := max M₀ (2 * Cs * ((3 : ℝ) ^ n) ^ (-3 : ℝ)) with hA₁
  have hM₀0 : 0 < M₀ := by
    have : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
    positivity
  have hA₁0 : 0 < A₁ := lt_max_of_lt_left hM₀0
  refine ⟨max 1 (T * A₁), le_max_left _ _, (3 : ℝ) ^ (-(20 : ℕ) : ℤ), by positivity, ?_⟩
  intro Ω _ P _ W ψ Y hY L hL hLle y
  obtain ⟨N, hN, rfl⟩ := exists_nat_of_triadic hL hLle
  have hW := hY.isonormal
  have hex : ∀ j : ℤ, ∃ Z : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (shells (Ioi j)) (streamKernel γ φ)) W P Z := fun j =>
    (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _ (measurableSet_shells _)).1
  have hex' : ∀ j : ℤ, ∃ Z : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (shells (Iic j)) (shellKernel γ φ)) W P Z := fun j =>
    (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _ (measurableSet_shells _)).2.2 j subset_rfl
  choose Z hZ using hex
  choose Ψ hΨ using hex'
  have hreb : ∀ R : ℝ, Measurable (rebase γ y R) := by
    intro R
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (((continuous_eval_const (y + R • x)).measurable.sub
      (continuous_eval_const y).measurable).const_mul _)
  -- the mean
  have hmean : ∀ m : ℤ, ∫⁻ ω, diffNorm (rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω)) ∂P ≤
      ENNReal.ofReal M₀ := by
    intro m
    have h1 := lintegral_map (μ := P) measurable_diffNorm
      ((hreb ((3 : ℝ) ^ m)).comp (hZ (m + n)).measurable)
    have h2 := lintegral_map (μ := P) measurable_diffNorm (hZ n).measurable
    have h3 : P.map (fun ω => rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω)) = P.map (Z n) :=
      map_rebase_long hμ hW m n y (hZ (m + n)) (hZ n)
    rw [show (rebase γ y ((3 : ℝ) ^ m)) ∘ Z (m + n) =
      fun ω => rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω) from rfl, h3, h2] at h1
    rw [← h1]
    have hn₁ : -(((-n).toNat : ℕ) : ℤ) ≤ n := by omega
    obtain ⟨hsm, hbd⟩ := hC γ hγb Ω P W hW n (Z n) hn₁ (hZ n)
    obtain ⟨K, hKm, hKae, hKint⟩ := hbd 0
    have hpt : ∀ᵐ ω ∂P, diffNorm (Z n ω) ≤ 2 * ‖K ω‖ₑ ^ 1 := by
      filter_upwards [hsm, hKae] with ω hs hk
      have hg : ContDiff ℝ 2 fun z => Z n ω z - Z n ω 0 := hs.sub contDiff_const
      have hsub : Metric.closedBall (0 : Plane) (3 / 2) ⊆ Metric.closedBall 0 2 :=
        Metric.closedBall_subset_closedBall (by norm_num)
      refine (diffNorm_le_of_deriv (c := Z n ω 0) (fun z => (sub_add_cancel _ _).symm) hg
        (K₁ := K ω) (K₂ := K ω) (fun z hz => hk 1 (by norm_num) z (hsub hz))
        (fun z hz => hk 2 le_rfl z (hsub hz))).trans ?_
      rw [pow_one, ← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (Real.ofReal_le_enorm _) _
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, hM₀, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
    refine mul_le_mul_right (hKint.trans (ENNReal.ofReal_le_ofReal ?_)) _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- the functionals
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ → (↥(radiusIndex N) → C(Plane, ℝ)) → ℝ, ∀ m (hm : m ∈ radiusIndex N) f,
      Φ m f = (diffNorm (rebase γ y ((3 : ℝ) ^ m) (f ⟨m, hm⟩))).toReal :=
    ⟨fun m f => if h : m ∈ radiusIndex N then
      (diffNorm (rebase γ y ((3 : ℝ) ^ m) (f ⟨m, h⟩))).toReal else 0, fun m hm f => dite_eq_left hm⟩
  refine hMR μ Ω P W hW ↥(radiusIndex N)
    (fun i => partKernel (shells (Ioi ((i : ℤ) + n))) (streamKernel γ φ))
    (fun i => Z ((i : ℤ) + n)) (fun i => hZ _) N hN Φ A₁ hA₁0 (fun m hm => ?_) (fun h => ?_) _ ?_
  · have e : Φ m = fun f => (diffNorm (rebase γ y ((3 : ℝ) ^ m) (f ⟨m, hm⟩))).toReal :=
      funext (hΦ m hm)
    rw [e]
    refine ⟨?_, fun f => ENNReal.toReal_nonneg, ?_⟩
    · exact ((measurable_diffNorm.comp (hreb _)).comp (measurable_pi_apply
        (X := fun _ : ↥(radiusIndex N) => C(Plane, ℝ)) ⟨m, hm⟩)).ennreal_toReal
    · refine (lintegral_mono fun ω => ?_).trans ((hmean m).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      exact ENNReal.ofReal_toReal_le
  · have key := fun i : ↥(radiusIndex N) =>
      exists_shift_smooth hγ hCs hshell hn y (m := (i : ℤ)) (hZ ((i : ℤ) + n)) h
    choose G hG hGb using key
    refine ⟨G, hG, .of_forall fun ω m hm => ?_⟩
    have hS0 : 0 ≤ ∑' j : ℤ, shellNorm h j * weight (1 - γ) (j - m) := tsum_nonneg fun j =>
      mul_nonneg (shellNorm_nonneg h j) (weight_pos _ _).le
    rw [hΦ m hm, hΦ m hm]
    have e : rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω + G ⟨m, hm⟩) =
        rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω) + rebase γ y ((3 : ℝ) ^ m) (G ⟨m, hm⟩) := by
      ext x
      change _ * ((Z (m + n) ω _ + G ⟨m, hm⟩ _) - (Z (m + n) ω _ + G ⟨m, hm⟩ _)) =
        _ * (Z (m + n) ω _ - Z (m + n) ω _) + _ * (G ⟨m, hm⟩ _ - G ⟨m, hm⟩ _)
      ring
    change |(diffNorm (rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω + G ⟨m, hm⟩))).toReal -
      (diffNorm (rebase γ y ((3 : ℝ) ^ m) (Z (m + n) ω))).toReal| ≤ _
    have hlm : 0 < ((3 : ℝ) ^ n) ^ (-3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [e]
    refine (abs_diffNorm_sub_le _ _ (mul_nonneg (by positivity) hS0) (hGb ⟨m, hm⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hS0
  · -- where the property fails
    have hsmooth : ∀ j : ℤ, ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (Z j ω) := by
      intro j
      refine ae_all_iff.2 fun k => ?_
      obtain ⟨_, hk⟩ := LongShells.proof φ μ hφ hμ b hb0 k 1 (-j).toNat 1
      exact (hk γ hγb Ω P W hW j (Z j) (by omega) (hZ j)).1
    have hsplit : ∀ j : ℤ, ∀ᵐ ω ∂P, ∀ x, ψ ω x - ψ ω 0 = (Ψ j ω x - Ψ j ω 0) + Z j ω x := by
      intro j
      have h1 := field_sub_const hW hY.stream 0
      have h2 := field_sub_const hW (hΨ j) 0
      have h3 := field_add hW h1 h2 (hZ j) fun x q => by
        have e : tildeKernel γ φ x q - tildeKernel γ φ 0 q = streamKernel γ φ x q := by
          unfold tildeKernel streamKernel
          ring
        rw [e]
        simp only [partKernel]
        by_cases hq : q ∈ shells (Iic j)
        · have hq' : q ∉ shells (Ioi j) := fun c => (show j < q.1 from c).not_ge hq
          rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_notMem hq', add_zero,
            streamKernel]
        · have hq' : q ∈ shells (Ioi j) := show j < q.1 from not_le.1 hq
          rw [indicator_of_notMem hq, indicator_of_notMem hq, indicator_of_mem hq', sub_self,
            zero_add]
      filter_upwards [h3] with ω h x
      exact h x
    have hloc : ∀ m : ℤ, ∀ᵐ ω ∂P, ∀ x ∈ Metric.closedBall y ((2 - ρ₀ / 2) * (3 : ℝ) ^ m),
        Ψ (m + n) ω x = Y y ((3 : ℝ) ^ m) ω x := by
      intro m
      set R : ℝ := (3 : ℝ) ^ m with hR
      have hR0 : 0 < R := by positivity
      set D : Set NoisePoint := {q | physicalPoint q ∈ Metric.ball y ((2 - ρ₀ / 4) * R)} with hD
      have h3n : (3 : ℝ) ^ (m + n) = (3 : ℝ) ^ n * R := by
        rw [add_comm, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      have eY : replacedNoise ((3 : ℝ) ^ n) ρ₀ y R = shells (Iic (m + n)) ∩ D := by
        ext q
        simp only [replacedNoise, shells, mem_ofPred_eq, mem_inter_iff, mem_Iic, hD]
        refine and_congr_left fun _ => ?_
        rw [← h3n, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)]
      have hpart := hY.part y R
      rw [eY] at hpart
      refine (ShellRestriction.proof φ μ hμ γ A₀ hsupp Ω P W hW (Iic (m + n)) D (Ψ (m + n)) _
        (hΨ _) hpart).1 _ fun p hp ⟨x, hx, hxp⟩ => ?_
      have h1 : A₀ * (3 : ℝ) ^ p.1 ≤ ρ₀ / 8 * R := by
        have h2 : (3 : ℝ) ^ p.1 ≤ (3 : ℝ) ^ n * R := by
          rw [← h3n]; exact zpow_le_zpow_right₀ (by norm_num) hp
        refine (mul_le_mul_of_nonneg_left h2 hA₀.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hA hR0.le
      change dist (physicalPoint p) y < (2 - ρ₀ / 4) * R
      rw [Metric.mem_closedBall] at hx
      rw [← dist_eq_norm, dist_comm] at hxp
      have h4 := dist_triangle (physicalPoint p) x y
      have h5 : 0 < ρ₀ * R := mul_pos hρ.1 hR0
      linarith
    have h1 : ∀ᵐ ω ∂P, ∀ m ∈ radiusIndex N, (∀ k : ℕ, ContDiff ℝ k (Z (m + n) ω)) ∧
        (∀ x, ψ ω x - ψ ω 0 = (Ψ (m + n) ω x - Ψ (m + n) ω 0) + Z (m + n) ω x) ∧
        ∀ x ∈ Metric.closedBall y ((2 - ρ₀ / 2) * (3 : ℝ) ^ m),
          Ψ (m + n) ω x = Y y ((3 : ℝ) ^ m) ω x := by
      refine (ae_ball_iff (radiusIndex N).countable_toSet).2 fun m _ => ?_
      filter_upwards [hsmooth (m + n), hsplit (m + n), hloc m] with ω a b c
      exact ⟨a, b, c⟩
    filter_upwards [h1] with ω hω m hm hbad
    obtain ⟨hs, hsp, hlc⟩ := hω m hm
    rw [hΦ m hm]
    by_contra hle
    rw [not_lt] at hle
    refine hbad ?_
    set R : ℝ := (3 : ℝ) ^ m with hR
    have hR0 : 0 < R := by positivity
    set f : C(Plane, ℝ) := rebase γ y R (Z (m + n) ω) with hf
    set c : ℝ := -(R ^ (-γ) * Ψ (m + n) ω y) with hc
    have hfs : ∀ k : ℕ, ContDiff ℝ k f := by
      intro k
      change ContDiff ℝ k fun x => R ^ (-γ) * (Z (m + n) ω (y + R • x) - Z (m + n) ω y)
      exact contDiff_const.mul
        (((hs k).comp (contDiff_const.add (contDiff_id.const_smul R))).sub contDiff_const)
    have hmem : ∀ x ∈ Metric.ball (0 : Plane) (3 / 2),
        y + R • x ∈ Metric.closedBall y ((2 - ρ₀ / 2) * R) := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR0.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [hρ.2]) hR0.le
    have hy : y ∈ Metric.closedBall y ((2 - ρ₀ / 2) * R) :=
      Metric.mem_closedBall_self (mul_nonneg (by linarith [hρ.2]) hR0.le)
    have heq : EqOn (⇑(rebase γ y R (ψ ω) - zoom γ y R (Y y R ω))) (fun x => f x + c)
        (Metric.ball 0 (3 / 2)) := by
      intro x hx
      change R ^ (-γ) * (ψ ω (y + R • x) - ψ ω y) - R ^ (-γ) * Y y R ω (y + R • x) =
        R ^ (-γ) * (Z (m + n) ω (y + R • x) - Z (m + n) ω y) + c
      rw [← hlc _ (hmem x hx), hc]
      linear_combination R ^ (-γ) * hsp (y + R • x) - R ^ (-γ) * hsp y
    have hsub : Metric.closedBall (0 : Plane) 1 ⊆ Metric.ball 0 (3 / 2) :=
      Metric.closedBall_subset_ball (by norm_num)
    have htop : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_infty.2 hfs
    refine ⟨⟨_, Metric.isOpen_ball, hsub,
      (htop.add contDiff_const).contDiffOn.congr heq⟩, fun x hx => ?_⟩
    have hev : ⇑(rebase γ y R (ψ ω) - zoom γ y R (Y y R ω)) =ᶠ[nhds x] fun z => f z + c :=
      heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hsub hx))
    have hd : ∀ i : ℕ, i ≠ 0 →
        iteratedFDeriv ℝ i (⇑(rebase γ y R (ψ ω)) - ⇑(zoom γ y R (Y y R ω))) x =
          iteratedFDeriv ℝ i f x := by
      intro i hi
      rw [← ContinuousMap.coe_sub, (hev.iteratedFDeriv ℝ i).eq_of_nhds,
        show (fun z => f z + c) = (⇑f) + fun _ => c from rfl,
        iteratedFDeriv_add_apply (hfs i).contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne hi, Pi.zero_apply, add_zero]
    rw [hd 1 one_ne_zero, hd 2 two_ne_zero]
    exact (norm_fderiv_add_le_diffNorm (hfs 2) hx).trans (hle.trans (le_max_right _ _))

end PlanarASD
