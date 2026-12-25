module

public import PlanarASD.Proofs.Process.Square.Operator
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smoothing in time

Tool for `EvolutionSmoothing.Stmt` (§12.1): the generator of the semigroup,
and `‖𝓛_ν 𝖳_t f‖ ≤ (1 + M/ν) t⁻¹ ‖f‖`, by the energy method. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace NNReal

namespace PlanarASD.SquareSemi

variable {U : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M)

/-- The shift `1`, with which the domain of the generator is described. -/
@[expose] def one' : PositiveShift := ⟨1, mem_Ioi.2 one_pos⟩

/-- `R = R_1`. -/
noncomputable abbrev R : HU U →L[ℝ] HU U := res h one'

/-- `∇R_1`. -/
noncomputable abbrev Γ : HU U →L[ℝ] KU U := grad h one'

/-- The orbit `s ↦ 𝖳_s f`. -/
@[expose] noncomputable def orbit (f : HU U) (s : ℝ) : HU U := semigroup h s.toNNReal f

theorem continuous_orbit (f : HU U) : Continuous (orbit h f) :=
  ((semigroup h).continuous f).comp continuous_real_toNNReal

theorem orbit_zero (f : HU U) : orbit h f 0 = f := by
  simp [orbit]

theorem norm_orbit_le (f : HU U) (s : ℝ) : ‖orbit h f s‖ ≤ ‖f‖ :=
  (semigroup h).norm_apply_le _ _

theorem orbit_sub (f g : HU U) (s : ℝ) : orbit h (f - g) s = orbit h f s - orbit h g s :=
  map_sub _ _ _

theorem orbit_R (g : HU U) (s : ℝ) : orbit h (R h g) s = R h (orbit h g s) := by
  have := (semigroup h).operator_resolvent one' s.toNNReal g
  rwa [resolvent_semigroup] at this

theorem orbit_orbit (f : HU U) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    orbit h (orbit h f s) t = orbit h f (t + s) := by
  rw [orbit, orbit, orbit, Real.toNNReal_add ht hs, (semigroup h).add_apply]

/-- `∂_s 𝖳_s R g = 𝖳_s (R g - g)`. -/
theorem hasDerivAt_orbit_R (g : HU U) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (orbit h (R h g)) (orbit h (R h g - g) s) s := by
  have hm : R h g ∈ (semigroup h).generatorDomain :=
    (family h).operator_mem_generatorDomain one' g
  have e : (semigroup h).generator ⟨R h g, hm⟩ = R h g - g := by
    have := (family h).generator_operator_apply one' g
    change (semigroup h).generator ⟨R h g, hm⟩ = (1 : ℝ) • R h g - g at this
    rwa [one_smul] at this
  have d := (semigroup h).hasDerivAt_operator_toNNReal ⟨R h g, hm⟩ hs
  rw [e] at d
  exact d

theorem hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {f' : E} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x => ‖f x‖ ^ 2) (2 * ⟪f s, f'⟫) s :=
  hf.norm_sq

theorem R_eqn (g : HU U) {y : HU U × KU U} (hy : y ∈ V U) :
    ⟪R h g, y.1⟫ + form ν h.stream (Γ h g) y.2 = ⟪g, y.1⟫ := by
  have := res_eqn h one' g hy
  change (1 : ℝ) * _ + _ = _ at this
  rwa [one_mul] at this

/-- The form of `R g` against `H¹₀(U)` is `-⟪𝓛_ν R g, ·⟫`. -/
theorem form_grad (g : HU U) {y : HU U × KU U} (hy : y ∈ V U) :
    form ν h.stream (Γ h g) y.2 = -⟪R h g - g, y.1⟫ := by
  rw [inner_sub_left, ← R_eqn h g hy]
  ring

theorem inner_gen (g : HU U) : ⟪R h g - g, R h g⟫ = -(ν * ‖Γ h g‖ ^ 2) := by
  have := form_grad h g (res_mem h one' g)
  change form ν h.stream (Γ h g) (Γ h g) = -⟪R h g - g, R h g⟫ at this
  rw [form_self] at this
  linarith

/-- The energy method, for `f = R²k`. -/
theorem smoothing_core (k : HU U) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * ‖orbit h (R h (R h k)) t - orbit h (R h k) t‖ ^ 2 ≤
      (1 / 2 + M ^ 2 / (4 * ν ^ 2)) * ‖R h (R h k)‖ ^ 2 := by
  have hν := h.pos
  set c : ℝ := 1 / 2 + M ^ 2 / (4 * ν ^ 2) with hc
  set y : HU U := R h k - k with hy
  set w : ℝ → HU U := orbit h (R h k) with hw
  set w₁ : ℝ → HU U := orbit h y with hw1
  have hv : ∀ s, orbit h (R h (R h k)) s - orbit h (R h k) s = R h (w₁ s) := fun s => by
    rw [← orbit_sub, ← map_sub, orbit_R]
  have hRw : ∀ s, orbit h (R h (R h k)) s = R h (w s) := fun s => orbit_R h _ s
  have hRw1 : ∀ s, R h (w s) - w s = R h (w₁ s) := fun s => by
    rw [← hv, hRw]
  set G : ℝ → ℝ := fun s => s ^ 2 * ‖R h (w₁ s)‖ ^ 2 + ν * s * ‖Γ h (w s)‖ ^ 2 +
    c * ‖R h (w s)‖ ^ 2 with hG
  have hcw : Continuous w := continuous_orbit h _
  have hcw1 : Continuous w₁ := continuous_orbit h _
  have hcont : Continuous G := by
    have a := (R h).continuous.comp hcw1
    have b := (Γ h).continuous.comp hcw
    have d := (R h).continuous.comp hcw
    exact (((continuous_id.pow 2).mul (a.norm.pow 2)).add
      ((continuous_const.mul continuous_id).mul (b.norm.pow 2))).add
      (continuous_const.mul (d.norm.pow 2))
  have hderiv : ∀ s, 0 < s → ∃ G', HasDerivAt G G' s ∧ G' ≤ 0 := by
    intro s hs
    have dw : HasDerivAt w (w₁ s) s := hasDerivAt_orbit_R h k hs
    have dv : HasDerivAt (fun x => R h (w₁ x)) (R h (w₁ s) - w₁ s) s := by
      have d := hasDerivAt_orbit_R h y hs
      have e : orbit h (R h y) = fun x => R h (w₁ x) := funext fun x => orbit_R h y x
      rw [e, orbit_sub, orbit_R] at d
      exact d
    have dgu : HasDerivAt (fun x => Γ h (w x)) (Γ h (w₁ s)) s :=
      (Γ h).hasFDerivAt.comp_hasDerivAt s dw
    have du : HasDerivAt (fun x => R h (w x)) (R h (w₁ s)) s :=
      (R h).hasFDerivAt.comp_hasDerivAt s dw
    have d1 := (hasDerivAt_pow 2 s).mul (hasDerivAt_norm_sq dv)
    have d2 := ((hasDerivAt_id s).const_mul ν).mul (hasDerivAt_norm_sq dgu)
    have d3 := (hasDerivAt_norm_sq du).const_mul c
    refine ⟨_, (d1.add d2).add d3, ?_⟩
    have e1 : ⟪R h (w₁ s), R h (w₁ s) - w₁ s⟫ = -(ν * ‖Γ h (w₁ s)‖ ^ 2) := by
      rw [real_inner_comm, inner_gen]
    have e2 : ⟪R h (w s), R h (w₁ s)⟫ = -(ν * ‖Γ h (w s)‖ ^ 2) := by
      rw [← hRw1, real_inner_comm, inner_gen]
    have e3 : ‖R h (w₁ s)‖ ^ 2 =
        -(ν * ⟪Γ h (w s), Γ h (w₁ s)⟫ + ⟪skew h.stream (Γ h (w s)), Γ h (w₁ s)⟫) := by
      have := form_grad h (w s) (res_mem h one' (w₁ s))
      change form ν h.stream (Γ h (w s)) (Γ h (w₁ s)) = -⟪R h (w s) - w s, R h (w₁ s)⟫ at this
      rw [hRw1, real_inner_self_eq_norm_sq, form] at this
      linarith
    have e4 : |⟪skew h.stream (Γ h (w s)), Γ h (w₁ s)⟫| ≤
        M * ‖Γ h (w s)‖ * ‖Γ h (w₁ s)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_skew_le _ _) (norm_nonneg _))
    rw [e1, e2]
    set a := ‖Γ h (w s)‖
    set b := ‖Γ h (w₁ s)‖
    set q := ⟪Γ h (w s), Γ h (w₁ s)⟫
    set r := ⟪skew h.stream (Γ h (w s)), Γ h (w₁ s)⟫
    have e5 : -(2 * s * r) ≤ 2 * ν * s ^ 2 * b ^ 2 + M ^ 2 / (2 * ν) * a ^ 2 := by
      have i1 : -(2 * s * r) ≤ 2 * s * (M * a * b) := by
        have := (neg_le_abs r).trans e4
        nlinarith
      have i2 : 2 * s * (M * a * b) ≤ 2 * ν * s ^ 2 * b ^ 2 + M ^ 2 / (2 * ν) * a ^ 2 := by
        have key : 2 * ν * s ^ 2 * b ^ 2 + M ^ 2 / (2 * ν) * a ^ 2 - 2 * s * (M * a * b) =
            (2 * ν * s * b - M * a) ^ 2 / (2 * ν) := by field_simp; ring
        have : 0 ≤ (2 * ν * s * b - M * a) ^ 2 / (2 * ν) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      exact i1.trans i2
    have e6 : M ^ 2 / (2 * ν) * a ^ 2 + ν * a ^ 2 = 2 * c * ν * a ^ 2 := by
      rw [hc]; field_simp; ring
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    rw [e3]
    nlinarith [e5, e6]
  have hanti : AntitoneOn G (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont.continuousOn (fun s hs => ?_)
      fun s hs => ?_
    · rw [interior_Icc] at hs
      obtain ⟨G', d, -⟩ := hderiv s hs.1
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      obtain ⟨G', d, hG'⟩ := hderiv s hs.1
      rw [d.deriv]
      exact hG'
  have hle := hanti (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
  have h0 : G 0 = c * ‖R h (R h k)‖ ^ 2 := by
    simp [hG, hw, orbit_zero]
  rw [hv, ← h0]
  refine le_trans ?_ hle
  have a : 0 ≤ ν * t * ‖Γ h (w t)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hν.le ht.le) (sq_nonneg _)
  have b : 0 ≤ c * ‖R h (w t)‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  change t ^ 2 * ‖R h (w₁ t)‖ ^ 2 ≤ _
  simp only [hG]
  linarith

theorem smoothing_dense (k : HU U) {t : ℝ} (ht : 0 < t) :
    ‖orbit h (R h (R h k)) t - orbit h (R h k) t‖ ≤ (1 + M / ν) / t * ‖R h (R h k)‖ := by
  have hν := h.pos
  have hM := h.stream.nonneg
  have h1 := smoothing_core h k ht
  have h2 : (1 / 2 + M ^ 2 / (4 * ν ^ 2)) ≤ (1 + M / ν) ^ 2 := by
    have e : (1 + M / ν) ^ 2 - (1 / 2 + M ^ 2 / (4 * ν ^ 2)) =
        1 / 2 + 2 * (M / ν) + 3 / 4 * (M / ν) ^ 2 := by field_simp; ring
    have : 0 ≤ M / ν := div_nonneg hM hν.le
    nlinarith
  have h3 : (t * ‖orbit h (R h (R h k)) t - orbit h (R h k) t‖) ^ 2 ≤
      ((1 + M / ν) * ‖R h (R h k)‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have h4 := (sq_le_sq₀ (by positivity) (by positivity)).1 h3
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  exact h4

/-- Smoothing in time in `L²(U)`: for `t > 0`, `𝖳_t f = R g` with
`‖𝖳_t f - g‖ ≤ (1 + M/ν) t⁻¹ ‖f‖`. -/
theorem smoothing (f : HU U) {t : ℝ} (ht : 0 < t) :
    ∃ g : HU U, R h g = orbit h f t ∧ ‖orbit h f t - g‖ ≤ (1 + M / ν) / t * ‖f‖ := by
  have hν := h.pos
  have hM := h.stream.nonneg
  set K : ℝ := (1 + M / ν) / t with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hd : DenseRange fun k : HU U => R h (R h k) :=
    (denseRange_res h one').comp (denseRange_res h one') (R h).continuous
  obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.1 (hd f)
  choose k hk using hF
  have hFk : F = fun n => R h (R h (k n)) := funext fun n => (hk n).symm
  rw [hFk] at hlim
  set g : ℕ → HU U := fun n => orbit h (R h (k n)) t with hg
  have hbound : ∀ n m, ‖g n - g m‖ ≤ (K + 1) * ‖R h (R h (k n)) - R h (R h (k m))‖ := by
    intro n m
    have a := smoothing_dense h (k n - k m) ht
    simp only [map_sub, orbit_sub] at a
    have b : ‖orbit h (R h (R h (k n))) t - orbit h (R h (R h (k m))) t‖ ≤
        ‖R h (R h (k n)) - R h (R h (k m))‖ := by
      rw [← orbit_sub]; exact norm_orbit_le _ _ _
    have d := norm_le_norm_sub_add (g n - g m)
      (orbit h (R h (R h (k n))) t - orbit h (R h (R h (k m))) t)
    rw [norm_sub_rev (g n - g m)] at d
    simp only [hg] at d ⊢
    linarith [show (K + 1) * ‖R h (R h (k n)) - R h (R h (k m))‖ =
      K * ‖R h (R h (k n)) - R h (R h (k m))‖ + ‖R h (R h (k n)) - R h (R h (k m))‖ by ring]
  have hcau : CauchySeq g := by
    have hFc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hFc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hFc (ε / (K + 1)) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have a := hN n hn m hm
    rw [dist_eq_norm] at a ⊢
    calc ‖g n - g m‖ ≤ (K + 1) * ‖R h (R h (k n)) - R h (R h (k m))‖ := hbound n m
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left a (by positivity)
      _ = ε := by field_simp
  obtain ⟨g₀, hg0⟩ := cauchySeq_tendsto_of_complete hcau
  have horb : Tendsto (fun n => orbit h (R h (R h (k n))) t) atTop (𝓝 (orbit h f t)) :=
    ((semigroup h t.toNNReal).continuous.tendsto f).comp hlim
  refine ⟨g₀, ?_, ?_⟩
  · refine tendsto_nhds_unique (((R h).continuous.tendsto g₀).comp hg0) (horb.congr fun n => ?_)
    simp only [Function.comp, hg, orbit_R]
  · exact le_of_tendsto_of_tendsto' (horb.sub hg0).norm (hlim.norm.const_mul K) fun n =>
      smoothing_dense h (k n) ht

end PlanarASD.SquareSemi
