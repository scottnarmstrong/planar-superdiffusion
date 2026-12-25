module

public import PlanarASD.Proofs.PDE.Spaces.Test

/-! `H¹` and `H¹₀` of an open set of the plane: congruence, linear combinations, test functions, and
closedness under limits in `L²` (used in the other files of this folder). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

/-- `L²` convergence gives convergence of the integrals against a fixed function of `L²`. -/
theorem tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {f₀ g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  have key : ∀ (k : α → ℝ) (hk : MemLp k 2 μ),
      ⟪hg.toLp g, hk.toLp k⟫ = ∫ x, k x * g x ∂μ := fun k hk => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g)) h1
  simpa only [key _ (hf _), key _ hf₀] using h2

/-- A sum of two sequences that tend to zero in `Lᵖ` tends to zero in `Lᵖ`. -/
theorem tendsto_eLpNorm_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : ℕ → α → E}
    (h1 : Tendsto (fun n => eLpNorm (f n) q μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n + g n) q μ) atTop (𝓝 0) := by
  have h := h1.add h2
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_add_le hq

/-- Multiplication by a fixed constant keeps a sequence that tends to zero in `Lᵖ`. -/
theorem tendsto_eLpNorm_const_smul {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {q : ℝ≥0∞} (c : ℝ) {f : ℕ → α → E}
    (h : Tendsto (fun n => eLpNorm (f n) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (c • f n) q μ) atTop (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h (Or.inr (enorm_ne_top))
  rw [mul_zero] at h'
  exact h'.congr fun n => (eLpNorm_const_smul c (f n) q μ).symm

/-- The square of the norm in `L²`. -/
theorem norm_toLp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end Spaces

open Spaces

namespace IsH1

variable {U : Set Plane} {u v : Plane → ℝ} {p q : Plane → Plane}

theorem congr_ae {u' : Plane → ℝ} {p' : Plane → Plane} (h : IsH1 U u p)
    (hu : u =ᵐ[volume.restrict U] u') (hp : p =ᵐ[volume.restrict U] p') : IsH1 U u' p' where
  memLp := h.memLp.ae_eq hu
  gradMemLp := h.gradMemLp.ae_eq hp
  weakGrad φ hφ i := by
    have e1 : ∫ x in U, u' x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (hu.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in U, p' x i * φ x = ∫ x in U, p x i * φ x :=
      integral_congr_ae (hp.mono fun x hx => by simp only [hx])
    rw [e1, e2, h.weakGrad φ hφ i]

theorem zero : IsH1 U 0 0 where
  memLp := MemLp.zero
  gradMemLp := MemLp.zero
  weakGrad φ _ i := by simp

/-- A constant is in `H¹` of a set of finite measure. -/
theorem const [IsFiniteMeasure (volume.restrict U)] (c : ℝ) : IsH1 U (fun _ => c) 0 where
  memLp := memLp_const c
  gradMemLp := MemLp.zero
  weakGrad φ hφ i := by
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.fderiv_eq_zero_of_notMem hx]; rfl]
    simp [hφ.integral_fderiv_apply]

theorem add (h : IsH1 U u p) (h' : IsH1 U v q) : IsH1 U (u + v) (p + q) where
  memLp := h.memLp.add h'.memLp
  gradMemLp := h.gradMemLp.add h'.gradMemLp
  weakGrad φ hφ i := by
    have a : ∀ {f : Plane → ℝ}, MemLp f 2 (volume.restrict U) →
        Integrable (fun x => f x * fderiv ℝ φ x (EuclideanSpace.single i 1))
          (volume.restrict U) :=
      fun hf => hf.integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
    have b : ∀ {f : Plane → Plane}, MemLp f 2 (volume.restrict U) →
        Integrable (fun x => f x i * φ x) (volume.restrict U) :=
      fun hf => (memLp_apply hf i).integrable_mul (hφ.memLp 2 _)
    simp only [Pi.add_apply, PiLp.add_apply, add_mul]
    rw [integral_add (a h.memLp) (a h'.memLp), integral_add (b h.gradMemLp) (b h'.gradMemLp),
      h.weakGrad φ hφ i, h'.weakGrad φ hφ i, neg_add]

theorem const_smul (h : IsH1 U u p) (c : ℝ) : IsH1 U (c • u) (c • p) where
  memLp := h.memLp.const_smul c
  gradMemLp := h.gradMemLp.const_smul c
  weakGrad φ hφ i := by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul, h.weakGrad φ hφ i, mul_neg]

theorem neg (h : IsH1 U u p) : IsH1 U (-u) (-p) := by
  simpa using h.const_smul (-1)

theorem sub (h : IsH1 U u p) (h' : IsH1 U v q) : IsH1 U (u - v) (p - q) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- `H¹` is closed under convergence in `L²` of the functions and of the gradients. -/
theorem of_tendsto {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane}
    (h : ∀ n, IsH1 U (un n) (pn n)) (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U))
    (h1 : Tendsto (fun n => eLpNorm (fun x => un n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => pn n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    IsH1 U u p where
  memLp := hu
  gradMemLp := hp
  weakGrad φ hφ i := by
    have a := tendsto_integral_mul (g := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
      (fun n => (h n).memLp) hu (hφ.memLp_fderiv_apply _ 2 _) h1
    have h3 : Tendsto (fun n => eLpNorm (fun x => pn n x i - p x i) 2 (volume.restrict U))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => eLpNorm_apply_le ((h n).gradMemLp.sub hp).aestronglyMeasurable i
    have b := tendsto_integral_mul (g := φ) (fun n => memLp_apply (h n).gradMemLp i)
      (memLp_apply hp i) (hφ.memLp 2 _) h3
    refine tendsto_nhds_unique a (b.neg.congr fun n => ?_)
    exact ((h n).weakGrad φ hφ i).symm

end IsH1

/-- A test function belongs to `H¹`, with its gradient. -/
theorem IsTest.isH1 {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) (V : Set Plane)
    (hV : U ⊆ V) : IsH1 V φ (∇ φ) where
  memLp := hφ.memLp 2 _
  gradMemLp := hφ.memLp_gradient 2 _
  weakGrad ψ hψ i := by
    have hφV : IsTest V φ := hφ.mono hV
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφV.eq_zero_of_notMem hx, zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ.eq_zero_of_notMem hx, mul_zero]]
    simp only [gradient_apply]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
      (f := φ) (g := ψ) (v := EuclideanSpace.single i 1) ?_ ?_ ?_
      (fun x _ => hφ.differentiable x) (fun x _ => hψ.differentiable x)
    · exact (hφ.memLp_fderiv_apply _ 2 _).integrable_mul (hψ.memLp 2 _)
    · exact (hφ.memLp 2 _).integrable_mul (hψ.memLp_fderiv_apply _ 2 _)
    · exact (hφ.memLp 2 _).integrable_mul (hψ.memLp 2 _)

namespace IsH10

variable {U : Set Plane} {u v : Plane → ℝ} {p q : Plane → Plane}

/-- A limit in `H¹(U)` of test functions belongs to `H¹₀(U)`. -/
theorem of_tendsto_test {φ : ℕ → Plane → ℝ} (hφ : ∀ n, IsTest U (φ n))
    (hu : MemLp u 2 (volume.restrict U)) (hp : MemLp p 2 (volume.restrict U))
    (h1 : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop
      (𝓝 0)) : IsH10 U u p :=
  ⟨IsH1.of_tendsto (fun n => (hφ n).isH1 U Subset.rfl) hu hp h1 h2, φ, hφ, h1, h2⟩

theorem congr_ae {u' : Plane → ℝ} {p' : Plane → Plane} (h : IsH10 U u p)
    (hu : u =ᵐ[volume.restrict U] u') (hp : p =ᵐ[volume.restrict U] p') : IsH10 U u' p' := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  refine of_tendsto_test hφ (h.memLp.ae_eq hu) (h.gradMemLp.ae_eq hp) ?_ ?_
  · refine h1.congr fun n => eLpNorm_congr_ae (hu.mono fun x hx => ?_)
    simp only [hx]
  · refine h2.congr fun n => eLpNorm_congr_ae (hp.mono fun x hx => ?_)
    simp only [hx]

theorem zero : IsH10 U 0 0 := by
  refine of_tendsto_test (φ := fun _ => 0) (fun _ => IsTest.zero) MemLp.zero MemLp.zero ?_ ?_
  · simp
  · have : ∇ (0 : Plane → ℝ) = 0 := by
      ext1 x; simp [gradient]
    simp [this]

theorem add (h : IsH10 U u p) (h' : IsH10 U v q) : IsH10 U (u + v) (p + q) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  obtain ⟨ψ, hψ, k1, k2⟩ := h'.approx
  refine of_tendsto_test (fun n => (hφ n).add (hψ n)) (h.memLp.add h'.memLp)
    (h.gradMemLp.add h'.gradMemLp) ?_ ?_
  · refine (tendsto_eLpNorm_add one_le_two h1 k1).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  · refine (tendsto_eLpNorm_add one_le_two h2 k2).congr fun n => ?_
    congr 1
    funext x
    have : ∇ (φ n + ψ n) x = ∇ (φ n) x + ∇ (ψ n) x := by
      simp only [gradient, fderiv_add ((hφ n).differentiable x) ((hψ n).differentiable x), map_add]
    simp only [Pi.add_apply, this]
    abel

theorem const_smul (h : IsH10 U u p) (c : ℝ) : IsH10 U (c • u) (c • p) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  refine of_tendsto_test (fun n => (hφ n).const_mul c) (h.memLp.const_smul c)
    (h.gradMemLp.const_smul c) ?_ ?_
  · refine (tendsto_eLpNorm_const_smul c h1).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine (tendsto_eLpNorm_const_smul c h2).congr fun n => ?_
    congr 1
    funext x
    have : ∇ (fun y => c * φ n y) x = c • ∇ (φ n) x := by
      simp only [gradient, fderiv_const_mul ((hφ n).differentiable x), map_smul]
    simp only [Pi.smul_apply, this, smul_sub]

theorem neg (h : IsH10 U u p) : IsH10 U (-u) (-p) := by
  simpa using h.const_smul (-1)

theorem sub (h : IsH10 U u p) (h' : IsH10 U v q) : IsH10 U (u - v) (p - q) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- `H¹₀` is closed under convergence in `L²` of the functions and of the gradients. -/
theorem of_tendsto {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane}
    (h : ∀ n, IsH10 U (un n) (pn n)) (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U))
    (h1 : Tendsto (fun n => eLpNorm (fun x => un n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => pn n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    IsH10 U u p := by
  have H : ∀ n : ℕ, ∃ φ : Plane → ℝ, IsTest U φ ∧
      eLpNorm (fun x => φ x - un n x) 2 (volume.restrict U) < (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (fun x => ∇ φ x - pn n x) 2 (volume.restrict U) < (n : ℝ≥0∞)⁻¹ := fun n => by
    obtain ⟨φ, hφ, k1, k2⟩ := (h n).approx
    have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := by simp
    obtain ⟨m, m1, m2⟩ := ((k1.eventually_lt_const hpos).and (k2.eventually_lt_const hpos)).exists
    exact ⟨φ m, hφ m, m1, m2⟩
  choose φ hφ k1 k2 using H
  refine of_tendsto_test hφ hu hp ?_ ?_
  · have a : Tendsto (fun n => eLpNorm (fun x => φ n x - un n x) 2 (volume.restrict U)) atTop
        (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun n => (k1 n).le
    refine (tendsto_eLpNorm_add one_le_two a h1).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  · have a : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - pn n x) 2 (volume.restrict U)) atTop
        (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun n => (k2 n).le
    refine (tendsto_eLpNorm_add one_le_two a h2).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply]
    abel

end IsH10

/-- A test function belongs to `H¹₀`, with its gradient. -/
theorem IsTest.isH10 {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IsH10 U φ (∇ φ) :=
  IsH10.of_tendsto_test (φ := fun _ => φ) (fun _ => hφ) (hφ.memLp 2 _) (hφ.memLp_gradient 2 _)
    (by simp) (by simp)

end PlanarASD
