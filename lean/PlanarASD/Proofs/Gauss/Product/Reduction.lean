module

public import PlanarASD.Defs.Noise
public import PlanarASD.Proofs.Gauss.Product.Average
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PlanarASD.Proofs.Gauss.Comparison.StdNormal
import PlanarASD.Proofs.Gauss.Isonormal.Combine
import PlanarASD.Proofs.Gauss.Product.Approx
import PlanarASD.Proofs.Gauss.Product.Law
import PlanarASD.Proofs.Gauss.Product.Mollify

/-! # Reduction of Lemma 4.8 to finitely many coordinates

A bounded measurable function of the noise that is
Lipschitz for almost every noise is close in `L¹` to a smooth function of finitely many orthonormal
coordinates, with the same Lipschitz constant. As in the paper, the other coordinates are
integrated out. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace PlanarASD.GaussProduct

/-- Finite powers of measures respect absolute continuity. -/
theorem pi_absolutelyContinuous {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν)
    (n : ℕ) : Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.map_eq
    have e2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
    rw [← e1, ← e2]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ} {n : ℕ} {e : Fin n → H}

/-- Orthonormal coordinates of the noise have the standard normal law. -/
theorem map_coord_eq (hW : IsIsonormal W P) (he : Orthonormal ℝ e) :
    P.map (fun ω i => W (e i) ω) = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  classical
  have h1 := (hW.isGaussianProcess.comp_right e).hasGaussianLaw Finset.univ
  have h2 : HasGaussianLaw (fun ω i => W (e i) ω) P :=
    h1.map (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Finset.univ : Finset (Fin n)) => ℝ)
        ⟨i, Finset.mem_univ i⟩)
  exact Comparison.map_eq_pi_of_diagonal h2 (fun i => hW.integral_eq_zero _) (fun _ => 1)
    fun i j => by rw [hW.integral_mul, orthonormal_iff_ite.1 he]; simp

private theorem norm_sum_smul (he : Orthonormal ℝ e) (y : Fin n → ℝ) :
    ‖∑ i, y i • e i‖ ^ 2 = ∑ i, y i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

/-- The projection to the span of `e`. -/
private noncomputable def proj (e : Fin n → H) : H →L[ℝ] H :=
  ∑ i, (innerSL ℝ (e i)).smulRight (e i)

private theorem proj_apply (g : H) : proj e g = ∑ i, ⟪e i, g⟫_ℝ • e i := by
  simp [proj]

/-- The path with the coordinates `z` in the directions `e` and the noise `ω` in the others. -/
private noncomputable def glue (W : H → Ω → ℝ) (e : Fin n → H) (p : (Fin n → ℝ) × Ω) : H → ℝ :=
  fun g => ∑ i, p.1 i * ⟪e i, g⟫_ℝ + W (g - proj e g) p.2

private theorem glue_measurable (hW : IsIsonormal W P) : Measurable (glue W e) := by
  refine measurable_pi_iff.2 fun g => ?_
  have h1 : Measurable fun p : (Fin n → ℝ) × Ω => ∑ i, p.1 i * ⟪e i, g⟫_ℝ := by fun_prop
  exact h1.add ((hW.measurable _).comp measurable_snd)

private theorem glue_law (hW : IsIsonormal W P) (he : Orthonormal ℝ e) :
    ((P.map fun ω i => W (e i) ω).prod P).map (glue W e) = pathLaw W P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have mz : Measurable fun ω (i : Fin n) => W (e i) ω :=
    measurable_pi_iff.2 fun i => hW.measurable _
  have w1 := isonormal_comp hW (measurePreserving_fst (μ := P) (ν := P))
  have w2 := isonormal_comp hW (measurePreserving_snd (μ := P) (ν := P))
  have ind : IndepFun (fun (ω : Ω × Ω) g => W g ω.1) (fun (ω : Ω × Ω) g => W g ω.2)
      (P.prod P) := indepFun_prod hW.path_measurable hW.path_measurable
  have pp : ∀ g h, ⟪proj e g, proj e h⟫_ℝ = ∑ i, ⟪e i, g⟫_ℝ * ⟪e i, h⟫_ℝ := fun g h => by
    rw [proj_apply, proj_apply, he.inner_sum]; simp
  have p1 : ∀ g h, ⟪proj e g, h⟫_ℝ = ∑ i, ⟪e i, g⟫_ℝ * ⟪e i, h⟫_ℝ := fun g h => by
    rw [proj_apply, sum_inner]; simp [inner_smul_left]
  have p2 : ∀ g h, ⟪g, proj e h⟫_ℝ = ∑ i, ⟪e i, g⟫_ℝ * ⟪e i, h⟫_ℝ := fun g h => by
    rw [real_inner_comm, p1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have w3 := w1.combine w2 ind (proj e) (ContinuousLinearMap.id ℝ H - proj e) fun g h => by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [pp, p1, p2]
    ring
  have w4 : IsIsonormal (fun g (ω : Ω × Ω) => glue W e (fun i => W (e i) ω.1, ω.2) g)
      (P.prod P) := by
    refine isonormal_congr w3 (fun g => ?_) fun g => ?_
    · exact ((measurable_pi_apply g).comp (glue_measurable hW)).comp
        ((mz.comp measurable_fst).prodMk measurable_snd)
    · filter_upwards [sum_ae_eq w1 (fun i => ⟪e i, g⟫_ℝ) e (proj_apply g).symm] with ω hω
      simp only [glue, sub_apply, ContinuousLinearMap.id_apply]
      rw [hω]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [pathLaw_eq hW w4, pathLaw]
  have h1 : (P.map fun ω i => W (e i) ω).prod P =
      (P.prod P).map (Prod.map (fun ω i => W (e i) ω) id) := by
    rw [← Measure.map_prod_map _ _ mz measurable_id, Measure.map_id]
  rw [h1, Measure.map_map (glue_measurable hW) (mz.prodMap measurable_id)]
  rfl

omit [MeasurableSpace Ω] in
private theorem glue_add (y z : Fin n → ℝ) (ω : Ω) :
    glue W e (z + y, ω) = noiseShift (∑ i, y i • e i) (glue W e (z, ω)) := by
  funext g
  have : ⟪g, ∑ i, y i • e i⟫_ℝ = ∑ i, y i * ⟪e i, g⟫_ℝ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, real_inner_comm]
  simp only [glue, noiseShift, this, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem depends {κ : Type*} {S : Finset κ} {K : ℝ} {f : (κ → ℝ) → ℝ}
    {a : κ → (κ → ℝ) → ℝ} (h : Smooth S K f a) {x y : κ → ℝ} (hxy : ∀ k ∈ S, x k = y k) :
    f x = f y := by
  have h1 := h.taylor y (x - y)
  have e1 : ∑ k ∈ S, a k y * (x - y) k = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [hxy k hk]
  have e2 : ∑ k ∈ S, |(x - y) k| = 0 := Finset.sum_eq_zero fun k hk => by simp [hxy k hk]
  rw [e1, e2, add_sub_cancel, sub_zero, zero_pow two_ne_zero, mul_zero] at h1
  linarith [abs_nonpos_iff.1 h1]

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)

/-- The approximation by a cylinder function, without the Lipschitz constant. -/
private theorem exists_cylinder (hW : IsIsonormal W P) {F : (H → ℝ) → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ w, |F w| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset H) (f : (H → ℝ) → ℝ), Measurable f ∧ (∀ w, |f w| ≤ 2 * B + 2) ∧
      (∀ x y : H → ℝ, (∀ k ∈ S, x k = y k) → f x = f y) ∧
      ∫ w, |F w - f w| ∂(pathLaw W P) ≤ ε := by
  have := isProbabilityMeasure_pathLaw hW
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hc : 0 < 2 * (B + 1) := by positivity
  have hle : MeasurableSpace.pi ≤ coordSigma (Set.univ : Set H) :=
    iSup_le fun k => le_iSup₂_of_le k (Set.mem_univ k) le_rfl
  obtain ⟨f, ⟨S, K, a, h1, -⟩, h2, h3⟩ := approx_of_measurable (ν := pathLaw W P)
    (𝒢 := (Set.univ : Set H)) (u := fun w => (F w + B) / (2 * (B + 1)))
    (((hF.add_const B).div_const _).mono hle le_rfl) (fun w => by
      have := abs_le.1 (hB w)
      exact ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by linarith)⟩)
    (ε / (2 * (B + 1))) (by positivity)
  refine ⟨S, fun w => 2 * (B + 1) * f w - B, (h1.meas.const_mul _).sub_const _, fun w => ?_,
    fun x y hxy => by simp only [depends h1 hxy], ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [(h2 w).1, (h2 w).2]
  · have e : ∀ w, |F w - (2 * (B + 1) * f w - B)| =
        2 * (B + 1) * |(F w + B) / (2 * (B + 1)) - f w| := fun w => by
      rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
      congr 1; field_simp; ring
    simp only [e]
    rw [integral_const_mul]
    rwa [le_div_iff₀' hc] at h3

/-- The approximation of the proof of Lemma 4.8. -/
theorem exists_model (hW : IsIsonormal W P) {F : (H → ℝ) → ℝ} (hF : Measurable F) {σ : ℝ}
    (hσ : 0 ≤ σ)
    (hlip : ∀ h : H, ∀ᵐ ω ∂P, |F (noiseShift h fun g => W g ω) - F fun g => W g ω| ≤ σ * ‖h‖)
    {B : ℝ} (hB : ∀ w, |F w| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → H) (g : (Fin n → ℝ) → ℝ) (K : ℝ) (a : Fin n → (Fin n → ℝ) → ℝ),
      Orthonormal ℝ e ∧ Smooth Finset.univ K g a ∧
      (∀ x b : Fin n → ℝ, |∑ k, a k x * b k| ≤ σ * √(∑ k, b k ^ 2)) ∧ (∀ z, |g z| ≤ B) ∧
      ∫ ω, |F (fun h => W h ω) - g fun i => W (e i) ω| ∂P ≤ ε := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have := isProbabilityMeasure_pathLaw hW
  obtain ⟨S, f, f1, f2, f3, f4⟩ := exists_cylinder hW hF hB (by positivity : 0 < ε / 4)
  let U := Submodule.span ℝ (S : Set H)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_finset ℝ S
  let b := stdOrthonormalBasis ℝ U
  let e : Fin (Module.finrank ℝ U) → H := fun i => (b i : H)
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have hproj : ∀ k ∈ S, ∑ i, ⟪e i, k⟫_ℝ • e i = k := fun k hk => by
    have h := congrArg (Subtype.val : U → H) (b.sum_repr ⟨k, Submodule.subset_span hk⟩)
    simpa [b.repr_apply_apply, e] using h
  set z : Ω → Fin (Module.finrank ℝ U) → ℝ := fun ω i => W (e i) ω with hz
  have mz : Measurable z := measurable_pi_iff.2 fun i => hW.measurable _
  set lam := P.map z with hlam
  have elam : lam = Measure.pi fun _ => gaussianReal 0 1 := map_coord_eq hW he
  have ac1 : lam ≪ volume := by
    rw [elam, volume_pi]
    exact pi_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero) _
  have ac2 : volume ≪ lam := by
    rw [elam, volume_pi]
    exact pi_absolutelyContinuous (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _
  have mg := glue_measurable (e := e) hW
  have lg : (lam.prod P).map (glue W e) = pathLaw W P := glue_law hW he
  let G : (Fin (Module.finrank ℝ U) → ℝ) → ℝ := fun z => ∫ ω, F (glue W e (z, ω)) ∂P
  have mG : Measurable G :=
    ((hF.comp mg).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have iF : ∀ z, Integrable (fun ω => F (glue W e (z, ω))) P := fun z =>
    integrable_of_abs_le (hF.comp (mg.comp measurable_prodMk_left)) fun _ => hB _
  have bG : ∀ z, |G z| ≤ B := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => F (glue W e (z, ω)))
      (C := B) (ae_of_all _ fun ω => hB _)
    simpa using this
  have lG : ∀ y, ∀ᵐ z, |G (z + y) - G z| ≤ σ * √(∑ i, y i ^ 2) := by
    intro y
    set h := ∑ i, y i • e i with hh
    have en : ‖h‖ = √(∑ i, y i ^ 2) := by
      rw [← norm_sum_smul he, Real.sqrt_sq (norm_nonneg _)]
    have msh : Measurable (noiseShift h) :=
      measurable_pi_iff.2 fun g => (measurable_pi_apply g).add_const _
    have ms : MeasurableSet {w : H → ℝ | |F (noiseShift h w) - F w| ≤ σ * ‖h‖} :=
      measurableSet_le ((hF.comp msh).sub hF).abs measurable_const
    have h1 : ∀ᵐ w ∂(pathLaw W P), |F (noiseShift h w) - F w| ≤ σ * ‖h‖ :=
      (ae_map_iff hW.path_measurable.aemeasurable ms).2 (hlip h)
    rw [← lg, ae_map_iff mg.aemeasurable ms] at h1
    have h2 := Measure.ae_ae_of_ae_prod ((ac2.prod (Measure.AbsolutelyContinuous.refl P)).ae_le h1)
    filter_upwards [h2] with z hz
    simp only [G]
    rw [← integral_sub (iF _) (iF _), ← en]
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => F (glue W e (z + y, ω)) - F (glue W e (z, ω))) (C := σ * ‖h‖) (by
        filter_upwards [hz] with ω hω
        rw [glue_add]; exact hω)
    simpa using this
  obtain ⟨g, K, a, g1, g2, g3, g4⟩ := exists_smooth_near mG bG hσ lG (by positivity : 0 < ε / 4)
  refine ⟨_, e, g, K, a, he, g1, g2, g3, ?_⟩
  let ι : (Fin (Module.finrank ℝ U) → ℝ) → H → ℝ := fun z k => ∑ i, z i * ⟪e i, k⟫_ℝ
  have mι : Measurable ι := measurable_pi_iff.2 fun k => by simp only [ι]; fun_prop
  have bfG : ∀ z, |f (ι z) - G z| ≤ 2 * B + 2 + B := fun z =>
    (abs_sub _ _).trans (add_le_add (f2 _) (bG z))
  have mfG : Measurable fun z => f (ι z) - G z := (f1.comp mι).sub mG
  -- the three errors
  have E1 : ∫ ω, |F (fun h => W h ω) - f fun h => W h ω| ∂P ≤ ε / 4 := by
    rw [← integral_pathLaw hW (f := fun w => |F w - f w|) (hF.sub f1).abs]; exact f4
  have E3 : ∫ ω, |G (z ω) - g (z ω)| ∂P ≤ ε / 4 := by
    have h1 : ∀ᵐ ω ∂P, |g (z ω) - G (z ω)| ≤ ε / 4 :=
      ae_of_ae_map mz.aemeasurable (ac1.ae_le g4)
    have h2 := integral_mono_ae (μ := P) (f := fun ω => |G (z ω) - g (z ω)|)
      (integrable_of_abs_le ((mG.comp mz).sub (g1.meas.comp mz)) (B := B + B) fun ω =>
        (abs_sub _ _).trans (add_le_add (bG _) (g3 _))).abs (integrable_const (ε / 4)) (by
        filter_upwards [h1] with ω hω
        rw [abs_sub_comm]; exact hω)
    simpa using h2
  have E2 : ∫ ω, |(f fun h => W h ω) - G (z ω)| ∂P ≤ ε / 4 := by
    have h1 : ∀ᵐ ω ∂P, ∀ k ∈ S, W k ω = ι (z ω) k :=
      (Finset.eventually_all S).2 fun k hk => by
        filter_upwards [sum_ae_eq hW (fun i => ⟪e i, k⟫_ℝ) e (hproj k hk)] with ω hω
        rw [hω]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∫ ω, |(f fun h => W h ω) - G (z ω)| ∂P = ∫ x, |f (ι x) - G x| ∂lam := by
      rw [hlam, integral_map mz.aemeasurable mfG.abs.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [h1] with ω hω
      rw [f3 _ _ hω]
    have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
      have := sum_ae_eq hW (fun i : Fin 0 => (0 : ℝ)) (fun _ => (0 : H)) (h := 0) (by simp)
      simpa using this
    have h3 : ∀ x, |f (ι x) - G x| ≤ ∫ ω, |F (glue W e (x, ω)) - f (glue W e (x, ω))| ∂P := by
      intro x
      have h4 : ∀ᵐ ω ∂P, f (glue W e (x, ω)) = f (ι x) := by
        filter_upwards [h0] with ω hω
        refine f3 _ _ fun k hk => ?_
        have : k - proj e k = 0 := by rw [proj_apply, hproj k hk, sub_self]
        simp only [glue, ι, this, hω, add_zero]
      have h5 : G x - f (ι x) = ∫ ω, (F (glue W e (x, ω)) - f (glue W e (x, ω))) ∂P := by
        have i5 : Integrable (fun ω => f (glue W e (x, ω))) P :=
          integrable_of_abs_le (f1.comp (mg.comp measurable_prodMk_left)) fun _ => f2 _
        rw [integral_sub (iF x) i5, integral_congr_ae h4]
        simp [G]
      rw [abs_sub_comm, h5]
      exact abs_integral_le_integral_abs
    have mD : Measurable fun w => |F w - f w| := (hF.sub f1).abs
    have bD : ∀ w, |(|F w - f w|)| ≤ B + (2 * B + 2) := fun w => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hB w) (f2 w))
    have iD : Integrable (fun p => |F (glue W e p) - f (glue W e p)|) (lam.prod P) :=
      integrable_of_abs_le (mD.comp mg) fun _ => bD _
    rw [h2]
    refine (integral_mono (integrable_of_abs_le mfG bfG).abs iD.integral_prod_left h3).trans ?_
    rw [← integral_prod _ iD, ← integral_map (f := fun w => |F w - f w|) mg.aemeasurable
      mD.aestronglyMeasurable, lg]
    exact f4
  have mW := hW.path_measurable
  have i1 : Integrable (fun ω => |F (fun h => W h ω) - f fun h => W h ω|) P :=
    (integrable_of_abs_le ((hF.comp mW).sub (f1.comp mW)) (B := B + (2 * B + 2)) fun ω =>
      (abs_sub _ _).trans (add_le_add (hB _) (f2 _))).abs
  have i2 : Integrable (fun ω => |(f fun h => W h ω) - G (z ω)|) P :=
    (integrable_of_abs_le ((f1.comp mW).sub (mG.comp mz)) (B := 2 * B + 2 + B) fun ω =>
      (abs_sub _ _).trans (add_le_add (f2 _) (bG _))).abs
  have i3 : Integrable (fun ω => |G (z ω) - g (z ω)|) P :=
    (integrable_of_abs_le ((mG.comp mz).sub (g1.meas.comp mz)) (B := B + B) fun ω =>
      (abs_sub _ _).trans (add_le_add (bG _) (g3 _))).abs
  have i4 : Integrable (fun ω => |F (fun h => W h ω) - g (z ω)|) P :=
    (integrable_of_abs_le ((hF.comp mW).sub (g1.meas.comp mz)) (B := B + B) fun ω =>
      (abs_sub _ _).trans (add_le_add (hB _) (g3 _))).abs
  have i12 : Integrable (fun ω => |F (fun h => W h ω) - f fun h => W h ω| +
      |(f fun h => W h ω) - G (z ω)|) P := i1.add i2
  have fin := integral_mono i4 (i12.add i3) fun ω => by
    have h1 := abs_sub_le (F fun h => W h ω) (f fun h => W h ω) (g (z ω))
    have h2 := abs_sub_le (f fun h => W h ω) (G (z ω)) (g (z ω))
    simp only [Pi.add_apply]
    linarith
  simp only [Pi.add_apply] at fin
  rw [integral_add i12 i3, integral_add i1 i2] at fin
  linarith

end PlanarASD.GaussProduct
