module

public import PlanarASD.Defs.Particle
public import PlanarASD.Proofs.Process.Whole.Functional
import PlanarASD.Proofs.Process.Whole.WeakLimit
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import PlanarASD.Proofs.PDE.Resolvent.Truncation
import PlanarASD.Proofs.PDE.Spaces.Cutoff
import PlanarASD.Proofs.PDE.Spaces.Local

/-! # Comparison of the killed resolvent with the Dirichlet problem

The analytic side of the proof of Proposition 12.4, without potentials. If
`v` vanishes outside `V` and `β (v - β R_{λ+β} v) ≤ 1 + c/β` in `V`, where `R` is the resolvent in a
large square, then `v ∈ H¹₀` and `λ v - 𝓛_ν v ≤ 1` against nonnegative functions that vanish outside
`V`. So `v` is at most the solution in every square that contains the closure of `V`. Conversely the
solutions in smaller squares increase to the solution in the square. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Whole

open Resolvent

variable {ν l lam : ℝ} {ψ : Plane → ℝ} {z : Plane}

private theorem integrable_flux_inner (hψ : Continuous ψ) {p r : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hr : MemLp r 2 (volume.restrict (openSquare z l))) :
    Integrable (fun x => ⟪flux ν ψ p x, r x⟫) (volume.restrict (openSquare z l)) :=
  integrable_inner_of_memLp (memLp_flux (memLp_top_of_continuous hψ z l) hp) hr

/-- The limit `β → ∞` for functions that vanish outside `V`. -/
theorem subsolution_of_approx (hν : 0 < ν) (hψ : Continuous ψ) (hlam : 0 < lam) {v : Plane → ℝ}
    (hv : BM v) (hv0 : ∀ x, 0 ≤ v x) {V : Set Plane} (hV : ∀ x ∉ V, v x = 0)
    {w : ℕ → Plane → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ n : ℕ, IsDirichletSolution ν ψ (openSquare z l) (lam + (n + 1))
      (fun x => (n + 1) * v x) (w n))
    (hle : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (openSquare z l)), x ∈ V →
      (n + 1) * (v x - w n x) ≤ 1 + c / (n + 1)) :
    ∃ q, IsH10 (openSquare z l) v q ∧ ∀ g r, IsH10 (openSquare z l) g r →
      (∀ᵐ x ∂(volume.restrict (openSquare z l)), 0 ≤ g x ∧ (x ∉ V → g x = 0)) →
      lam * (∫ x in openSquare z l, v x * g x) +
        ∫ x in openSquare z l, ⟪flux ν ψ q x, r x⟫ ≤ ∫ x in openSquare z l, g x := by
  set Λ := openSquare z l with hΛ
  have hfin : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by simpa using (volume_openSquare_ne_top z l).lt_top⟩
  have mv : MemLp v 2 (volume.restrict Λ) := by
    obtain ⟨C, hC⟩ := hv.2
    exact MemLp.of_bound hv.1.aestronglyMeasurable C (ae_of_all _ hC)
  choose p hp heq using hw
  have hβ : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  -- the equation with the penalty on the right side
  have key : ∀ n g r, IsH10 Λ g r → lam * (∫ x in Λ, w n x * g x) +
      ∫ x in Λ, ⟪flux ν ψ (p n) x, r x⟫ = ∫ x in Λ, (n + 1) * (v x - w n x) * g x := by
    intro n g r hg
    have h1 := solution_eqn hψ (mv.const_mul ((n : ℝ) + 1)) (hp n) (heq n) hg
    have i1 := integrable_mul_of_memLp mv hg.memLp
    have i2 := integrable_mul_of_memLp (hp n).memLp hg.memLp
    have e1 : ∫ x in Λ, ((n : ℝ) + 1) * v x * g x = (n + 1) * ∫ x in Λ, v x * g x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have e2 : ∫ x in Λ, ((n : ℝ) + 1) * (v x - w n x) * g x =
        (n + 1) * ((∫ x in Λ, v x * g x) - ∫ x in Λ, w n x * g x) := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e1] at h1
    rw [e2]
    linarith
  have hiv : Integrable v (volume.restrict Λ) := mv.integrable (by simp)
  -- the energy
  have hen : ∀ n : ℕ, lam * (∫ x in Λ, w n x ^ 2) + ν * (∫ x in Λ, ‖p n x‖ ^ 2) +
      (n + 1) * ∫ x in Λ, (w n x - v x) ^ 2 ≤ (1 + c) * ∫ x in Λ, v x := by
    intro n
    have h1 := key n _ _ (hp n)
    simp only [inner_flux_self, integral_const_mul] at h1
    have e1 : ∫ x in Λ, w n x * w n x = ∫ x in Λ, w n x ^ 2 := by simp only [sq]
    have i1 := integrable_mul_of_memLp mv mv
    have m2 : MemLp (fun x => v x - w n x) 2 (volume.restrict Λ) := mv.sub (hp n).memLp
    have m3 : MemLp (fun x => w n x - v x) 2 (volume.restrict Λ) := (hp n).memLp.sub mv
    have i2 := (integrable_mul_of_memLp m2 mv).const_mul ((n : ℝ) + 1)
    have i3 := m3.integrable_sq.const_mul ((n : ℝ) + 1)
    have e2 : ∫ x in Λ, ((n : ℝ) + 1) * (v x - w n x) * w n x =
        (∫ x in Λ, ((n : ℝ) + 1) * ((v x - w n x) * v x)) -
          ∫ x in Λ, ((n : ℝ) + 1) * (w n x - v x) ^ 2 := by
      rw [← integral_sub i2 i3]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h2 : ∫ x in Λ, ((n : ℝ) + 1) * ((v x - w n x) * v x) ≤ ∫ x in Λ, (1 + c) * v x := by
      refine integral_mono_ae i2 (hiv.const_mul _) ?_
      filter_upwards [hle n] with x hx
      by_cases hxV : x ∈ V
      · have h3 : c / ((n : ℝ) + 1) ≤ c := div_le_self hc (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hx hxV).trans (by linarith)) (hv0 x)
      · simp [hV x hxV]
    rw [integral_const_mul (1 + c) v] at h2
    rw [e1, e2, integral_const_mul ((n : ℝ) + 1) fun x => (w n x - v x) ^ 2] at h1
    linarith
  set D : ℝ := (1 + c) * ∫ x in Λ, v x with hD
  have p1 : ∀ n, 0 ≤ ∫ x in Λ, w n x ^ 2 := fun n => integral_nonneg fun x => sq_nonneg _
  have p2 : ∀ n, 0 ≤ ∫ x in Λ, ‖p n x‖ ^ 2 := fun n => integral_nonneg fun x => sq_nonneg _
  have p3 : ∀ n, 0 ≤ ∫ x in Λ, (w n x - v x) ^ 2 := fun n => integral_nonneg fun x => sq_nonneg _
  have b1 : ∀ n, ∫ x in Λ, ‖p n x‖ ^ 2 ≤ D / ν := fun n => by
    rw [le_div_iff₀ hν]
    nlinarith [hen n, mul_nonneg hlam.le (p1 n), mul_nonneg (hβ n).le (p3 n)]
  have b2 : ∀ n : ℕ, ∫ x in Λ, (w n x - v x) ^ 2 ≤ D / (n + 1) := fun n => by
    rw [le_div_iff₀ (hβ n)]
    nlinarith [hen n, mul_nonneg hlam.le (p1 n), mul_nonneg hν.le (p2 n)]
  have hdiv : ∀ a : ℝ, Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) := fun a =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => eLpNorm (fun x => w n x - v x) 2 (volume.restrict Λ)) atTop
      (𝓝 0) := by
    have e : ∀ n, eLpNorm (fun x => w n x - v x) 2 (volume.restrict Λ) =
        ENNReal.ofReal (√(∫ x in Λ, (w n x - v x) ^ 2)) := by
      intro n
      have m : MemLp (fun x => w n x - v x) 2 (volume.restrict Λ) := (hp n).memLp.sub mv
      rw [m.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
      simp
    simp only [e]
    have h1 : Tendsto (fun n => ∫ x in Λ, (w n x - v x) ^ 2) atTop (𝓝 0) :=
      squeeze_zero p3 b2 (hdiv D)
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h1)
    rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
    exact h2
  obtain ⟨q, hq, hweak⟩ := isH10_of_bounded hp mv hlim b1
  refine ⟨q, hq, fun g r hg hg0 => ?_⟩
  have t1 := tendsto_flux (ν := ν) (memLp_top_of_continuous hψ z l) hg.gradMemLp hweak
  have t2 : Tendsto (fun n => ∫ x in Λ, w n x * g x) (hyperfilter ℕ)
      (𝓝 (∫ x in Λ, v x * g x)) :=
    (tendsto_integral_mul (fun n => (hp n).memLp) mv (fun _ => hg.memLp) hg.memLp hlim
      (by simp)).mono_left Nat.hyperfilter_le_atTop
  have hig : Integrable g (volume.restrict Λ) := hg.memLp.integrable (by simp)
  have t3 : Tendsto (fun n : ℕ => (1 + c / ((n : ℝ) + 1)) * ∫ x in Λ, g x) (hyperfilter ℕ)
      (𝓝 (∫ x in Λ, g x)) := by
    have := ((hdiv c).const_add 1).mul_const (∫ x in Λ, g x)
    rw [add_zero, one_mul] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  refine le_of_tendsto_of_tendsto' ((t2.const_mul lam).add t1) t3 fun n => ?_
  rw [key n g r hg, ← integral_const_mul]
  have m2 : MemLp (fun x => v x - w n x) 2 (volume.restrict Λ) := mv.sub (hp n).memLp
  refine integral_mono_ae (((integrable_mul_of_memLp m2 hg.memLp).const_mul ((n : ℝ) + 1)).congr
    (ae_of_all _ fun x => by ring)) (hig.const_mul _) ?_
  filter_upwards [hle n, hg0] with x hx hx0
  by_cases hxV : x ∈ V
  · exact mul_le_mul_of_nonneg_right (hx hxV) hx0.1
  · simp [hx0.2 hxV]

/-- The comparison with the solution in a square that contains the closure of `V`. -/
theorem le_solution_of_approx (hν : 0 < ν) (hψ : Continuous ψ) (hlam : 0 < lam) {v : Plane → ℝ}
    (hv : BM v) (hv0 : ∀ x, 0 ≤ v x) {V C : Set Plane} (hV : ∀ x ∉ V, v x = 0) (hVC : V ⊆ C)
    (hC : IsCompact C) {w : ℕ → Plane → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ n : ℕ, IsDirichletSolution ν ψ (openSquare z l) (lam + (n + 1))
      (fun x => (n + 1) * v x) (w n))
    (hle : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (openSquare z l)), x ∈ V →
      (n + 1) * (v x - w n x) ≤ 1 + c / (n + 1))
    {z' : Plane} {l' : ℝ} (hCU : C ⊆ openSquare z' l') (hsub : openSquare z' l' ⊆ openSquare z l)
    {u : Plane → ℝ} (hu : IsDirichletSolution ν ψ (openSquare z' l') lam (fun _ => 1) u) :
    ∀ᵐ x ∂(volume.restrict (openSquare z' l')), v x ≤ u x := by
  obtain ⟨q, hq, hqle⟩ := subsolution_of_approx hν hψ hlam hv hv0 hV hc hw hle
  set Λ := openSquare z l with hΛ
  set U := openSquare z' l' with hUdef
  have hUo : IsOpen U := isOpen_openSquare z' l'
  have hΛo : IsOpen Λ := isOpen_openSquare z l
  have hΛfin : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by simpa using (volume_openSquare_ne_top z l).lt_top⟩
  have hUfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using (volume_openSquare_ne_top z' l').lt_top⟩
  obtain ⟨p, hp, hueq⟩ := hu
  have m1 : MemLp (fun _ : Plane => (1 : ℝ)) 2 (volume.restrict U) := memLp_const 1
  have hu0 : 0 ≤ᵐ[volume.restrict U] u :=
    nonneg_of_eqn (volume_openSquare_ne_top z' l') hν hlam.le hp
      (ae_of_all _ fun _ => zero_le_one) fun g r hg => solution_eqn hψ m1 hp hueq hg
  have hu0' : ∀ᵐ x ∂(volume.restrict Λ), 0 ≤ U.indicator u x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' hUo.measurableSet).1 hu0] with x hx
    exact indicator_nonneg (fun _ hxU => hx hxU) x
  have hpe := hp.extend hUo hΛo hsub
  -- the test function `(v - u)⁺`
  have hg := isH10_posPart (isH10_sub hq hpe)
  set g : Plane → ℝ := fun x => max (v x - U.indicator u x) 0 with hgdef
  set r : Plane → Plane := fun x => (if 0 < v x - U.indicator u x then (1 : ℝ) else 0) •
    (q x - U.indicator p x) with hrdef
  have hg0 : ∀ᵐ x ∂(volume.restrict Λ), x ∉ V → g x = 0 ∧ r x = 0 := by
    filter_upwards [hu0'] with x hx hxV
    have : v x - U.indicator u x ≤ 0 := by rw [hV x hxV]; linarith
    exact ⟨max_eq_right this, by simp only [hrdef, ite_eq_right (not_lt.2 this), zero_smul]⟩
  have h1 := hqle g r hg (hg0.mono fun x hx => ⟨le_max_right _ _, fun h => (hx h).1⟩)
  -- it can be used in the smaller square
  have hle' : volume.restrict U ≤ volume.restrict Λ := Measure.restrict_mono hsub le_rfl
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  have eg : g =ᵐ[volume.restrict U] C.indicator g := by
    filter_upwards [ae_mono hle' hg0] with x hx
    by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxC]
    · rw [indicator_of_notMem hxC, (hx fun h => hxC (hVC h)).1]
  have er : r =ᵐ[volume.restrict U] C.indicator r := by
    filter_upwards [ae_mono hle' hg0] with x hx
    by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxC]
    · rw [indicator_of_notMem hxC, (hx fun h => hxC (hVC h)).2]
  have hgU : IsH10 U g r := by
    have h2 : IsH1 U (C.indicator g) (C.indicator r) :=
      (hg.toIsH1.mono hUo hsub).congr_ae eg er
    exact (IsH1.isH10_of_compact hUo hC hCU h2 (fun x hx => indicator_of_notMem hx _)
      fun x hx => indicator_of_notMem hx _).congr_ae eg.symm er.symm
  have h2 := solution_eqn hψ m1 hp hueq hgU
  -- integrals over the two squares
  have hint : ∀ F G : Plane → ℝ, (∀ᵐ x ∂(volume.restrict Λ), (x ∈ U → F x = G x) ∧
      (x ∉ U → G x = 0)) → ∫ x in U, F x = ∫ x in Λ, G x := by
    intro F G h
    have e : ∫ x in Λ, G x = ∫ x in Λ, U.indicator F x := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, hx.1 hxU]
      · rw [indicator_of_notMem hxU, hx.2 hxU]
    rw [e, setIntegral_indicator hUo.measurableSet, inter_eq_right.2 hsub]
  have hVU : V ⊆ U := hVC.trans hCU
  have a1 : ∫ x in U, u x * g x = ∫ x in Λ, U.indicator u x * g x := by
    refine hint _ _ (ae_of_all _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, zero_mul]
  have a2 : ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in Λ, ⟪flux ν ψ (U.indicator p) x, r x⟫ := by
    refine hint _ _ (hg0.mono fun x hx0 => ⟨fun hx => ?_, fun hx => ?_⟩)
    · simp only [flux, indicator_of_mem hx]
    · rw [(hx0 fun h => hx (hVU h)).2, inner_zero_right]
  have a3 : ∫ x in U, (1 : ℝ) * g x = ∫ x in Λ, g x := by
    refine hint _ _ (hg0.mono fun x hx0 => ⟨fun _ => one_mul _, fun hx => ?_⟩)
    exact (hx0 fun h => hx (hVU h)).1
  rw [a1, a2, a3] at h2
  -- the energy of `(v - u)⁺`
  have i1 := integrable_mul_of_memLp hq.memLp hg.memLp
  have i2 := integrable_mul_of_memLp hpe.memLp hg.memLp
  have i3 := integrable_flux_inner (ν := ν) hψ hq.gradMemLp hg.gradMemLp
  have i4 := integrable_flux_inner (ν := ν) hψ hpe.gradMemLp hg.gradMemLp
  have e1 : ∫ x in Λ, g x ^ 2 = (∫ x in Λ, v x * g x) - ∫ x in Λ, U.indicator u x * g x := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hgdef]
    rcases le_total (v x - U.indicator u x) 0 with h | h
    · simp [max_eq_right h]
    · simp only [max_eq_left h]
      ring
  have e2 : ν * ∫ x in Λ, ‖r x‖ ^ 2 =
      (∫ x in Λ, ⟪flux ν ψ q x, r x⟫) - ∫ x in Λ, ⟪flux ν ψ (U.indicator p) x, r x⟫ := by
    rw [← integral_sub i3 i4, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← inner_sub_left, ← flux_sub]
    simp only [hrdef]
    split_ifs
    · rw [one_smul]
      exact (inner_flux_self (fun y => q y - U.indicator p y) x).symm
    · simp
  have h3 := eq_zero_of_energy (volume_openSquare_ne_top z l) hν hlam.le hg (by
    rw [e1, e2]
    linarith)
  filter_upwards [ae_mono hle' h3, ae_restrict_mem hUo.measurableSet] with x hx hxU
  have h4 := le_max_left (v x - U.indicator u x) 0
  have h5 : max (v x - U.indicator u x) 0 = 0 := hx
  rw [h5, indicator_of_mem hxU] at h4
  linarith

/-- The solutions in the smaller squares converge to the solution in the square. -/
theorem solution_of_inner_limit (hν : 0 < ν) (hψ : Continuous ψ) (hlam : 0 < lam)
    {a : ℕ → ℝ} (ha : ∀ n, a n ≤ l)
    (hex : ∀ C, IsCompact C → C ⊆ openSquare z l → ∀ᶠ n in atTop, C ⊆ openSquare z (a n))
    {u : ℕ → Plane → ℝ} (hu : ∀ n, IsDirichletSolution ν ψ (openSquare z (a n)) lam
      (fun _ => 1) (u n)) (hu0 : ∀ n, ∀ x ∉ openSquare z (a n), u n x = 0) {A : ℝ}
    (hA : ∀ n x, |u n x| ≤ A) {v : Plane → ℝ}
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    IsDirichletSolution ν ψ (openSquare z l) lam (fun _ => 1) v := by
  set U := openSquare z l with hUdef
  have hUo : IsOpen U := isOpen_openSquare z l
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using (volume_openSquare_ne_top z l).lt_top⟩
  have hsub : ∀ n, openSquare z (a n) ⊆ U := fun n x hx i =>
    (hx i).trans_le (by linarith [ha n])
  choose p hp heq using hu
  have hext : ∀ n, IsH10 U (u n) ((openSquare z (a n)).indicator (p n)) := by
    intro n
    have e : (openSquare z (a n)).indicator (u n) = u n := by
      funext x
      by_cases hx : x ∈ openSquare z (a n)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hu0 n x hx]
    have := (hp n).extend (isOpen_openSquare _ _) hUo (hsub n)
    rwa [e] at this
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0)
  have hmv : AEStronglyMeasurable v (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hext n).memLp.aestronglyMeasurable)
      (ae_of_all _ hlim)
  have hvA : ∀ x, |v x| ≤ A := fun x => le_of_tendsto (hlim x).abs
    (Eventually.of_forall fun n => hA n x)
  have mv : MemLp v 2 (volume.restrict U) := MemLp.of_bound hmv A (ae_of_all _ hvA)
  have hL2 : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 (volume.restrict U)) atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_of_dominated (b := fun _ => 2 * A)
      (fun n => (hext n).memLp.aestronglyMeasurable.sub hmv) (memLp_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (norm_sub_le _ _).trans ?_
      have h1 := hA n x
      have h2 := hvA x
      simp only [Real.norm_eq_abs]
      linarith
    · simpa using (hlim x).sub_const (v x)
  have hsq : ∀ n, ∀ F : Plane → ℝ, ∫ x in U, (openSquare z (a n)).indicator F x =
      ∫ x in openSquare z (a n), F x := fun n F => by
    rw [setIntegral_indicator (isOpen_openSquare _ _).measurableSet, inter_eq_right.2 (hsub n)]
  have hbd : ∀ n, ∫ x in U, ‖(openSquare z (a n)).indicator (p n) x‖ ^ 2 ≤
      (∫ _ in U, A) / ν := by
    intro n
    have hfin' : IsFiniteMeasure (volume.restrict (openSquare z (a n))) :=
      ⟨by simpa using (volume_openSquare_ne_top z (a n)).lt_top⟩
    have e0 : (fun x => ‖(openSquare z (a n)).indicator (p n) x‖ ^ 2) =
        (openSquare z (a n)).indicator fun x => ‖p n x‖ ^ 2 := by
      funext x
      by_cases hx : x ∈ openSquare z (a n) <;> simp [hx]
    rw [e0, hsq n, le_div_iff₀ hν]
    have h1 := solution_eqn hψ (memLp_const 1) (hp n) (heq n) (hp n)
    simp only [inner_flux_self, integral_const_mul, one_mul] at h1
    have h2 : 0 ≤ ∫ x in openSquare z (a n), u n x * u n x :=
      integral_nonneg fun x => mul_self_nonneg _
    have h3 : ∫ x in openSquare z (a n), u n x ≤ ∫ _ in U, A := by
      calc ∫ x in openSquare z (a n), u n x = ∫ x in U, u n x := by
            rw [← hsq n]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            by_cases hx : x ∈ openSquare z (a n)
            · simp only [indicator_of_mem hx]
            · simp only [indicator_of_notMem hx, hu0 n x hx]
        _ ≤ _ := integral_mono ((hext n).memLp.integrable (by simp)) (integrable_const _)
            fun x => (le_abs_self _).trans (hA n x)
    nlinarith [mul_nonneg hlam.le h2]
  obtain ⟨q, hq, hweak⟩ := isH10_of_bounded hext mv hL2 hbd
  refine ⟨q, hq, fun φ hφ => ?_⟩
  have t1 := tendsto_flux (ν := ν) (memLp_top_of_continuous hψ z l)
    (memLp_gradient_of_isTest hφ 2 _) hweak
  have t2 : Tendsto (fun n => ∫ x in U, u n x * φ x) (hyperfilter ℕ)
      (𝓝 (∫ x in U, v x * φ x)) :=
    (tendsto_integral_mul (fun n => (hext n).memLp) mv (fun _ => memLp_of_isTest hφ 2 _)
      (memLp_of_isTest hφ 2 _) hL2 (by simp)).mono_left Nat.hyperfilter_le_atTop
  refine tendsto_nhds_unique ((t2.const_mul lam).add t1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Nat.hyperfilter_le_atTop (hex _ hφ.compact hφ.support)] with n hn
  have hφ' : IsTest (openSquare z (a n)) φ := ⟨hφ.contDiff, hφ.compact, hn⟩
  have h1 := heq n φ hφ'
  have e1 : ∫ x in openSquare z (a n), ⟪flux ν ψ (p n) x, ∇ φ x⟫ =
      ∫ x in U, ⟪flux ν ψ ((openSquare z (a n)).indicator (p n)) x, ∇ φ x⟫ := by
    rw [← hsq n]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ openSquare z (a n)
    · simp only [flux, indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, gradient_eq_zero hφ' hx, inner_zero_right]
  rw [setIntegral_isTest hφ', setIntegral_isTest hφ', e1] at h1
  rw [setIntegral_isTest hφ, setIntegral_isTest hφ]
  exact h1.symm

end PlanarASD.Whole
