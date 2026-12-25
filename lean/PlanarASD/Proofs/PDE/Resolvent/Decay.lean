module

public import PlanarASD.Statements.Background.Process.Estimates
import PlanarASD.Proofs.PDE.Resolvent.Skew
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
public import PlanarASD.Proofs.PDE.Resolvent.SquareCutoff
import PlanarASD.Proofs.PDE.Resolvent.Properties

/-! # The energy decay (12.11)

Proof of `ExitEnergyDecay.Stmt` (proof of Lemma 12.3). The equation
for `w = 1 - λu` is tested with `χ² w` for `k` cut-off functions. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

namespace Resolvent

private theorem young {ν lam ω c w a b s : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hs : |s| ≤ (ν + ω) * (a * b)) :
    2 * c * w * s - lam * (c ^ 2 * (ν * a ^ 2)) ≤
      (ν + ω) ^ 2 / (ν * lam) * (b ^ 2 * w ^ 2) := by
  have h1 : 2 * c * w * s ≤ 2 * |c * w| * ((ν + ω) * (a * b)) := by
    calc 2 * c * w * s = 2 * (c * w * s) := by ring
      _ ≤ 2 * |c * w * s| := by linarith [le_abs_self (c * w * s)]
      _ = 2 * |c * w| * |s| := by rw [abs_mul]; ring
      _ ≤ _ := by gcongr
  have h2 : (ν + ω) ^ 2 / (ν * lam) * (b ^ 2 * w ^ 2) + lam * (c ^ 2 * (ν * a ^ 2)) -
      2 * |c * w| * ((ν + ω) * (a * b)) =
        (ν * lam)⁻¹ * ((ν + ω) * b * |w| - ν * lam * |c| * a) ^ 2 := by
    rw [abs_mul]
    have e1 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
    have e2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [e1, e2]
    field_simp
    ring
  have h3 : 0 ≤ (ν * lam)⁻¹ * ((ν + ω) * b * |w| - ν * lam * |c| * a) ^ 2 := by positivity
  linarith

/-- The energy estimate with one cut-off function, proof of Lemma 12.3. -/
theorem caccioppoli {ν lam ω l : ℝ} {ψ u : Plane → ℝ} {z : Plane} (hν : 0 < ν) (hlam : 0 < lam)
    (hl : 0 < l) (hψ : Continuous ψ)
    (hω : ∀ y ∈ openSquare z l, ∀ y' ∈ openSquare z l, |ψ y - ψ y'| ≤ ω)
    (hu : IsDirichletSolution ν ψ (openSquare z l) lam (fun _ => 1) u) {M : ℝ} {χ : Plane → ℝ}
    (hχ : IsCut M χ) (ht : IsTest (openSquare z l) χ) :
    ∫ x in openSquare z l, χ x ^ 2 * (1 - lam * u x) ^ 2 ≤
      (ν + ω) ^ 2 / (ν * lam) *
        ∫ x in openSquare z l, ‖∇ χ x‖ ^ 2 * (1 - lam * u x) ^ 2 := by
  obtain ⟨p, hp, h⟩ := hu
  have hz : z ∈ openSquare z l := fun i => by simpa using hl
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω z hz z hz)
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openSquare_ne_top z l).lt_top⟩
  have hψ0 : Continuous fun y => ψ y - ψ z := hψ.sub continuous_const
  have mψ0 := memLp_top_of_continuous hψ0 z l
  have m1 : MemLp (fun _ : Plane => (1 : ℝ)) 2 (volume.restrict (openSquare z l)) := memLp_const 1
  have hM : 0 ≤ M := (norm_nonneg _).trans (hχ.grad 0)
  have hχχ := hχ.mul hχ
  -- the test function `χ² w`
  have hT := isTest_mul ht hχ.contDiff
  have hw := isH10_sub (isH10_of_isTest hT) (isH10_const_mul (isH10_mul_smooth hp hχχ.contDiff
    (M := max 1 (M + M)) (fun x => by
      rw [abs_of_nonneg (hχχ.nonneg x)]; exact (hχχ.le_one x).trans (le_max_left _ _))
    fun x => (hχχ.grad x).trans (le_max_right _ _)) lam)
  have e := eq_of_isTest hp.memLp (memLp_flux (ν := ν) mψ0 hp.gradMemLp) m1 (fun φ hφ => by
    rw [integral_flux_sub_const hp.toIsH1 (memLp_top_of_continuous hψ z l) _ hφ]; exact h φ hφ) hw
  have mu := hw.memLp
  have mg := hw.gradMemLp
  set w : Plane → ℝ := fun x => χ x * χ x - lam * (χ x * χ x * u x) with hwdef
  set r : Plane → Plane := fun x => ∇ (fun y => χ y * χ y) x -
    lam • ((χ x * χ x) • p x + u x • ∇ (fun y => χ y * χ y) x) with hrdef
  have hgχ x : ∇ (fun y => χ y * χ y) x = (2 * χ x) • ∇ χ x := by
    rw [gradient_mul hχ.contDiff hχ.contDiff, ← add_smul]; ring_nf
  have i1 := integrable_mul_of_memLp hp.memLp mu
  have i2 := integrable_mul_of_memLp m1 mu
  have i3 := integrable_inner_of_memLp (memLp_flux (ν := ν) mψ0 hp.gradMemLp) mg
  have mw : MemLp (fun x => 1 - lam * u x) 2 (volume.restrict (openSquare z l)) :=
    m1.sub (hp.memLp.const_mul lam)
  have i4 : Integrable (fun x => ‖∇ χ x‖ ^ 2 * (1 - lam * u x) ^ 2)
      (volume.restrict (openSquare z l)) := by
    have : MemLp (fun x => ‖∇ χ x‖ * (1 - lam * u x)) 2 (volume.restrict (openSquare z l)) :=
      mw.of_le_mul (c := M) ((continuous_gradient hχ.contDiff).norm.aestronglyMeasurable.mul
        mw.aestronglyMeasurable) (ae_of_all _ fun x => by
          rw [norm_mul, norm_norm]; gcongr; exact hχ.grad x)
    simpa only [mul_pow] using this.integrable_sq
  have e1 : ∫ x in openSquare z l, χ x ^ 2 * (1 - lam * u x) ^ 2 =
      ∫ x in openSquare z l, ⟪flux ν (fun y => ψ y - ψ z) p x, r x⟫ := by
    have : ∫ x in openSquare z l, χ x ^ 2 * (1 - lam * u x) ^ 2 =
        (∫ x in openSquare z l, 1 * w x) - lam * ∫ x in openSquare z l, u x * w x := by
      rw [← integral_const_mul, ← integral_sub i2 (i1.const_mul lam)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hwdef]; ring
    rw [this, ← e]; ring
  rw [e1, ← integral_const_mul]
  refine setIntegral_mono_on i3 (i4.const_mul _) (isOpen_openSquare z l).measurableSet
    fun x hx => ?_
  have hs : |⟪flux ν (fun y => ψ y - ψ z) p x, ∇ χ x⟫| ≤ (ν + ω) * (‖p x‖ * ‖∇ χ x‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← mul_assoc]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_rot, Real.norm_of_nonneg hν.le, add_mul]
    gcongr
    exact hω x hx z hz
  have key : ⟪flux ν (fun y => ψ y - ψ z) p x, r x⟫ =
      2 * χ x * (1 - lam * u x) * ⟪flux ν (fun y => ψ y - ψ z) p x, ∇ χ x⟫ -
        lam * (χ x ^ 2 * (ν * ‖p x‖ ^ 2)) := by
    simp only [hrdef, hgχ]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, inner_flux_self]
    ring
  rw [key]
  exact young hν hlam hs

end Resolvent

open Resolvent

/-- The energy estimate (12.11), proof of Lemma 12.3. -/
theorem ExitEnergyDecay.proof : ExitEnergyDecay.Stmt := by
  obtain ⟨K, hK, hcut⟩ := exists_square_cutoff
  refine ⟨16 * K ^ 2, by positivity, fun ν ω lam L ψ u z k hν hlam hL hk hψ hω hu => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hmax := ResolventMaximum.proof ν lam (2 * L) ψ (fun _ => 1) u z hν hψ hlam measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hu
  obtain ⟨p, hp, -⟩ := id hu
  have hfin : IsFiniteMeasure (volume.restrict (openSquare z (2 * L))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openSquare_ne_top z _).lt_top⟩
  have mw : MemLp (fun x => 1 - lam * u x) 2 (volume.restrict (openSquare z (2 * L))) :=
    (memLp_const 1).sub (hp.memLp.const_mul lam)
  have iw := mw.integrable_sq
  have hsub {a b : ℝ} (hab : a ≤ b) : openSquare z (2 * a) ⊆ openSquare z (2 * b) :=
    fun x hx i => (hx i).trans_le (by linarith)
  have hms (a : ℝ) : MeasurableSet (openSquare z a) := (isOpen_openSquare z a).measurableSet
  -- one step, between the half sides `a < b ≤ L`
  have step (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ L) :
      ∫ x in openSquare z (2 * a), (1 - lam * u x) ^ 2 ≤
        (ν + ω) ^ 2 / (ν * lam) * (K / (b - a)) ^ 2 *
          ∫ x in openSquare z (2 * b), (1 - lam * u x) ^ 2 := by
    obtain ⟨χ, hχ, ht, h1⟩ := hcut z a b ha hab
    have ht' := isTest_mono (hsub hb) ht
    have ib : IntegrableOn (fun x => (1 - lam * u x) ^ 2) (openSquare z (2 * b)) :=
      IntegrableOn.mono_set iw (hsub hb)
    have iχ : IntegrableOn (fun x => χ x ^ 2 * (1 - lam * u x) ^ 2) (openSquare z (2 * L)) := by
      refine Integrable.mono' iw ((hχ.contDiff.continuous.pow 2).aestronglyMeasurable.mul
        iw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.nonneg x) (hχ.le_one x))
    calc ∫ x in openSquare z (2 * a), (1 - lam * u x) ^ 2
        = ∫ x in openSquare z (2 * a), χ x ^ 2 * (1 - lam * u x) ^ 2 :=
          setIntegral_congr_fun (hms _) fun x hx => by simp [h1 x hx]
      _ ≤ ∫ x in openSquare z (2 * L), χ x ^ 2 * (1 - lam * u x) ^ 2 :=
          setIntegral_mono_set iχ (ae_of_all _ fun x => by positivity)
            (hsub (hab.le.trans hb)).eventuallyLE
      _ ≤ (ν + ω) ^ 2 / (ν * lam) *
            ∫ x in openSquare z (2 * L), ‖∇ χ x‖ ^ 2 * (1 - lam * u x) ^ 2 :=
          caccioppoli hν hlam (by positivity) hψ hω hu hχ ht'
      _ = (ν + ω) ^ 2 / (ν * lam) *
            ∫ x in openSquare z (2 * b), ‖∇ χ x‖ ^ 2 * (1 - lam * u x) ^ 2 := by
          congr 1
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hms _) (hsub hb) fun x hx => ?_
          rw [gradient_eq_zero ht hx.2]; simp
      _ ≤ (ν + ω) ^ 2 / (ν * lam) *
            ∫ x in openSquare z (2 * b), (K / (b - a)) ^ 2 * (1 - lam * u x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (ib.const_mul _)
            (ae_of_all _ fun x => ?_)
          dsimp only
          gcongr
          exact hχ.grad x
      _ = _ := by rw [integral_const_mul]; ring
  -- the whole square
  have start : ∫ x in openSquare z (2 * L), (1 - lam * u x) ^ 2 ≤ 4 * L ^ 2 := by
    calc ∫ x in openSquare z (2 * L), (1 - lam * u x) ^ 2
        ≤ ∫ x in openSquare z (2 * L), (1 : ℝ) := by
          refine integral_mono_ae iw (integrable_const 1) ?_
          filter_upwards [hmax] with x hx
          have h0 := mul_nonneg hlam.le hx.1
          exact pow_le_one₀ (by linarith [hx.2]) (by linarith)
      _ = 4 * L ^ 2 := by
          rw [setIntegral_const, Measure.real, volume_openSquare, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
          ring
  set q := 16 * K ^ 2 * k ^ 2 * (ν + ω) ^ 2 / (ν * lam * L ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have iter (j : ℕ) (hj : j ≤ k) :
      ∫ x in openSquare z (2 * (L * (1 - j / (2 * k)))), (1 - lam * u x) ^ 2 ≤
        4 * L ^ 2 * q ^ j := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      have hd : L * (1 - j / (2 * k)) - L * (1 - ((j + 1 : ℕ) : ℝ) / (2 * k)) = L / (2 * k) := by
        push_cast; field_simp; ring
      have hd0 : 0 < L / (2 * k) := by positivity
      have ha : 0 < L * (1 - ((j + 1 : ℕ) : ℝ) / (2 * k)) := by
        refine mul_pos hL (sub_pos.2 ?_)
        rw [div_lt_one (by positivity)]; push_cast; linarith
      have hb : L * (1 - j / (2 * k)) ≤ L := by
        refine mul_le_of_le_one_right hL.le (sub_le_self _ (by positivity))
      have hs := step _ _ ha (by linarith) hb
      rw [hd] at hs
      refine hs.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_)
      have hle : (ν + ω) ^ 2 / (ν * lam) * (K / (L / (2 * k))) ^ 2 ≤ q := by
        have : q = 4 * ((ν + ω) ^ 2 / (ν * lam) * (K / (L / (2 * k))) ^ 2) := by
          rw [hq]; field_simp; ring
        have h0 : 0 ≤ (ν + ω) ^ 2 / (ν * lam) * (K / (L / (2 * k))) ^ 2 := by positivity
        linarith
      calc _ ≤ q * (4 * L ^ 2 * q ^ j) := by gcongr
        _ = _ := by ring
  have h := iter k le_rfl
  have hside : 2 * (L * (1 - (k : ℝ) / (2 * k))) = L := by field_simp; ring
  rw [hside] at h
  exact h

end PlanarASD
