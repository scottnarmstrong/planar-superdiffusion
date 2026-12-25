module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Density.Squares.AbsorbMain
import PlanarASD.Proofs.Inverse.AssemblySources

/-! **The two iterations**, proof of Proposition 12.6: a solution with `|w| ≤ 1`
is small near the centre of the large square. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarASD

namespace Squares

/-- The iteration with infinitely many steps: the energy term is absorbed. -/
theorem le_of_absorbing {E : ℝ → ℝ} {ρ ρ' K : ℝ} (hρρ' : ρ < ρ')
    (hmono : ∀ r, ρ ≤ r → r ≤ ρ' → E r ≤ E ρ') (hK : 0 ≤ K)
    (h : ∀ i : ℕ, E (ρ' - (ρ' - ρ) / 2 ^ i) ≤
      1 / 16 * E (ρ' - (ρ' - ρ) / 2 ^ (i + 1)) + 8 ^ (i + 1) * K) :
    E ρ ≤ 16 * K := by
  set r : ℕ → ℝ := fun i => ρ' - (ρ' - ρ) / 2 ^ i with hr
  have hstep : ∀ N : ℕ, E ρ ≤ (1 / 16) ^ N * E (r N) + 16 * K * (1 - (1 / 2) ^ N) := by
    intro N
    induction N with
    | zero => simp [hr]
    | succ N ih =>
      have h1 := mul_le_mul_of_nonneg_left (h N) (by positivity : (0 : ℝ) ≤ (1 / 16) ^ N)
      have e1 : (1 / 16 : ℝ) ^ N * 8 ^ (N + 1) = 8 * (1 / 2) ^ N := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm]
        norm_num
      rw [mul_add, ← mul_assoc, ← pow_succ, ← mul_assoc, e1] at h1
      refine ih.trans ((add_le_add h1 le_rfl).trans_eq ?_)
      rw [pow_succ (1 / 2 : ℝ)]
      ring
  have hbound : ∀ N : ℕ, E ρ ≤ (1 / 16) ^ N * E ρ' + 16 * K := by
    intro N
    have hΔ : 0 ≤ ρ' - ρ := by linarith
    have h1 : ρ ≤ r N := by
      have : (ρ' - ρ) / 2 ^ N ≤ ρ' - ρ := div_le_self hΔ (one_le_pow₀ one_le_two)
      simp only [hr]; linarith
    have h2 : r N ≤ ρ' := by
      have : 0 ≤ (ρ' - ρ) / 2 ^ N := by positivity
      simp only [hr]; linarith
    refine (hstep N).trans (add_le_add (mul_le_mul_of_nonneg_left (hmono _ h1 h2)
      (by positivity)) ?_)
    have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hlim : Tendsto (fun N : ℕ => (1 / 16 : ℝ) ^ N * E ρ' + 16 * K) atTop (𝓝 (16 * K)) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 16 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.mul_const (E ρ')).add_const (16 * K)
  exact ge_of_tendsto' hlim hbound

/-- One step of the finite iteration: the mass of `w²` in a smaller square. -/
theorem mass_step {γ σ C : ℝ} (hC : 0 < C)
    (habs : ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H → ∀ m : ℕ, 1 ≤ m →
      ∀ (ψ : C(Plane, ℝ)) (Y : ℕ → Plane → ℝ) (A : ℝ), IsLocalConstant γ σ ν H m ψ Y A →
      ∀ (w : Plane → ℝ) (p : Plane → Plane),
        IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p →
        ∀ ρ ρ' : ℝ, 0 < ρ → ρ < ρ' → ρ' ≤ m →
          exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ)) ≤
            1 / 16 * exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ')) +
            C * A ^ 11 * (H / (ρ' - ρ)) * (1 + H / (ρ' - ρ)) ^ 2 *
              (H⁻¹ * ∫ x in openSquare 0 (2 * ρ'), w x ^ 2))
    {ν H : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) (hH : 1 ≤ H) {m : ℕ} (hm : 1 ≤ m) {ψ : C(Plane, ℝ)}
    {Y : ℕ → Plane → ℝ} {A : ℝ} (hconst : IsLocalConstant γ σ ν H m ψ Y A) {w : Plane → ℝ}
    {p : Plane → Plane}
    (hw : IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hρm : ρ' ≤ m) :
    ∫ x in openSquare 0 (2 * ρ), w x ^ 2 ≤
      16 * C * A ^ 11 * (H / (ρ' - ρ)) * (1 + H / (ρ' - ρ)) ^ 2 *
        ∫ x in openSquare 0 (2 * ρ'), w x ^ 2 := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hconst.1
  have hH0 : 0 < H := by linarith
  have hΔ : 0 < ρ' - ρ := by linarith
  set E : ℝ → ℝ := fun r => exitEnergy H⁻¹ ν w p (openSquare 0 (2 * r)) with hE
  set W : ℝ := ∫ x in openSquare 0 (2 * ρ'), w x ^ 2 with hW
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  set x : ℝ := H / (ρ' - ρ) with hx
  have hx0 : 0 ≤ x := by positivity
  set K : ℝ := C * A ^ 11 * x * (1 + x) ^ 2 * (H⁻¹ * W) with hK
  have hK0 : 0 ≤ K := by positivity
  have hsub : ∀ r : ℝ, r ≤ m → openSquare (0 : Plane) (2 * r) ⊆ openSquare 0 (2 * m) :=
    fun r hr y hy i => (hy i).trans_le (by linarith)
  have hwi : IntegrableOn (fun x => w x ^ 2) (openSquare 0 (2 * m)) := hw.memLp.integrable_sq
  have hei : IntegrableOn (fun x => H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) (openSquare 0 (2 * m)) :=
    (hwi.const_mul _).add ((hw.gradMemLp.integrable_norm_pow two_ne_zero).const_mul _)
  have he0 : ∀ y, 0 ≤ H⁻¹ * w y ^ 2 + ν * ‖p y‖ ^ 2 := fun y =>
    add_nonneg (mul_nonneg (inv_nonneg.2 hH0.le) (sq_nonneg _))
      (mul_nonneg hν.1.le (sq_nonneg _))
  have hmono : ∀ r, ρ ≤ r → r ≤ ρ' → E r ≤ E ρ' := by
    intro r _ hr
    refine setIntegral_mono_set (hei.mono_set (hsub ρ' hρm)) (.of_forall he0)
      (.of_forall fun y (hy : y ∈ openSquare 0 (2 * r)) i => (hy i).trans_le (by linarith))
  have h16 : E ρ ≤ 16 * K := by
    refine le_of_absorbing hρρ' hmono hK0 fun i => ?_
    set r : ℝ := ρ' - (ρ' - ρ) / 2 ^ i with hr
    set r' : ℝ := ρ' - (ρ' - ρ) / 2 ^ (i + 1) with hr'
    have hgap : r' - r = (ρ' - ρ) / 2 ^ (i + 1) := by
      rw [hr, hr', pow_succ]; field_simp; ring
    have hgap0 : 0 < r' - r := by rw [hgap]; positivity
    have h1 : ρ ≤ r := by
      have : (ρ' - ρ) / 2 ^ i ≤ ρ' - ρ := div_le_self hΔ.le (one_le_pow₀ one_le_two)
      rw [hr]; linarith
    have h2 : r' ≤ ρ' := by
      have : 0 ≤ (ρ' - ρ) / 2 ^ (i + 1) := by positivity
      rw [hr']; linarith
    have h := habs ν hν H hH m hm ψ Y A hconst w p hw r r' (hρ.trans_le h1) (by linarith)
      (h2.trans hρm)
    refine h.trans (add_le_add le_rfl ?_)
    have hHg : H / (r' - r) = 2 ^ (i + 1) * x := by
      rw [hgap, hx]; field_simp
    have h2i : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ one_le_two
    have hsq : (1 + 2 ^ (i + 1) * x) ^ 2 ≤ (2 ^ (i + 1)) ^ 2 * (1 + x) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_add, mul_one]
      linarith
    have hWr : ∫ y in openSquare 0 (2 * r'), w y ^ 2 ≤ W :=
      setIntegral_mono_set (hwi.mono_set (hsub ρ' hρm)) (.of_forall fun y => sq_nonneg _)
        (.of_forall fun y (hy : y ∈ openSquare 0 (2 * r')) j => (hy j).trans_le (by linarith))
    have h8 : (8 : ℝ) ^ (i + 1) = 2 ^ (i + 1) * (2 ^ (i + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      ring_nf
    have hW' : 0 ≤ ∫ y in openSquare 0 (2 * r'), w y ^ 2 := integral_nonneg fun y => sq_nonneg _
    rw [hHg, h8, hK]
    calc C * A ^ 11 * (2 ^ (i + 1) * x) * (1 + 2 ^ (i + 1) * x) ^ 2 *
          (H⁻¹ * ∫ y in openSquare 0 (2 * r'), w y ^ 2)
        ≤ C * A ^ 11 * (2 ^ (i + 1) * x) * ((2 ^ (i + 1)) ^ 2 * (1 + x) ^ 2) * (H⁻¹ * W) := by
          gcongr
      _ = _ := by ring
  have hlow : H⁻¹ * ∫ y in openSquare 0 (2 * ρ), w y ^ 2 ≤ E ρ := by
    have hρm' : ρ ≤ m := hρρ'.le.trans hρm
    rw [← integral_const_mul]
    refine integral_mono ((hwi.mono_set (hsub ρ hρm')).const_mul _) (hei.mono_set (hsub ρ hρm'))
      fun y => ?_
    exact le_add_of_nonneg_right (mul_nonneg hν.1.le (sq_nonneg _))
  refine le_of_mul_le_mul_left ((hlow.trans h16).trans_eq ?_) (inv_pos.2 hH0)
  rw [hK]; ring

end Squares

open Squares

/-- **The two iterations**, proof of Proposition 12.6. -/
theorem ExitDecay.proof : ExitDecay.Stmt := by
  intro γ hγ σ hσ n
  obtain ⟨C, hC, habs⟩ := ExitAbsorb.proof γ hγ σ hσ (1 / 16) ⟨by norm_num, by norm_num⟩
  set k : ℝ := 16 * C * (4 * n / 3) * (1 + 16 * n / 3) ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨16 * k ^ n + 1, by positivity, ?_⟩
  intro ν hν H hH m hm hHm ψ Y A hconst w p hw1 hw
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hconst.1
  have hH0 : 0 < H := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set X : ℝ := A ^ 11 * (H / m) with hX
  have hX0 : 0 ≤ X := by positivity
  set I : ℝ → ℝ := fun r => ∫ x in openSquare 0 (2 * r), w x ^ 2 with hI
  set δ : ℝ := 3 * m / (4 * n) with hδ
  set ρ : ℕ → ℝ := fun j => m / 4 + j * δ with hρ
  have hstep : ∀ j < n, I (ρ j) ≤ k * X * I (ρ (j + 1)) := by
    intro j hj
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hδ0 : 0 < δ := by positivity
    have hgap : ρ (j + 1) - ρ j = δ := by simp only [hρ]; push_cast; ring
    have hρ0 : 0 < ρ j := by
      have : 0 ≤ (j : ℝ) * δ := by positivity
      simp only [hρ]; linarith
    have hρm : ρ (j + 1) ≤ m := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
      have h2 := mul_le_mul_of_nonneg_right h1 hδ0.le
      have h3 : (n : ℝ) * δ = 3 * m / 4 := by rw [hδ]; field_simp
      simp only [hρ]; linarith
    have h := mass_step hC habs hν hH hm hconst hw hρ0 (by linarith) hρm
    rw [hgap] at h
    have hHδ : H / δ = 4 * n / 3 * (H / m) := by rw [hδ]; field_simp
    have hHm' : H / m ≤ 4 := (div_le_iff₀ hm0).2 hHm
    have hHδ' : H / δ ≤ 16 * n / 3 := by
      rw [hHδ]
      refine (mul_le_mul_of_nonneg_left hHm' (by positivity)).trans_eq (by ring)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _))
    have h1 : (1 + H / δ) ^ 2 ≤ (1 + 16 * n / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc 16 * C * A ^ 11 * (H / δ) * (1 + H / δ) ^ 2
        ≤ 16 * C * A ^ 11 * (H / δ) * (1 + 16 * n / 3) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * X := by rw [hHδ, hk, hX]; ring
  have hiter : ∀ j ≤ n, I (ρ 0) ≤ (k * X) ^ j * I (ρ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc ((k * X) ^ j)]
      exact mul_le_mul_of_nonneg_left (hstep j (by omega)) (pow_nonneg (mul_nonneg hk0 hX0) j)
  have hlast : I (ρ n) ≤ 4 * (m : ℝ) ^ 2 := by
    have hρn : ρ n ≤ m ∧ 0 ≤ ρ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · simp only [hρ, h0, Nat.cast_zero, zero_mul, add_zero]
        constructor <;> linarith
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h3 : (n : ℝ) * δ = 3 * m / 4 := by rw [hδ]; field_simp
        simp only [hρ, h3]
        constructor <;> linarith
    have hsub : openSquare (0 : Plane) (2 * ρ n) ⊆ openSquare 0 (2 * m) :=
      fun y hy i => (hy i).trans_le (by linarith [hρn.1])
    have hwi : IntegrableOn (fun x => w x ^ 2) (openSquare 0 (2 * m)) := hw.memLp.integrable_sq
    have h2m : (0 : ℝ) < 2 * m := by linarith
    have hfin : IsFiniteMeasure (volume.restrict (openSquare (0 : Plane) (2 * m))) :=
      InverseAsm.isFiniteMeasure_square 0 h2m
    refine (setIntegral_mono_set hwi (.of_forall fun x => sq_nonneg _)
      (.of_forall hsub)).trans ?_
    refine (integral_mono hwi (integrable_const (1 : ℝ)) fun x => ?_).trans_eq ?_
    · exact (sq_le_one_iff_abs_le_one _).2 (hw1 x)
    · rw [setIntegral_const, InverseAsm.volume_real_openSquare _ h2m, smul_eq_mul]
      ring
  have hm2 : (0 : ℝ) < m / 2 := by positivity
  have hρ0 : openSquare (0 : Plane) (m / 2) = openSquare 0 (2 * ρ 0) := by
    congr 1
    simp only [hρ, Nat.cast_zero, zero_mul, add_zero]
    ring
  rw [setAverage_eq, InverseAsm.volume_real_openSquare _ hm2, smul_eq_mul, hρ0]
  change ((m / 2 : ℝ) ^ 2)⁻¹ * I (ρ 0) ≤ _
  have h1 : I (ρ 0) ≤ (k * X) ^ n * (4 * (m : ℝ) ^ 2) :=
    (hiter n le_rfl).trans (mul_le_mul_of_nonneg_left hlast (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have e1 : ((m / 2 : ℝ) ^ 2)⁻¹ * ((k * X) ^ n * (4 * (m : ℝ) ^ 2)) = 16 * k ^ n * X ^ n := by
    rw [mul_pow]; field_simp; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hX0 _)

end PlanarASD
