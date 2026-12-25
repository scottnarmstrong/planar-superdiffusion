module

public import PlanarASD.Proofs.Density.RandomTime.KilledTime
public import PlanarASD.Statements.Density.RandomTime
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.SquareStep
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Density.Squares.Bound
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Process.ExitTimes

/-! # The recursion for the density at the random times

Proof of `DensityRecursion.Stmt`, proof of Lemma 12.8: the limit of large squares
and the mean over the position of the grid. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

open RandomTime Whole InverseAsm

namespace RandomTime

variable {ν : ℝ} {ψ : Plane → ℝ} {P : Kernel Plane Path} {U V : Set Plane} {x : Plane}
  {p q q' : ℝ → Plane → Plane → ℝ} {θ : Measure ℝ≥0}

/-- The density of the killed particle grows with the square. -/
theorem killedTime_mono [IsProbabilityMeasure θ] {q q' : ℝ → Plane → ℝ} (hU : IsOpen U)
    (hV : IsOpen V) (h : U ⊆ V) (hq : IsKilledDensity ν ψ P U x q)
    (hq' : IsKilledDensity ν ψ P V x q') (hθ : θ {0} = 0) :
    killedTime q θ ≤ᵐ[volume] killedTime q' θ := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
    (measurable_killedTime hU hq hθ).aemeasurable fun A hA _ => ?_
  rw [setLIntegral_killedTime hU hq hθ hA, setLIntegral_killedTime hV hq' hθ hA]
  refine lintegral_mono fun t => ?_
  rw [killedLaw_apply t x hA, killedLaw_apply t x hA]
  exact measure_mono (inter_subset_inter_right _ (stays_mono h t))

theorem killedTime_le {q : ℝ → Plane → ℝ} (hθ : θ {0} = 0)
    (h : ∀ t, 0 < t → ∀ y, q t y ≤ p t x y) (y : Plane) :
    killedTime q θ y ≤ timeDensity p θ x y := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  exact ENNReal.ofReal_le_ofReal (h t (NNReal.coe_pos.2 ht) y)

/-- The squares of side `3^{m+1} - 1` around the starting point. -/
noncomputable abbrev innerSquare (x : Plane) (m : ℕ) : Set Plane := openSquare x (3 ^ (m + 1) - 1)

theorem innerSquare_mono (x : Plane) : Monotone (innerSquare x) := by
  intro m n h y hy i
  refine (hy i).trans_le ?_
  have : (3 : ℝ) ^ (m + 1) ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem iUnion_stays_inner (x : Plane) (t : ℝ≥0) : ⋃ m, stays (innerSquare x m) t = univ := by
  refine eq_univ_of_univ_subset ?_
  rw [← iUnion_stays_openSquare t]
  refine iUnion_subset fun n => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((n : ℝ) + 2 * ‖x‖ + 1) (by norm_num : (1 : ℝ) < 3)
  refine (stays_mono (V := innerSquare x m) ?_ t).trans
    (subset_iUnion (fun m => stays (innerSquare x m) t) m)
  intro y hy i
  have h1 := hy i
  have h2 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [PiLp.zero_apply, sub_zero] at h1
  have h4 : |y i - x i| ≤ |y i| + |x i| := abs_sub _ _
  linarith

/-- `u_k^Λ` increases to `u_k`, proof of Lemma 12.8. -/
theorem lintegral_sq_le_of_inner [IsProbabilityMeasure θ] (hP : IsDiffusion ν ψ P)
    (hp : IsTransitionDensity P p) (hθ : θ {0} = 0) {v : ℕ → ℝ → Plane → ℝ}
    (hv : ∀ m, IsKilledDensity ν ψ P (innerSquare x m) x (v m)) {B : ℝ≥0∞}
    (hB : ∀ m, ∫⁻ y, killedTime (v m) θ y ^ 2 ≤ B) : ∫⁻ y, timeDensity p θ x y ^ 2 ≤ B := by
  have hO : ∀ m, IsOpen (innerSquare x m) := fun m => InverseAsm.isOpen_openSquare _ _
  have hm : ∀ m, Measurable (killedTime (v m) θ) := fun m => measurable_killedTime (hO m) (hv m) hθ
  have hmono : ∀ m, ∀ᵐ y, killedTime (v m) θ y ≤ killedTime (v m.succ) θ y := fun m =>
    killedTime_mono (hO _) (hO _) (innerSquare_mono x m.le_succ) (hv _) (hv _) hθ
  have htm : Measurable fun y => timeDensity p θ x y :=
    (measurable_timeDensity hp hθ).comp (measurable_const.prodMk measurable_id)
  have hsup : (fun y => ⨆ m, killedTime (v m) θ y) =ᵐ[volume] fun y => timeDensity p θ x y := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (Measurable.iSup hm).aemeasurable
      htm.aemeasurable fun A hA _ => ?_
    rw [lintegral_iSup_ae hm fun m => ae_restrict_of_ae (hmono m),
      setLIntegral_timeDensity hp hθ x hA]
    simp only [fun m => setLIntegral_killedTime (hO m) (hv m) hθ hA]
    have := hP.isMarkovKernel
    rw [← lintegral_iSup]
    · refine lintegral_congr fun t => ?_
      simp only [killedLaw_apply t x hA]
      have hmo : Monotone fun m => (fun ω : Path => ω t) ⁻¹' A ∩ stays (innerSquare x m) t :=
        fun a b h => inter_subset_inter_right _ (stays_mono (innerSquare_mono x h) t)
      rw [← hmo.measure_iUnion, ← inter_iUnion, iUnion_stays_inner, inter_univ]
      rfl
    · exact fun m => (measurable_killedLaw (hO m) hA).comp (measurable_id.prodMk measurable_const)
    · intro a b h t
      simp only [killedLaw_apply t x hA]
      exact measure_mono (inter_subset_inter_right _ (stays_mono (innerSquare_mono x h) t))
  have e : ∫⁻ y, timeDensity p θ x y ^ 2 = ∫⁻ y, ⨆ m, killedTime (v m) θ y ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsup] with y hy
    rw [← hy]
    exact Monotone.map_iSup_of_continuousAt (f := fun a : ℝ≥0∞ => a ^ 2)
      (ENNReal.continuous_pow 2).continuousAt (fun a b h => pow_le_pow_left₀ zero_le h 2) (by simp)
  rw [e, lintegral_iSup_ae (fun m => (hm m).pow_const 2) fun m => (hmono m).mono fun y hy =>
    pow_le_pow_left₀ zero_le hy 2]
  exact iSup_le hB

/-! ## The mean over the position of the grid -/

theorem setLIntegral_translate (c : Plane) (l : ℝ) {G : Plane → ℝ≥0∞} :
    ∫⁻ a in openSquare 0 l, G (a + c) = ∫⁻ a in openSquare c l, G a := by
  have h := (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) G (openSquare c l)
  rw [← h]
  congr 2
  ext a
  simp [openSquare]

theorem sum_grid_le (z : Plane) (m : ℕ) (G : Plane → ℝ≥0∞) :
    ∑ k, ∫⁻ a in openSquare 0 1, G (a + subCentre z (3 ^ m) (3 ^ m) k) ≤ ∫⁻ a, G a := by
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have e : ∀ k, openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1 = cell z (3 ^ m) m k := fun k => by
    rw [cell, div_self h3.ne']
  simp only [setLIntegral_translate, e]
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion
    (fun k => measurableSet_cell k) fun k k' h => cell_disjoint h3 h]
  exact setLIntegral_le_lintegral _ _

/-- The squares of side one that contain a given point, proof of Lemma 12.8. -/
theorem lintegral_grid_weight {γ : ℝ} (hν : 0 < ν) (hγ : γ ∈ Ioo (0 : ℝ) 1) (f : C(Plane, ℝ))
    {u : Plane → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ z, localBound ν 1 γ (localGap γ) z f ^ (4 / cellPower γ) * ∫⁻ y in openSquare z 1, u y ≤
      ∫⁻ y, originWeight γ ν (recentre y f) * u y := by
  have hσ : 0 ≤ γ / 2 + localGap γ := by linarith [hγ.1, localGap_pos hγ]
  obtain ⟨hA, hA'⟩ := LocalBoundMeasurable.proof ν 1 γ (localGap γ) hν one_pos hσ
  have hW : Measurable fun z => localBound ν 1 γ (localGap γ) z f ^ (4 / cellPower γ) :=
    (hA.comp (measurable_id.prodMk measurable_const)).pow_const _
  set W := fun z => localBound ν 1 γ (localGap γ) z f ^ (4 / cellPower γ) with hWdef
  have hS : MeasurableSet {r : Plane × Plane | r.2 ∈ openSquare r.1 1} := by
    have e : {r : Plane × Plane | r.2 ∈ openSquare r.1 1} =
        (fun r : Plane × Plane => r.2 - r.1) ⁻¹' openSquare 0 1 := by
      ext r; simp [openSquare]
    rw [e]
    exact (measurable_snd.sub measurable_fst) (InverseAsm.measurableSet_openSquare 0 1)
  have h1 : ∀ z, W z * ∫⁻ y in openSquare z 1, u y =
      ∫⁻ y, {r : Plane × Plane | r.2 ∈ openSquare r.1 1}.indicator
        (fun r => W r.1 * u r.2) (z, y) := by
    intro z
    rw [← lintegral_const_mul _ hu, ← lintegral_indicator (InverseAsm.measurableSet_openSquare z 1)]
    rfl
  refine (lintegral_congr h1).trans_le ?_
  rw [lintegral_lintegral_swap
      (f := fun z y => {r : Plane × Plane | r.2 ∈ openSquare r.1 1}.indicator
    (fun r => W r.1 * u r.2) (z, y)) (((hW.comp measurable_fst).mul
      (hu.comp measurable_snd)).indicator hS).aemeasurable]
  refine lintegral_mono fun y => ?_
  have h2 : ∀ z, {r : Plane × Plane | r.2 ∈ openSquare r.1 1}.indicator
      (fun r => W r.1 * u r.2) (z, y) = (openSquare y 1).indicator W z * u y := by
    intro z
    have e : y ∈ openSquare z 1 ↔ z ∈ openSquare y 1 :=
      forall_congr' fun i => by rw [abs_sub_comm]
    by_cases h : z ∈ openSquare y 1
    · rw [indicator_of_mem h, indicator_of_mem (show (z, y) ∈
        {r : Plane × Plane | r.2 ∈ openSquare r.1 1} from e.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show (z, y) ∉
        {r : Plane × Plane | r.2 ∈ openSquare r.1 1} from fun h' => h (e.1 h')), zero_mul]
  simp only [h2]
  rw [lintegral_mul_const _ (hW.indicator (InverseAsm.measurableSet_openSquare y 1)),
    lintegral_indicator (InverseAsm.measurableSet_openSquare y 1), ← setLIntegral_translate]
  refine mul_le_mul_left ?_ _
  refine le_trans (le_of_eq (lintegral_congr fun a => ?_))
    (lintegral_mono_set (openSquare_subset_closed 0 1))
  rw [hWdef]
  change localBound ν 1 γ (localGap γ) (a + y) f ^ _ = _
  rw [(hA' f a).1 y, add_comm]

end RandomTime

theorem DensityRecursion.proof : DensityRecursion.Stmt := by
  obtain ⟨C₁, hC₁, h⟩ := exists_square_step
  refine ⟨C₁, hC₁, fun γ hγ κ hκ => ?_⟩
  obtain ⟨C, hC, h⟩ := h γ hγ κ hκ
  refine ⟨C, hC, fun ν lam ψ P p x θ _ hν hψ hP hp hlam hθ => ?_⟩
  have := hP.isMarkovKernel
  have hlam0 : 0 < lam := by linarith
  have := isProbabilityMeasure_expTime hlam0
  have hκ0 := hκ.1
  have hθ' : ((expTime lam).conv θ) {0} = 0 := conv_zero_left expTime_zero
  set U := fun y => timeDensity p ((expTime lam).conv θ) x y with hU
  have hUm : Measurable U :=
    (measurable_timeDensity hp hθ').comp (measurable_const.prodMk measurable_id)
  by_cases hF : ∫⁻ y, timeDensity p θ x y ^ 2 = ⊤
  · rw [hF, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]
    exact le_top
  have hside : ∀ m : ℕ, (2 : ℝ) ≤ 3 ^ (m + 1) - 1 := fun m => by
    have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have hv : ∀ m, ∃ q, IsKilledDensity ν ψ P (innerSquare x m) x q ∧
      ∀ t, 0 < t → ∀ y, q t y ≤ p t x y := fun m =>
    KilledDensity.proof ν _ ψ P p x x hν hψ hP hp (by linarith [hside m]) fun i => by
      rw [sub_self, abs_zero]; linarith [hside m]
  choose v hv _ using hv
  refine lintegral_sq_le_of_inner hP hp hθ' hv fun m => ?_
  set c := ENNReal.ofReal (C * lam ^ (2 / cellPower γ))
  set G : Plane → ℝ≥0∞ := fun z =>
    localBound ν 1 γ (localGap γ) z ψ ^ (4 / cellPower γ) * ∫⁻ y in openSquare z 1, U y with hG
  -- one position of the grid
  have hone : ∀ a ∈ openSquare 0 1, ∫⁻ y, killedTime (v m) ((expTime lam).conv θ) y ^ 2 ≤
      ENNReal.ofReal (C₁ * κ) * (∫⁻ y, timeDensity p θ x y ^ 2) +
        ∑ k, c * G (a + subCentre x (3 ^ (m + 1)) (3 ^ (m + 1)) k) := by
    intro a ha
    have ha' : ∀ i, |a i| < 1 / 2 := fun i => by simpa using ha i
    have hsub : innerSquare x m ⊆ openSquare (a + x) (3 ^ (m + 1)) := fun y hy i => by
      have h1 := hy i
      have h2 : y i - (a + x) i = (y i - x i) - a i := by rw [PiLp.add_apply]; ring
      rw [h2]
      have h3 := abs_sub (y i - x i) (a i)
      linarith [ha' i]
    have hx : x ∈ innerSquare x m := fun i => by
      rw [sub_self, abs_zero]; linarith [hside m]
    obtain ⟨q, hq, hqp⟩ := KilledDensity.proof ν (3 ^ (m + 1)) ψ P p (a + x) x hν hψ hP hp
      (by positivity) (hsub hx)
    have h1 : ∫⁻ y, killedTime q θ y ^ 2 ≤ ∫⁻ y, timeDensity p θ x y ^ 2 :=
      lintegral_mono fun y => pow_le_pow_left₀ zero_le (killedTime_le hθ hqp y) 2
    have h2 := h ν lam ψ P (a + x) x (m + 1) q θ hν hψ hP hlam hθ (hsub hx) hq
      (h1.trans_lt (lt_top_iff_ne_top.2 hF))
    have h3 := killedTime_mono (InverseAsm.isOpen_openSquare _ _)
      (InverseAsm.isOpen_openSquare _ _) hsub (hv m) hq hθ'
    refine (lintegral_mono_ae (h3.mono fun y hy => pow_le_pow_left₀ zero_le hy 2)).trans
      (h2.trans (add_le_add (mul_le_mul_right h1 _) (Finset.sum_le_sum fun k _ => ?_)))
    refine mul_le_mul_right ?_ _
    rw [Squares.subCentre_add]
    exact mul_le_mul_right (lintegral_mono fun y => killedTime_le hθ' hqp y) _
  -- the mean over the position
  have hσ : 0 ≤ γ / 2 + localGap γ := by linarith [hγ.1, localGap_pos hγ]
  have hGm : Measurable G := by
    refine Measurable.mul (((LocalBoundMeasurable.proof ν 1 γ (localGap γ) hν one_pos hσ).1.comp
      (measurable_id.prodMk measurable_const)).pow_const _) ?_
    have hS : MeasurableSet {r : Plane × Plane | r.2 ∈ openSquare r.1 1} := by
      have e : {r : Plane × Plane | r.2 ∈ openSquare r.1 1} =
          (fun r : Plane × Plane => r.2 - r.1) ⁻¹' openSquare 0 1 := by
        ext r; simp [openSquare]
      rw [e]
      exact (measurable_snd.sub measurable_fst) (InverseAsm.measurableSet_openSquare 0 1)
    have h1 := Measurable.lintegral_prod_right' (ν := volume)
      ((hUm.comp measurable_snd).indicator hS)
    convert h1 using 1
    funext z
    rw [← lintegral_indicator (InverseAsm.measurableSet_openSquare z 1)]
    rfl
  have hvol : volume (openSquare 0 1) = 1 := by
    rw [InverseAsm.volume_openSquare 0 one_pos]; simp
  have hmean : ∀ B : ℝ≥0∞, ∫⁻ _ in openSquare 0 1, B = B := fun B => by
    rw [setLIntegral_const, hvol, mul_one]
  have hint := setLIntegral_mono' (μ := volume) (InverseAsm.measurableSet_openSquare 0 1) hone
  have hGk : ∀ k, Measurable fun a => c * G (a + subCentre x (3 ^ (m + 1)) (3 ^ (m + 1)) k) :=
    fun k => (hGm.comp (measurable_id.add_const _)).const_mul c
  rw [hmean, lintegral_add_left measurable_const, hmean, lintegral_finsetSum _ fun k _ => hGk k]
    at hint
  refine hint.trans (add_le_add le_rfl ?_)
  calc ∑ k, ∫⁻ a in openSquare 0 1, c * G (a + subCentre x (3 ^ (m + 1)) (3 ^ (m + 1)) k)
      = c * ∑ k, ∫⁻ a in openSquare 0 1, G (a + subCentre x (3 ^ (m + 1)) (3 ^ (m + 1)) k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ =>
          lintegral_const_mul _ (hGm.comp (measurable_id.add_const _))
    _ ≤ c * ∫⁻ z, G z := mul_le_mul_right (sum_grid_le _ _ _) _
    _ ≤ _ := mul_le_mul_right (lintegral_grid_weight hν hγ ψ hUm) _

end PlanarASD
