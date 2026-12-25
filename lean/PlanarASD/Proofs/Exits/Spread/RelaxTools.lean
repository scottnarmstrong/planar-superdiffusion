module

public import PlanarASD.Defs.Units
public import PlanarASD.Defs.Cells
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyFixed
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Fluctuations on small squares, the deterministic part

Tool for Lemma 13.2: if the norms of the
coarse-grained inverses of all mesh squares are bounded as in (13.8), then the numbers
`B_ν(S)` and `K_ν(S)` are bounded by geometric sums, and (5.13) gives (13.7). -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- The sum of the weights `(j + 1) 3^{-j} 3^{j/2}`, in place of the constant of the proof of Lemma
13.2. -/
noncomputable def weightSum : ℝ := ∑' j : ℕ, scaleWeight j * √(3 ^ j)

theorem summable_weight : Summable fun j : ℕ => scaleWeight j * √(3 ^ j) := by
  have h3 : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr : ‖√3 / 3‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one (by norm_num)]; exact h3
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)
  refine h.congr fun j => ?_
  have e : √((3 : ℝ) ^ j) = √3 ^ j := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √3 ^ j), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  rw [scaleWeight, e, div_pow, inv_pow]
  ring

theorem one_le_weightSum : 1 ≤ weightSum := by
  have h := summable_weight.le_tsum 0 fun j _ => by rw [scaleWeight]; positivity
  rw [weightSum]
  simpa [scaleWeight] using h

/-- A sum over the scales with the weights of (5.11). -/
theorem weighted_tsum_le {a : (j : ℕ) → (Fin 2 → Fin (3 ^ j)) → ℝ} {b : ℝ}
    (hs : Summable fun j : ℕ => scaleWeight j * ⨆ k, a j k)
    (ha : ∀ j k, a j k ≤ b * √(3 ^ j)) :
    ∑' j : ℕ, scaleWeight j * ⨆ k, a j k ≤ weightSum * b := by
  rw [weightSum, ← tsum_mul_right]
  refine hs.tsum_le_tsum (fun j => ?_) (summable_weight.mul_right b)
  have : Nonempty (Fin 2 → Fin (3 ^ j)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have h0 : 0 ≤ scaleWeight j := by rw [scaleWeight]; positivity
  calc _ ≤ scaleWeight j * (b * √(3 ^ j)) := mul_le_mul_of_nonneg_left (ciSup_le (ha j)) h0
    _ = _ := by ring

/-- The squares of `𝒟_j(S)` of a mesh square are mesh squares. -/
theorem subCentre_meshCentre (l : ℝ) (k : Fin 2 → ℤ) (j : ℕ) (i : Fin 2 → Fin (3 ^ j)) :
    subCentre (meshCentre l k) l (3 ^ j) i =
      meshCentre (l / 3 ^ j) fun a => 3 ^ j * k a + (i a : ℕ) := by
  ext a
  simp only [subCentre, meshCentre]
  push_cast
  field_simp
  ring

theorem subMesh_subset {l : ℝ} (hl : 0 < l) (k : Fin 2 → ℤ) (j : ℕ) (i : Fin 2 → Fin (3 ^ j)) :
    meshSquare (l / 3 ^ j) (fun a => 3 ^ j * k a + (i a : ℕ)) ⊆ meshSquare l k := by
  intro x hx
  rw [mem_meshSquare] at hx ⊢
  intro a
  obtain ⟨h1, h2⟩ := hx a
  push_cast at h1 h2
  have h3 : (0 : ℝ) < 3 ^ j := by positivity
  have h4 : ((i a : ℕ) : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast (i a).2
  have h5 : (0 : ℝ) ≤ ((i a : ℕ) : ℝ) := by positivity
  constructor
  · refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]
    nlinarith
  · refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    nlinarith

theorem isTriadic_div {l : ℝ} (hl : IsTriadic l) (j : ℕ) : IsTriadic (l / 3 ^ j) := by
  obtain ⟨n, rfl⟩ := hl
  exact ⟨n - j, by rw [zpow_sub₀ (by norm_num), zpow_natCast]⟩

/-- The geometric sums of the proof of Lemma 13.2. -/
theorem cellSumK_le {ν M : ℝ} (hν : 0 < ν) {f : Plane → ℝ} (hf : Continuous f) {G : ℝ → ℝ}
    (hG0 : ∀ l, 0 < l → 0 ≤ G l) (hG : ∀ l, 0 < l → ∀ j : ℕ, G (l / 3 ^ j) ≤ 3 ^ j * G l)
    (hgood : ∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → l ≤ 1 → meshSquare l k ⊆ closedSquare 0 M →
      coarseNorm (openSquare (meshCentre l k) l) ν f ≤ G l)
    {l : ℝ} {k : Fin 2 → ℤ} (hl : IsTriadic l) (hl1 : l ≤ 1)
    (hk : meshSquare l k ⊆ closedSquare 0 M) :
    cellSumK (meshCentre l k) l ν f ≤ weightSum ^ 2 * √(G l) := by
  have hsub : ∀ (l : ℝ) (k : Fin 2 → ℤ) (j : ℕ), IsTriadic l → l ≤ 1 → 0 < l →
      IsTriadic (l / 3 ^ j) ∧ l / 3 ^ j ≤ 1 ∧ √(G (l / 3 ^ j)) ≤ √(G l) * √(3 ^ j) := by
    intro l k j hl hl1 hl0
    refine ⟨isTriadic_div hl j, (div_le_self hl0.le (one_le_pow₀ (by norm_num))).trans hl1, ?_⟩
    rw [← Real.sqrt_mul (hG0 l hl0), mul_comm]
    exact Real.sqrt_le_sqrt (hG l hl0 j)
  have hB : ∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → l ≤ 1 → meshSquare l k ⊆ closedSquare 0 M →
      cellSumB (meshCentre l k) l ν f ≤ weightSum * √(G l) := by
    intro l k hl hl1 hk
    have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
    refine weighted_tsum_le (BKBounds.proof _ l ν hl0 hν f hf.continuousOn).1 fun j i => ?_
    obtain ⟨h1, h2, h3⟩ := hsub l k j hl hl1 hl0
    refine (Real.sqrt_le_sqrt ?_).trans h3
    rw [cell, subCentre_meshCentre]
    exact hgood _ _ h1 h2 ((subMesh_subset hl0 k j i).trans hk)
  have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  rw [pow_two, mul_assoc]
  refine weighted_tsum_le (BKBounds.proof _ l ν hl0 hν f hf.continuousOn).2.1 fun j i => ?_
  obtain ⟨h1, h2, h3⟩ := hsub l k j hl hl1 hl0
  rw [subCentre_meshCentre]
  refine (hB _ _ h1 h2 ((subMesh_subset hl0 k j i).trans hk)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (zero_le_one.trans one_le_weightSum)

/-- The square of (5.13) with integrals in place of means, proof of Lemma 13.2. -/
theorem relax_square {z : Plane} {l ν C K c θ T : ℝ} {g w : Plane → ℝ} {p : Plane → Plane}
    (hl : 0 < l) (hν : 0 < ν) (hT : 0 ≤ T) (hθ : 1 ≤ θ)
    (hcθ : c ≤ θ) (h1 : 2 * (C * l * K) ^ 2 ≤ c * θ * T)
    (h2 : 2 * (C * l ^ 2 * K ^ 2) ^ 2 ≤ c * θ ^ 2 * T ^ 2)
    (h : √(⨍ x in openSquare z l, (w x - ⨍ y in openSquare z l, w y) ^ 2) ≤
        C * l * K * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
        C * l ^ 2 * K ^ 2 * √(⨍ x in openSquare z l, g x ^ 2)) :
    ∫ x in openSquare z l, (w x - ⨍ y in openSquare z l, w y) ^ 2 ≤
      θ ^ 3 * (T * (ν * ∫ x in openSquare z l, ‖p x‖ ^ 2) +
        T ^ 2 * ∫ x in openSquare z l, g x ^ 2) := by
  generalize (⨍ y in openSquare z l, w y) = m at *
  simp only [setAverage_eq, InverseAsm.volume_real_openSquare z hl, smul_eq_mul] at h
  have i1 : 0 ≤ ∫ x in openSquare z l, (w x - m) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have i2 : 0 ≤ ∫ x in openSquare z l, ‖p x‖ ^ 2 := integral_nonneg fun x => by positivity
  have i3 : 0 ≤ ∫ x in openSquare z l, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  generalize (∫ x in openSquare z l, (w x - m) ^ 2) = I₁ at *
  generalize (∫ x in openSquare z l, ‖p x‖ ^ 2) = I₂ at *
  generalize (∫ x in openSquare z l, g x ^ 2) = I₃ at *
  set a := C * l * K
  set b := C * l ^ 2 * K ^ 2
  have hl2 : 0 < l ^ 2 := by positivity
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity)] at h3
  have h4 : (l ^ 2)⁻¹ * I₁ ≤ 2 * a ^ 2 * (ν * ((l ^ 2)⁻¹ * I₂)) + 2 * b ^ 2 * ((l ^ 2)⁻¹ * I₃) := by
    have e2 := Real.sq_sqrt (by positivity : 0 ≤ ν * ((l ^ 2)⁻¹ * I₂))
    have e3 := Real.sq_sqrt (by positivity : 0 ≤ (l ^ 2)⁻¹ * I₃)
    rw [← e2, ← e3]
    refine h3.trans ?_
    nlinarith [sq_nonneg (a * √(ν * ((l ^ 2)⁻¹ * I₂)) - b * √((l ^ 2)⁻¹ * I₃))]
  have h5 : I₁ ≤ 2 * a ^ 2 * (ν * I₂) + 2 * b ^ 2 * I₃ := by
    have := mul_le_mul_of_nonneg_left h4 hl2.le
    calc I₁ = l ^ 2 * ((l ^ 2)⁻¹ * I₁) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  have hθ0 : 0 < θ := by linarith
  have j1 : c * θ * T ≤ θ ^ 3 * T := by
    refine mul_le_mul_of_nonneg_right ?_ hT
    nlinarith [mul_le_mul_of_nonneg_right hcθ hθ0.le, mul_nonneg (sq_nonneg θ) (sub_nonneg.2 hθ)]
  have j2 : c * θ ^ 2 * T ^ 2 ≤ θ ^ 3 * T ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    nlinarith [mul_le_mul_of_nonneg_right hcθ (sq_nonneg θ)]
  calc I₁ ≤ _ := h5
    _ ≤ θ ^ 3 * T * (ν * I₂) + θ ^ 3 * T ^ 2 * I₃ :=
        add_le_add (mul_le_mul_of_nonneg_right (h1.trans j1) (by positivity))
          (mul_le_mul_of_nonneg_right (h2.trans j2) i3)
    _ = _ := by ring

/-- The minimum in (13.2) grows at most by the factor `N` if `l` is divided by `N`, proof of Lemma
13.2. -/
theorem min_div_le {a H σ l N : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hσ : σ ≤ 1)
    (hl : 0 < l) (hN : 1 ≤ N) :
    min a (H * (l / N) ^ (-σ)) ≤ N * min a (H * l ^ (-σ)) := by
  have hN0 : 0 < N := by linarith
  rw [mul_min_of_nonneg _ _ hN0.le]
  refine min_le_min (le_mul_of_one_le_left ha hN) ?_
  rw [Real.div_rpow hl.le hN0.le, Real.rpow_neg hN0.le, div_inv_eq_mul]
  have : N ^ σ ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN hσ
  calc H * (l ^ (-σ) * N ^ σ) ≤ H * (l ^ (-σ) * N) := by gcongr
    _ = _ := by ring

/-- (13.8) for all mesh squares gives (13.7) for `f` and for `-f`, proof of Lemma 13.2. The constant
is absolute. -/
theorem exists_relax_const : ∃ c : ℝ, 1 ≤ c ∧ ∀ (γ α ξ r ν : ℝ) (f : Plane → ℝ), 0 < r →
    0 < ν → timeGap γ α ≤ 1 → c ≤ r ^ (-(ξ / 3)) → Continuous f →
    (∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → l ≤ 1 →
      meshSquare l k ⊆ closedSquare 0 (2 * (r ^ 2)⁻¹) →
      coarseNorm (openSquare (meshCentre l k) l) ν f ≤
        r ^ (-(ξ / 3)) * min (r ^ (-γ)) (unitTime γ α r * l ^ (-timeGap γ α))) →
    RelaxesAt γ α ξ r ν f ∧ RelaxesAt γ α ξ r ν fun x => -f x := by
  obtain ⟨C, hC, hsrc⟩ := SourceOsc.proof
  have hS := one_le_weightSum
  set S := weightSum
  refine ⟨max 1 (2 * C ^ 2 * S ^ 8), le_max_left _ _,
    fun γ α ξ r ν f hr hν hσ hc hf hgood => ?_⟩
  set c := max 1 (2 * C ^ 2 * S ^ 8)
  set θ := r ^ (-(ξ / 3)) with hθ
  have hθ1 : 1 ≤ θ := (le_max_left _ _).trans hc
  have hθ0 : 0 < θ := by linarith
  have hθ3 : r ^ (-ξ) = θ ^ 3 := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
  have hH : 0 < unitTime γ α r := by rw [unitTime]; positivity
  set G : ℝ → ℝ := fun l => θ * min (r ^ (-γ)) (unitTime γ α r * l ^ (-timeGap γ α)) with hGdef
  have hG0 : ∀ l, 0 < l → 0 ≤ G l := fun l hl => by simp only [hGdef]; positivity
  have hG : ∀ l, 0 < l → ∀ j : ℕ, G (l / 3 ^ j) ≤ 3 ^ j * G l := fun l hl j => by
    simp only [hGdef]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (min_div_le (by positivity) hH.le hσ hl
      (one_le_pow₀ (by norm_num))) hθ0.le
  have main : ∀ f' : Plane → ℝ, Continuous f' → (∀ z l, 0 < l →
      cellSumK z l ν f' = cellSumK z l ν f) → RelaxesAt γ α ξ r ν f' := by
    intro f' hf' hKK l k hl hl1 hk g w p hg hw
    have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
    have hKb := cellSumK_le hν hf hG0 hG hgood hl hl1 hk
    have h := hsrc _ l ν hl0 hν f' g hf'.continuousOn hg w p hw
    rw [hKK _ _ hl0] at h
    have hK0 : 0 ≤ cellSumK (meshCentre l k) l ν f :=
      (Real.sqrt_nonneg _).trans ((BKBounds.proof _ l ν hl0 hν f hf.continuousOn).2.2.1.trans
        (BKBounds.proof _ l ν hl0 hν f hf.continuousOn).2.2.2.1)
    set K := cellSumK (meshCentre l k) l ν f
    have hT0 : 0 ≤ relaxTime γ α r l := by rw [relaxTime]; positivity
    have hK2 : l ^ 2 * K ^ 2 ≤ S ^ 4 * (θ * relaxTime γ α r l) := by
      calc l ^ 2 * K ^ 2 ≤ l ^ 2 * (S ^ 2 * √(G l)) ^ 2 := by gcongr
        _ = l ^ 2 * (S ^ 4 * G l) := by rw [mul_pow, Real.sq_sqrt (hG0 l hl0)]; ring
        _ = _ := by simp only [hGdef, relaxTime]; ring
    have hc2 : 2 * C ^ 2 * S ^ 8 ≤ c := le_max_right _ _
    have hS4 : S ^ 4 ≤ S ^ 8 := pow_le_pow_right₀ hS (by norm_num)
    rw [hθ3]
    generalize relaxTime γ α r l = T at *
    refine relax_square hl0 hν hT0 hθ1 hc ?_ ?_ h
    · calc 2 * (C * l * K) ^ 2 = 2 * C ^ 2 * (l ^ 2 * K ^ 2) := by ring
        _ ≤ 2 * C ^ 2 * (S ^ 4 * (θ * T)) := by gcongr
        _ ≤ 2 * C ^ 2 * (S ^ 8 * (θ * T)) := by gcongr
        _ = 2 * C ^ 2 * S ^ 8 * (θ * T) := by ring
        _ ≤ c * (θ * T) := by gcongr
        _ = _ := by ring
    · calc 2 * (C * l ^ 2 * K ^ 2) ^ 2 = 2 * C ^ 2 * (l ^ 2 * K ^ 2) ^ 2 := by ring
        _ ≤ 2 * C ^ 2 * (S ^ 4 * (θ * T)) ^ 2 := by gcongr
        _ = 2 * C ^ 2 * S ^ 8 * (θ ^ 2 * T ^ 2) := by ring
        _ ≤ c * (θ ^ 2 * T ^ 2) := by gcongr
        _ = _ := by ring
  exact ⟨main f hf fun _ _ _ => rfl, main _ hf.neg fun z l hl =>
    (BKBounds.proof z l ν hl hν f hf.continuousOn).2.2.2.2.2.2.2⟩

end PlanarASD.Spread
