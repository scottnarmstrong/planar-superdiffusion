module

public import PlanarASD.Proofs.Contours.Lines.CurveGroups
public import PlanarASD.Proofs.Contours.Lines.GroupSum
public import PlanarASD.Proofs.Topology.Continua

/-! The levels of one pair of squares, proof of Proposition 9.2: a level along which `ψ` varies by
more than `d` between the squares `S` and `S'` has a compact connected curve from `∂S` to `∂S'`
(`exists_cut`); the curves fall into groups, and each group of levels has a small diameter,
(9.11). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.CurveLines

/-- The levels `t`, along which `v` varies by less than `δ`, with a compact connected part of the
level set that meets both squares and carries a difference of `ψ` larger than `d`. -/
@[expose] def pairLevels (u v ψ : Plane → ℝ) (Q S S' : Set Plane) (δ d : ℝ) : Set ℝ :=
  {t | (∀ Γ ⊆ Q, IsPreconnected Γ → (∀ x ∈ Γ, u x = t) → ∀ x ∈ Γ, ∀ y ∈ Γ, v y - v x < δ) ∧
    ∃ Γ ⊆ Q, IsCompact Γ ∧ IsPreconnected Γ ∧ (∀ x ∈ Γ, u x = t) ∧
      ∃ x ∈ Γ ∩ S, ∃ x' ∈ Γ ∩ S', d < ψ x - ψ x'}

/-- The measure of the levels of one pair of squares, (9.12), proof of Proposition 9.2. -/
lemma volume_pair {z c c' : Plane} {a ρ θ s β ν d CY CG CL S2 N2 A : ℝ} {u v ψ Uc : Plane → ℝ}
    {gc : Plane → Plane} (a0 : 0 < a) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (θ0 : 0 < θ) (θρ : θ ≤ ρ)
    (hs : 1 / 2 < s) (hβ : 0 < β) (hν : ν ∈ Ioc (0 : ℝ) 1) (d0 : 0 < d) (hCY : 0 ≤ CY)
    (hCG : 0 < CG) (hCL : 0 ≤ CL) (S20 : 0 ≤ S2) (N20 : 0 ≤ N2)
    (hu : ContDiffOn ℝ 2 u (openSquare z 1)) (hv : ContDiffOn ℝ 2 v (openSquare z 1))
    (hcr : ∀ x ∈ openSquare z 1, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x))
    (hψ : IsHolderOnSquare β A z ψ) (small : max A 0 * (2 * ρ) ^ β ≤ d / 4)
    (gcc : Continuous gc) (eU : ∀ x ∈ closedSquare z (1 - a), Uc x = u x)
    (eg : ∀ x ∈ closedSquare z (1 - a), gc x = ∇ u x)
    (young : ∀ (lo hi G : ℝ) (w w' g : ℝ → ℝ), lo < hi → ContinuousOn w' (Icc lo hi) →
      (∀ t ∈ Icc lo hi, HasDerivWithinAt w (w' t) (Icc lo hi) t) →
      (∀ t ∈ Icc lo hi, ∀ t' ∈ Icc lo hi, |g t - g t'| ≤ G * |t - t'| ^ β) →
      ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
        ENNReal.ofReal (|∫ t in x..y, (g t - g x) * w' t| ^ 2) ≤
          ENNReal.ofReal (CY * G ^ 2 * (hi - lo) ^ (2 * s + 2 * β - 1)) *
            lineSeminormSq s (Icc lo hi) w)
    (groups : ∀ (z z' : Plane) (l θ : ℝ), 0 < θ → θ ≤ l →
      Disjoint (closedSquare z l) (closedSquare z' l) →
      ∀ (ι : Type) [Finite ι] (γ : ι → Set Plane) (x y : ι → Plane), IsCurveFamily z z' l l γ x y →
        ∃ (n : ℕ) (g : ι → Fin n) (I I' : Fin n → AxisSegment), (n : ℝ) ≤ CG * (l / θ) ∧
          IsGrouping z l θ x g I ∧ IsGrouping z' l θ y g I')
    (good : GoodSquare z a ρ s (3 * (CL * N2) / ρ) (3 * S2 / ρ) Uc gc c)
    (good' : GoodSquare z a ρ s (3 * (CL * N2) / ρ) (3 * S2 / ρ) Uc gc c') :
    volume (pairLevels u v ψ (innerSquare z a) (closedSquare c ρ) (closedSquare c' ρ)
        (√(ν * S2)) d) ≤
      ENNReal.ofReal (2 * (2 / d *
        (2 * (√CY * max A 0 * √(12 * CG * CL)) * θ ^ (s + β - 1) * √N2 +
          (16 + 2 * CG) * √(ν * S2) / θ))) := by
  set δ := √(ν * S2) with hδd
  have δ0 : 0 ≤ δ := Real.sqrt_nonneg _
  set K := √CY * max A 0 * √(12 * CG * CL) with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ max A 0 := le_max_right _ _
    positivity
  set Bd := 2 / d * (2 * K * θ ^ (s + β - 1) * √N2 + (16 + 2 * CG) * δ / θ) with hBd
  have Bd0 : 0 ≤ Bd := by
    have := Real.rpow_nonneg θ0.le (s + β - 1)
    positivity
  have θ1 : θ ≤ 1 := θρ.trans ρ1
  have Qa_sub : innerSquare z a ⊆ openSquare z 1 := fun x hx i => (hx i).trans_lt (by linarith)
  have R_sub1 : closedSquare z (1 - a) ⊆ closedSquare z 1 :=
    fun x hx i => (hx i).trans (by linarith)
  have near := near_square (d := d) hβ.le ρ0.le hψ (good.sub.trans R_sub1) small
  have near' := near_square (d := d) hβ.le ρ0.le hψ (good'.sub.trans R_sub1) small
  have uQa : ContinuousOn u (innerSquare z a) := hu.continuousOn.mono Qa_sub
  have Qac : IsCompact (innerSquare z a) := isCompact_square _ _
  set E := pairLevels u v ψ (innerSquare z a) (closedSquare c ρ) (closedSquare c' ρ) δ d with hE
  have bdd : Bornology.IsBounded E := by
    refine (Qac.image_of_continuousOn uQa).isBounded.subset ?_
    rintro t ⟨-, Γ, hΓ, -, -, hΓt, x, hx, -⟩
    exact ⟨x, hΓ hx.1, hΓt x hx.1⟩
  refine volume_le_of_groups bdd (n₀ := CG * (ρ / θ)) (by positivity) fun F hF => ?_
  rcases F.eq_empty_or_nonempty with hFe | ⟨t0, ht0⟩
  · subst hFe
    exact ⟨0, fun i => absurd i.2 (Finset.notMem_empty _), fun _ => 0, by
      rw [Nat.cast_zero]; positivity, fun j => le_rfl,
      fun i => absurd i.2 (Finset.notMem_empty _), by simpa using Bd0⟩
  -- the two squares are disjoint
  have disj : Disjoint (closedSquare c ρ) (closedSquare c' ρ) := by
    obtain ⟨-, Γ, -, -, -, -, x, hx, x', hx', hxx⟩ := hF ht0
    refine disjoint_left.2 fun w hw hw' => ?_
    have h1 := (abs_le.1 (near x hx.2 w hw)).2
    have h2 := (abs_le.1 (near' w hw' x' hx'.2)).2
    linarith
  -- one curve for each level
  have data : ∀ t : F, ∃ (γ : Set Plane) (X Y : Plane), IsCompact γ ∧ IsPreconnected γ ∧
      (∀ x ∈ γ, u x = t) ∧ Disjoint γ (openSquare c ρ ∪ openSquare c' ρ) ∧
      X ∈ γ ∩ frontier (closedSquare c ρ) ∧ Y ∈ γ ∩ frontier (closedSquare c' ρ) ∧
      d / 2 ≤ ψ X - ψ Y ∧ |v X - v Y| ≤ δ := by
    rintro ⟨t, ht⟩
    obtain ⟨htv, Γ, hΓ, hΓc, hΓp, hΓt, x, hx, x', hx', hxx⟩ := hF ht
    obtain ⟨γ, hγ, hγc, hγn, hγ1, hγ2, ⟨X, hX⟩, ⟨Y, hY⟩⟩ :=
      exists_cut hΓc hΓp (isClosed_closedSquare _ _) (isClosed_closedSquare _ _) disj
        ⟨x, hx⟩ ⟨x', hx'⟩
    rw [interior_closedSquare] at hγ1 hγ2
    have fr : ∀ (c w : Plane), w ∈ γ → w ∈ closedSquare c ρ → Disjoint γ (openSquare c ρ) →
        w ∈ frontier (closedSquare c ρ) := by
      intro c w h1 h2 h3
      rw [(isClosed_closedSquare c ρ).frontier_eq, interior_closedSquare]
      exact ⟨h2, disjoint_left.1 h3 h1⟩
    refine ⟨γ, X, Y, hγc, hγn.isPreconnected, fun w hw => hΓt w (hγ hw),
      disjoint_union_right.2 ⟨hγ1, hγ2⟩, ⟨hX.1, fr _ _ hX.1 hX.2 hγ1⟩,
      ⟨hY.1, fr _ _ hY.1 hY.2 hγ2⟩, ?_, ?_⟩
    · have h1 := (abs_le.1 (near x hx.2 X hX.2)).2
      have h2 := (abs_le.1 (near' Y hY.2 x' hx'.2)).2
      linarith
    · have h1 := htv Γ hΓ hΓp hΓt X (hγ hX.1) Y (hγ hY.1)
      have h2 := htv Γ hΓ hΓp hΓt Y (hγ hY.1) X (hγ hX.1)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  choose γ X Y γc γp γu γo hX hY hψXY hvXY using data
  have fam : IsCurveFamily c c' ρ ρ γ X Y := by
    refine ⟨γc, γp, fun i j hij => ?_, γo, hX, hY⟩
    refine disjoint_left.2 fun w hw hw' => hij (Subtype.ext ?_)
    rw [← γu i w hw, γu j w hw']
  obtain ⟨n, g, J, J', hn, hJ, hJ'⟩ := groups c c' ρ θ θ0 θρ disj F γ X Y fam
  obtain ⟨R, R0, inc, Rsum⟩ := grouping a0 ρ0 θ0 hs hβ hν hCY hCG.le hCL S20 N20 hu hv hcr hψ
    gcc eU eg young good hn g J X hJ
  obtain ⟨R', R0', inc', Rsum'⟩ := grouping a0 ρ0 θ0 hs hβ hν hCY hCG.le hCL S20 N20 hu hv hcr hψ
    gcc eU eg young good' hn g J' Y hJ'
  rw [← hK, ← hδd] at Rsum Rsum'
  refine ⟨n, g, fun j => 2 / d * (R j + R' j + 2 * δ), hn, fun j => ?_, fun i j hij => ?_, ?_⟩
  · have := R0 j
    have := R0' j
    positivity
  · have h1 := inc i j hij
    have h2 := inc' i j hij
    have uX : ∀ i, u (X i) = i := fun i => γu i _ (hX i).1
    have uY : ∀ i, u (Y i) = i := fun i => γu i _ (hY i).1
    rw [uX, uX] at h1
    rw [uY, uY] at h2
    have e : (ψ (X i) - ψ (Y i)) * ((j : ℝ) - i) =
        (v (Y j) - v (Y i) - ψ (Y i) * ((j : ℝ) - i)) -
        (v (X j) - v (X i) - ψ (X i) * ((j : ℝ) - i)) +
        (v (X j) - v (Y j)) - (v (X i) - v (Y i)) := by ring
    have h3 : d / 2 * |(i : ℝ) - j| ≤ R (g i) + R' (g i) + 2 * δ := by
      calc d / 2 * |(i : ℝ) - j| ≤ |ψ (X i) - ψ (Y i)| * |(j : ℝ) - i| := by
            rw [abs_sub_comm (i : ℝ)]
            exact mul_le_mul_of_nonneg_right ((hψXY i).trans (le_abs_self _)) (abs_nonneg _)
        _ = |(ψ (X i) - ψ (Y i)) * ((j : ℝ) - i)| := (abs_mul _ _).symm
        _ ≤ _ := by
            rw [e]
            have v1 := abs_le.1 (hvXY i)
            have v2 := abs_le.1 (hvXY j)
            have w1 := abs_le.1 h1
            have w2 := abs_le.1 h2
            rw [abs_le]
            constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, w1.1, w1.2, w2.1, w2.2]
    change _ ≤ 2 / d * (R (g i) + R' (g i) + 2 * δ)
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith
  · rw [← Finset.mul_sum, hBd]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two d0.le)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1 : (n : ℝ) * (2 * δ) ≤ 2 * CG * δ / θ := by
      have h2 : (n : ℝ) ≤ CG / θ := by
        refine hn.trans ?_
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right θ0]
        exact (mul_le_mul_of_nonneg_left ρ1 hCG.le).trans_eq (mul_one _)
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      ring
    have h3 : 16 * δ ≤ 16 * δ / θ := by
      rw [le_div_iff₀ θ0]
      exact mul_le_of_le_one_right (by positivity) θ1
    have h4 : (16 + 2 * CG) * δ / θ = 16 * δ / θ + 2 * CG * δ / θ := by ring
    linarith

end PlanarASD.CurveLines

end
