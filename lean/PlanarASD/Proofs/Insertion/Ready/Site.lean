module

public import PlanarASD.Proofs.Insertion.Ready.Side
public import PlanarASD.Proofs.Insertion.Shores.Scales
public import PlanarASD.Proofs.Topology.Thresholds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! `ReadySite.Stmt`: a stable square which meets an accessible contour, at a height that is not
exceptional, has a ready site, proof of Proposition 10.1. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarASD.ReadyProof

/-- The ball of radius `2 c_*` around a point of `V` lies in `B`, Proposition 10.1. -/
private theorem ball_subset_rect {D : RareData} (hD : D.Valid) {x : Plane} (hx : x ∈ D.V) :
    ball x (2 * D.c) ⊆ D.B := by
  have hclosed : IsClosed D.B := by
    have e : D.B = ⋂ i, ({z : Plane | D.lo i ≤ z i} ∩ {z | z i ≤ D.hi i}) := by
      ext z
      simp only [RareData.B, closedRect, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [e]
    refine isClosed_iInter fun i => ?_
    have hc : Continuous fun z : Plane => z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hfr : ∀ z ∈ ball x (2 * D.c), z ∉ frontier D.B := by
    intro z hz h
    have := hD.far x hx z (Or.inl h)
    rw [mem_ball, dist_comm] at hz
    linarith
  have hx0 : x ∈ ball x (2 * D.c) := mem_ball_self (by linarith [hD.c_pos])
  have hint : ∀ z ∈ ball x (2 * D.c), z ∈ D.B → z ∈ interior D.B := by
    intro z hz hzB
    by_contra h
    exact hfr z hz ⟨subset_closure hzB, h⟩
  have h : ball x (2 * D.c) ⊆ interior D.B := by
    refine (convex_ball x (2 * D.c)).isPreconnected.subset_left_of_subset_union isOpen_interior
      hclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun z hz => ?_)
      ⟨x, hx0, hint x hx0 (hD.subset hx)⟩
    by_cases hzB : z ∈ D.B
    · exact Or.inl (hint z hz hzB)
    · exact Or.inr hzB
  exact h.trans interior_subset

private theorem isCompact_rect (D : RareData) : IsCompact D.B := by
  have e : D.B = (WithLp.toLp 2) '' Set.pi univ (fun i => Icc (D.lo i) (D.hi i)) := by
    ext z
    constructor
    · intro h
      exact ⟨fun i => z i, fun i _ => h i, rfl⟩
    · rintro ⟨u, hu, rfl⟩ i
      exact hu i (mem_univ i)
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- A point of the mesh square of side `L` has a point of the lattice `L₁ℤ²` in the square within
the distance `L₁`, proof of Proposition 10.1. -/
private theorem exists_lattice_point {L : ℝ} (hL : IsTriadic L) (hL0 : 0 < L) (hL1 : L < 1)
    {k : Fin 2 → ℤ} {x : Plane} (hx : x ∈ meshSquare L k) :
    ∃ y ∈ meshSquare L k ∩ siteLattice L, dist x y ≤ triadicFloor (L ^ (13 / 10 : ℝ)) := by
  have hpow : 0 < L ^ (13 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
  obtain ⟨h1, h2, h3⟩ := triadicFloor_spec hpow
  set l := triadicFloor (L ^ (13 / 10 : ℝ)) with hl
  obtain ⟨n₁, hn₁⟩ := h1
  obtain ⟨n, hn⟩ := hL
  have hl0 : 0 < l := by
    rw [hn₁]
    positivity
  have hlL : l ≤ L := by
    refine h2.trans ?_
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_ge hL0 hL1.le (by norm_num)
  have hnn : n₁ ≤ n := by
    rw [hn₁, hn] at hlL
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hlL
  set N : ℤ := 3 ^ (n - n₁).toNat with hN
  have hLN : L = l * N := by
    have e : ((N : ℤ) : ℝ) = (3 : ℝ) ^ (n - n₁) := by
      rw [hN]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hnn)]
    rw [e, hn₁, hn, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    ring
  set m : Fin 2 → ℤ := fun i => ⌊x i / l + 1 / 2⌋ with hm
  set y : Plane := WithLp.toLp 2 fun i => l * m i with hy
  have hyi : ∀ i, y i = l * m i := fun i => (rfl)
  have hxy : ∀ i, |x i - y i| ≤ l / 2 := by
    intro i
    have a1 := Int.floor_le (x i / l + 1 / 2)
    have a2 := Int.lt_floor_add_one (x i / l + 1 / 2)
    have e : l * (x i / l) = x i := mul_div_cancel₀ _ hl0.ne'
    have b1 := mul_le_mul_of_nonneg_left a1 hl0.le
    have b2 := mul_lt_mul_of_pos_left a2 hl0
    rw [mul_add, e] at b1 b2
    rw [hyi, abs_le, hm]
    constructor <;> simp only [] <;> linarith
  have hsq : y ∈ meshSquare L k := by
    intro i
    have hxi : |x i - L * (k i + 1 / 2)| ≤ L / 2 := hx i
    change |y i - L * (k i + 1 / 2)| ≤ L / 2
    rw [abs_le] at hxi ⊢
    have hxl : ((N * k i : ℤ) : ℝ) ≤ x i / l ∧ x i / l ≤ ((N * k i + N : ℤ) : ℝ) := by
      rw [le_div_iff₀ hl0, div_le_iff₀ hl0]
      push_cast
      have e1 : (N : ℝ) * k i * l = L * k i := by rw [hLN]; ring
      have e2 : ((N : ℝ) * k i + N) * l = L * k i + L := by rw [hLN]; ring
      constructor <;> linarith [hxi.1, hxi.2]
    have hm1 : N * k i ≤ m i := by
      rw [hm]
      exact Int.le_floor.2 (by linarith [hxl.1])
    have hm2 : m i ≤ N * k i + N := by
      rw [hm]
      refine Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)
      push_cast at hxl ⊢
      linarith [hxl.2]
    have c1 : L * k i ≤ y i := by
      rw [hyi]
      have : ((N * k i : ℤ) : ℝ) ≤ m i := by exact_mod_cast hm1
      have := mul_le_mul_of_nonneg_left this hl0.le
      push_cast at this
      have e1 : l * ((N : ℝ) * k i) = L * k i := by rw [hLN]; ring
      linarith
    have c2 : y i ≤ L * k i + L := by
      rw [hyi]
      have : (m i : ℝ) ≤ ((N * k i + N : ℤ) : ℝ) := by exact_mod_cast hm2
      have := mul_le_mul_of_nonneg_left this hl0.le
      push_cast at this
      have e1 : l * ((N : ℝ) * k i + N) = L * k i + L := by rw [hLN]; ring
      linarith
    constructor <;> linarith
  refine ⟨y, ⟨hsq, m, hyi⟩, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine (Real.sqrt_le_left hl0.le).2 ?_
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hxy 0) 2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) (hxy 1) 2
  rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg l]

private theorem rebase_neg (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) :
    rebase γ y R (-f) = -rebase γ y R f := by
  ext x
  change R ^ (-γ) * (-f (y + R • x) - -f y) = -(R ^ (-γ) * (f (y + R • x) - f y))
  ring

end PlanarASD.ReadyProof

namespace PlanarASD

open PlanarASD.ReadyProof

/-- Steps `u.ready.site` and `x.exceptional`, proof of Proposition 10.1. -/
theorem ReadySite.proof : ReadySite.Stmt := by
  intro φ μ _ _ _ γ hγ c₁ hc₁ d hd D hD ω hω β H hβγ hβ1
  have hγ0 : 0 < γ := hγ.1
  have hβ0 : 0 < β := by linarith
  have hζ0 : 0 < d.ζ := hd.zeta.1
  set K := max (16 / d.ζ) (max 4 (4 / D.c)) with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 4 _) (le_max_right _ _))
  obtain ⟨a₀, ha₀, hsc⟩ := ScalesOrder.proof γ hγ ω hω c₁ K hc₁ hK0
  set e := 13 / 10 * β - 6 / 5 * γ with he
  have he0 : 0 < e := by linarith
  have hω4 : 0 < ω / 4 := by linarith [hω.1]
  have hsmall : ∀ x C ε : ℝ, 0 < x → 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ),
      C * (a ^ (ω / 4)) ^ x ≤ ε := by
    intro x C ε hx hε
    have h := (Real.continuousAt_rpow_const 0 (ω / 4 * x)
      (Or.inr (mul_pos hω4 hx).le)).tendsto
    rw [Real.zero_rpow (mul_pos hω4 hx).ne'] at h
    have h2 := (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (ge_mem_nhds hε), self_mem_nhdsWithin] with a ha (ha0 : 0 < a)
    rwa [← Real.rpow_mul ha0.le]
  have hev := (hsmall e (max H 0) (d.ζ / 8) he0 (by linarith)).and
    (hsmall (1 / 10) 1 (1 / 4) (by norm_num) (by norm_num))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨min a₀ u, lt_min ha₀.1 hu, ?_⟩
  intro a hat ha Λ f Y h b Γ k L w hHol hacc hbh hexc hΓ hstab htyp
  have ha0 : 0 < a := by
    obtain ⟨n, hn⟩ := hat
    rw [hn]
    positivity
  have hw : 0 < w := mul_pos hc₁ (Real.rpow_pos_of_pos ha0 _)
  obtain ⟨x, hxS, hxΓ⟩ := hΓ
  have hxV : x ∈ D.V := hacc.subset hxΓ
  have hfx : f x = h := hacc.eq x hxΓ
  obtain ⟨-, hL1, hR'⟩ := hsc a ⟨ha0, ha.trans (min_le_left _ _)⟩
  obtain ⟨hHsmall, htenth⟩ := hsub ⟨ha0, ha.trans (min_le_right _ _)⟩
  have hLspec := triadicFloor_spec (Real.rpow_pos_of_pos ha0 (ω / 4))
  have hLt : IsTriadic L := hLspec.1
  have hL0 : 0 < L := by
    obtain ⟨n, hn⟩ := hLt
    rw [hn]
    positivity
  have hLa : L ≤ a ^ (ω / 4) := hLspec.2.1
  -- the lattice point and its typical radius
  obtain ⟨y, hy, hxy⟩ := exists_lattice_point hLt hL0 hL1 hxS
  obtain ⟨R, hR, htypR⟩ := htyp y hy
  obtain ⟨hRt, hRlo, hRhi⟩ := hR
  have hR0 : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hRlo
  obtain ⟨-, hKR, hKw, -, -⟩ := hR' R ⟨hRt, hRlo, hRhi⟩
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR0 _
  have hK1 : 16 / d.ζ ≤ K := le_max_left _ _
  have hK2 : 4 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 4 / D.c ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKR1 : K * R ≤ 1 := hKR.trans hL1.le
  have hR4 : 4 * R ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hK2 hR0.le) hKR1
  have hRc : 4 * R ≤ D.c := by
    have h1 := le_trans (mul_le_mul_of_nonneg_right hK3 hR0.le) hKR1
    rw [div_mul_eq_mul_div, div_le_one hD.c_pos] at h1
    exact h1
  have hwR : w ≤ d.ζ / 16 * R ^ γ := by
    have h1 := le_trans (mul_le_mul_of_nonneg_right hK1 hw.le) hKw
    rw [div_mul_eq_mul_div, div_le_iff₀ hζ0] at h1
    linarith
  -- the distance from the contour
  have hxyR : dist x y ≤ R / 4 := by
    have h1 : dist x y ≤ L ^ (13 / 10 : ℝ) :=
      hxy.trans (triadicFloor_spec (Real.rpow_pos_of_pos hL0 _)).2.1
    have h2 : L ^ (13 / 10 : ℝ) = L ^ (6 / 5 : ℝ) * L ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h3 : L ^ (1 / 10 : ℝ) ≤ 1 / 4 := by
      rw [one_mul] at htenth
      exact (Real.rpow_le_rpow hL0.le hLa (by norm_num)).trans htenth
    have h4 := mul_le_mul hRlo h3 (Real.rpow_nonneg hL0.le _) hR0.le
    linarith
  have hBx := ball_subset_rect hD hxV
  have hxB : x ∈ D.B := hD.subset hxV
  have hyB : y ∈ D.B := hBx (by
    rw [mem_ball, dist_comm]
    linarith [hD.c_pos])
  -- the value at the lattice point
  have hfy : |f y - h| ≤ d.ζ / 8 * R ^ γ := by
    have h1 := hHol y hyB x hxB
    rw [hfx] at h1
    have h2 : ‖y - x‖ ^ β ≤ L ^ (13 / 10 * β) := by
      rw [Real.rpow_mul hL0.le]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hβ0.le
      rw [← dist_eq_norm, dist_comm]
      exact hxy.trans (triadicFloor_spec (Real.rpow_pos_of_pos hL0 _)).2.1
    have h3 : L ^ (13 / 10 * β) = L ^ e * L ^ (6 / 5 * γ) := by
      rw [← Real.rpow_add hL0]
      congr 1
      rw [he]
      ring
    have h4 : L ^ (6 / 5 * γ) ≤ R ^ γ := by
      rw [Real.rpow_mul hL0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hRlo hγ0.le
    have h5 : max H 0 * L ^ e ≤ d.ζ / 8 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0.le hLa he0.le)
        (le_max_right _ _)) hHsmall
    calc |f y - h| ≤ H * ‖y - x‖ ^ β := h1
      _ ≤ max H 0 * ‖y - x‖ ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max H 0 * L ^ (13 / 10 * β) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max H 0 * L ^ e * L ^ (6 / 5 * γ) := by rw [h3, mul_assoc]
      _ ≤ d.ζ / 8 * R ^ γ :=
          mul_le_mul h5 h4 (Real.rpow_nonneg hL0.le _) (by linarith)
  have hbh' := abs_le.1 hbh
  have hnear : |f y - b| ≤ d.ζ / 4 * R ^ γ := by
    have h1 := abs_sub_le (f y) h b
    rw [abs_sub_comm h b] at h1
    have h2 : 0 ≤ d.ζ * R ^ γ := (mul_pos hζ0 hRγ).le
    linarith
  -- the site
  have hi : ((k, y, R) : Site) ∈ sites D.V L := ⟨⟨x, hxS, hxV⟩, hy, hRt, hRlo, hRhi⟩
  refine ⟨(k, y, R), hi, rfl, hstab, htypR, hnear, ?_⟩
  obtain ⟨hexc1, hexc2⟩ := hexc _ hi
  -- the access to `x`
  have hΔ : closedBall y R ∈ 𝓝 x := by
    refine mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rw [mem_ball]
    linarith
  obtain ⟨⟨zp, hzp, jp⟩, ⟨zq, hzq, jq⟩⟩ := hacc.access x hxΓ _ hΔ
  have hfar : ∀ p ∈ ({D.p, D.q} : Set Plane), 4 * R < dist p y := by
    intro p hp
    have h1 := hD.far x hxV p (Or.inr hp)
    have h2 := dist_triangle x y p
    rw [dist_comm p y]
    linarith [hD.c_pos]
  have hball : closedBall y (4 * R) ⊆ D.B := fun z hz => by
    refine hBx ?_
    have h1 := dist_triangle z y x
    rw [mem_closedBall] at hz
    rw [dist_comm y x] at h1
    rw [mem_ball]
    linarith [hD.c_pos]
  have hBc : IsCompact D.B := isCompact_rect D
  -- the side above
  have above : ∃ y₀, dist y₀ y ≤ R ∧ JoinedIn (D.B ∩ {z | b + w < f z}) D.p y₀ := by
    have hT := (Thresholds.proof Plane D.B {D.p} (closedBall y R) f hBc
      (map_continuous f).continuousOn ⟨D.p, rfl, zp, hzp, jp.symm.mono inter_subset_left⟩).1
    have h1 : h < threshold D.B {D.p} (closedBall y R) f :=
      (hT h).2 ⟨D.p, rfl, zp, hzp, jp.symm⟩
    have h2 : b + w < threshold D.B {D.p} (closedBall y R) f := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h1)] at hexc1
      linarith [hbh'.2]
    obtain ⟨p, hp, y₀, hy₀, j⟩ := (hT _).1 h2
    rw [mem_singleton_iff] at hp
    exact ⟨y₀, mem_closedBall.1 hy₀, hp ▸ j⟩
  -- the side below
  have below : ∃ y₀, dist y₀ y ≤ R ∧ JoinedIn (D.B ∩ {z | -b + w < (-f) z}) D.q y₀ := by
    have hT := (Thresholds.proof Plane D.B {D.q} (closedBall y R) (fun z => -f z) hBc
      (map_continuous f).neg.continuousOn ⟨D.q, rfl, zq, hzq, jq.symm.mono inter_subset_left⟩).1
    have hneg : thresholdBelow D.B {D.q} (closedBall y R) f =
        -threshold D.B {D.q} (closedBall y R) fun z => -f z := by
      unfold thresholdBelow threshold thresholdValues
      rw [Real.sInf_def]
      congr 2
      ext m
      rw [Set.mem_neg]
      refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
      have e : ⨅ t, -f (c t) = -⨆ t, f (c t) := by
        rw [iInf, Real.sInf_def, iSup]
        congr 2
        ext v
        simp only [Set.mem_neg, mem_range, neg_inj]
      rw [e]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    have jq' : JoinedIn (D.B ∩ {z | -h < -f z}) D.q zq := by
      refine jq.symm.mono fun z hz => ⟨hz.1, ?_⟩
      have h2 : f z < h := hz.2
      exact neg_lt_neg h2
    have h1 : -h < threshold D.B {D.q} (closedBall y R) fun z => -f z :=
      (hT _).2 ⟨D.q, rfl, zq, hzq, jq'⟩
    have h2 : -b + w < threshold D.B {D.q} (closedBall y R) fun z => -f z := by
      rw [hneg, sub_neg_eq_add, abs_of_pos (by linarith)] at hexc2
      linarith [hbh'.1]
    obtain ⟨p, hp, y₀, hy₀, j⟩ := (hT _).1 h2
    rw [mem_singleton_iff] at hp
    exact ⟨y₀, mem_closedBall.1 hy₀, hp ▸ j⟩
  obtain ⟨y₀, hy₀, jup⟩ := above
  obtain ⟨y₁, hy₁, jdown⟩ := below
  obtain ⟨q, hq, hqa, hqj⟩ := side hd hR0 hw htypR.entrance.1 htypR.holder hγ0.le hnear hwR jup
    hy₀ (hfar _ (Or.inl rfl)) hball
  have hent : EntersDisk d.ζ (rebase γ y R (-f)) := by
    rw [rebase_neg]
    exact htypR.entrance.2
  have hhol : ∀ z ∈ closedBall (0 : Plane) 2, ∀ z' ∈ closedBall (0 : Plane) 2,
      |rebase γ y R (-f) z - rebase γ y R (-f) z'| ≤ d.M₀ * ‖z - z'‖ ^ (γ / 2) := by
    intro z hz z' hz'
    rw [rebase_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm]
    exact htypR.holder z hz z' hz'
  have hnear' : |(-f) y - -b| ≤ d.ζ / 4 * R ^ γ := by
    rwa [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm]
  obtain ⟨q', hq', hqa', hqj'⟩ := side hd hR0 hw hent hhol hγ0.le hnear' hwR jdown hy₁
    (hfar _ (Or.inr rfl)) hball
  refine ⟨q, q', ⟨hq, hq'⟩, hqa, fun z hz => ?_, hqj, hqj'.mono fun z hz => ⟨⟨hz.1.1, ?_⟩, hz.2⟩⟩
  · have := hqa' z hz
    rw [ContinuousMap.neg_apply] at this
    linarith
  · have h1 : -b + w < -f z := hz.1.2
    change f z < b - w
    linarith

end PlanarASD
