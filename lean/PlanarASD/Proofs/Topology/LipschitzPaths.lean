module

public import PlanarASD.Statements.Background.Topology.Paths
import PlanarASD.Proofs.Topology.Continua
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lipschitz paths in a continuum that meets few mesh squares

Proof of `LipschitzPaths.Stmt` (proof of Proposition 7.1). A chain of mesh squares of side `r` from
`x` to `y` gives a sequence of points near `Γ` with steps of size at most `2r` and length at most
`⌈(M + 2) / r⌉`; its Lipschitz extension is run through at constant time steps, and a limit along an
ultrafilter lies in `Γ`.
-/

public section

open Set Filter Topology

namespace PlanarASD

private theorem mem_meshSquare_floor {r : ℝ} (hr : 0 < r) (z : Plane) :
    z ∈ meshSquare r (fun i => ⌊z i / r⌋) := by
  refine mem_meshSquare.2 fun i => ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (Int.floor_le (z i / r)) hr.le
    rwa [mul_div_cancel₀ _ hr.ne'] at this
  · have := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (z i / r)).le hr.le
    rwa [mul_div_cancel₀ _ hr.ne'] at this

private theorem isClosed_meshSquare (r : ℝ) (k : Fin 2 → ℤ) : IsClosed (meshSquare r k) := by
  have : meshSquare r k = ⋂ i, {x : Plane | |x i - meshCentre r k i| ≤ r / 2} := by
    ext x; simp [meshSquare, closedSquare]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le
    ((by fun_prop : Continuous fun x : Plane => |x i - meshCentre r k i|)) continuous_const

/-- A point of a mesh square of side `r` is within `r` of its centre. -/
private theorem dist_meshCentre_le {r : ℝ} (hr : 0 ≤ r) {k : Fin 2 → ℤ} {z : Plane}
    (hz : z ∈ meshSquare r k) : dist z (meshCentre r k) ≤ r := by
  have hc : ∀ i, |(z - meshCentre r k) i| ≤ r / 2 := fun i => by
    have e : (z - meshCentre r k) i = z i - meshCentre r k i := by simp
    rw [e]; exact hz i
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left hr]
  have s0 : ‖(z - meshCentre r k) 0‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
  have s1 : ‖(z - meshCentre r k) 1‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
  nlinarith

/-- Only finitely many mesh squares meet a bounded set. -/
private theorem finite_squares_meeting {Γ : Set Plane} (hΓ : Bornology.IsBounded Γ) {r : ℝ}
    (hr : 0 < r) : {k | (Γ ∩ meshSquare r k).Nonempty}.Finite := by
  obtain ⟨B, -, hB⟩ := hΓ.exists_pos_norm_le
  refine (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (⌊-B / r⌋ - 1) ⌊B / r⌋)
    fun _ => Set.finite_Icc _ _).subset ?_
  rintro k ⟨z, hz, hzk⟩ i -
  have h1 : |z i| ≤ B := by
    have := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hB z hz)
  have h2 := mem_meshSquare.1 hzk i
  have h3 : (k i : ℝ) ≤ B / r := by
    rw [le_div_iff₀ hr, mul_comm]; exact h2.1.trans (abs_le.1 h1).2
  have h4 : -B / r ≤ (k i : ℝ) + 1 := by
    rw [div_le_iff₀ hr, mul_comm]; exact (abs_le.1 h1).1.trans h2.2
  have h5 : ⌊-B / r⌋ ≤ k i + 1 := by
    exact Int.floor_le_iff.2 (by push_cast; linarith)
  exact ⟨by omega, Int.le_floor.2 h3⟩

/-- A chain of points from `x` to `y`, near `Γ`, with steps at most `2r` and at most `M / r + 2`
steps. -/
private theorem exists_chain {Γ : Set Plane} (hΓ : IsCompact Γ) (hΓc : IsPreconnected Γ) {M r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hcount : ({k | (Γ ∩ meshSquare r k).Nonempty}.ncard : ℝ) ≤ M / r)
    {x y : Plane} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    ∃ v : ℕ → Plane, v 0 = x ∧ (∀ i, ⌈(M + 2) / r⌉₊ ≤ i → v i = y) ∧
      (∀ i, dist (v i) (v (i + 1)) ≤ 2 * r) ∧ ∀ i, Metric.infDist (v i) Γ ≤ r := by
  classical
  have hfin := finite_squares_meeting hΓ.isBounded hr
  set t := hfin.toFinset with ht
  have htmem : ∀ k, k ∈ t ↔ (Γ ∩ meshSquare r k).Nonempty := fun k => by simp [ht]
  have hcard : (t.card : ℝ) ≤ M / r := by
    rwa [Set.ncard_eq_toFinset_card _ hfin] at hcount
  have hmem : ∀ z ∈ Γ, (fun i => ⌊z i / r⌋) ∈ t := fun z hz =>
    (htmem _).2 ⟨z, hz, mem_meshSquare_floor hr z⟩
  have hchain := reflTransGen_of_closed_cover hΓc t (fun k => meshSquare r k)
    (fun k _ => isClosed_meshSquare r k)
    (fun z hz => mem_iUnion₂.2 ⟨_, hmem z hz, mem_meshSquare_floor hr z⟩)
    (fun k hk => (htmem k).1 hk) _ (hmem x hx) _ (hmem y hy)
  let G : SimpleGraph t :=
    { Adj := fun a b => a ≠ b ∧ (Γ ∩ meshSquare r a.1 ∩ meshSquare r b.1).Nonempty
      symm := ⟨fun a b h => ⟨h.1.symm, by
        rw [inter_assoc, inter_comm (meshSquare r b.1), ← inter_assoc]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hreach : ∀ k, Relation.ReflTransGen
      (fun i j => i ∈ t ∧ j ∈ t ∧ (Γ ∩ meshSquare r i ∩ meshSquare r j).Nonempty)
      (fun i => ⌊x i / r⌋) k → ∀ hk : k ∈ t, G.Reachable ⟨_, hmem x hx⟩ ⟨k, hk⟩ := by
    intro k h
    induction h with
    | refl => exact fun _ => .refl _
    | @tail b c _ hbc ih =>
      intro hc
      refine (ih hbc.1).trans ?_
      by_cases hbc' : b = c
      · subst hbc'; exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨fun h => hbc' (Subtype.ext_iff.1 h), hbc.2.2⟩
  obtain ⟨p, hp⟩ := (hreach _ hchain (hmem y hy)).exists_isPath
  have hlen : p.length < t.card := by simpa using hp.length_lt
  let c : ℕ → Plane := fun i => meshCentre r (p.getVert i).1
  let v : ℕ → Plane := fun i => if i = 0 then x else if i ≤ p.length + 1 then c (i - 1) else y
  have hfar : ∀ i, p.length + 2 ≤ i → v i = y := fun i hi => by
    have h0 : i ≠ 0 := by omega
    have h1 : ¬ i ≤ p.length + 1 := by omega
    simp only [v, ite_eq_right h0, ite_eq_right h1]
  have hN : p.length + 2 ≤ ⌈(M + 2) / r⌉₊ := by
    have h1 : ((p.length + 1 : ℕ) : ℝ) ≤ M / r := le_trans (by exact_mod_cast hlen) hcard
    have h2 : (1 : ℝ) ≤ 1 / r := (one_le_div hr).2 hr1
    have h3 : ((p.length + 2 : ℕ) : ℝ) ≤ (M + 2) / r := by
      have e : (M + 2) / r = M / r + 1 / r + 1 / r := by ring
      push_cast at h1 ⊢
      linarith
    exact_mod_cast h3.trans (Nat.le_ceil _)
  have hsq : ∀ i, (Γ ∩ meshSquare r (p.getVert i).1).Nonempty := fun i =>
    (htmem _).1 (p.getVert i).2
  have hxc : dist x (c 0) ≤ r := by
    have : p.getVert 0 = ⟨_, hmem x hx⟩ := p.getVert_zero
    simp only [c, this]
    exact dist_meshCentre_le hr.le (mem_meshSquare_floor hr x)
  have hyc : dist (c p.length) y ≤ r := by
    have : p.getVert p.length = ⟨_, hmem y hy⟩ := p.getVert_length
    simp only [c, this, dist_comm _ y]
    exact dist_meshCentre_le hr.le (mem_meshSquare_floor hr y)
  have hcc : ∀ i < p.length, dist (c i) (c (i + 1)) ≤ 2 * r := fun i hi => by
    obtain ⟨z, ⟨-, hz1⟩, hz2⟩ := (p.adj_getVert_succ hi).2
    have h1 := dist_meshCentre_le hr.le hz1
    have h2 := dist_meshCentre_le hr.le hz2
    have := dist_triangle_left (c i) (c (i + 1)) z
    simp only [c] at this ⊢
    linarith
  refine ⟨v, rfl, fun i hi => hfar i (hN.trans hi), fun i => ?_, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · have e : v 1 = c 0 := by simp [v]
      rw [zero_add, e]
      change dist x (c 0) ≤ 2 * r
      linarith
    have hi0 : i ≠ 0 := by omega
    rcases lt_trichotomy i (p.length + 1) with h | h | h
    · have e1 : v i = c (i - 1) := by simp only [v, ite_eq_right hi0, ite_eq_left h.le]
      have e2 : v (i + 1) = c i := by
        simp only [v, ite_eq_right (Nat.succ_ne_zero i),
          ite_eq_left (show i + 1 ≤ p.length + 1 by omega), Nat.add_sub_cancel]
      have := hcc (i - 1) (by omega)
      rw [e1, e2]
      rwa [Nat.sub_add_cancel hi] at this
    · have e1 : v i = c p.length := by
        simp only [v, ite_eq_right hi0, ite_eq_left h.le]
        rw [h, Nat.add_sub_cancel]
      rw [e1, hfar (i + 1) (by omega)]
      linarith
    · rw [hfar i (by omega), hfar (i + 1) (by omega), dist_self]
      linarith
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · change Metric.infDist x Γ ≤ r
      rw [Metric.infDist_zero_of_mem hx]; exact hr.le
    have hi0 : i ≠ 0 := by omega
    by_cases h : i ≤ p.length + 1
    · have e1 : v i = c (i - 1) := by simp only [v, ite_eq_right hi0, ite_eq_left h]
      obtain ⟨z, hz, hzk⟩ := hsq (i - 1)
      rw [e1]
      refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_comm]
      exact dist_meshCentre_le hr.le hzk
    · rw [hfar i (by omega), Metric.infDist_zero_of_mem hy]; exact hr.le

/-- A Lipschitz path at constant time steps through a chain. -/
private theorem exists_lipschitz_of_chain {v : ℕ → Plane} {N : ℕ} (hN : 0 < N) {d : ℝ}
    (hd : ∀ i, dist (v i) (v (i + 1)) ≤ d) {L : NNReal} (hL : d * N ≤ L) :
    ∃ g : ℝ → Plane, LipschitzWith (2 * L) g ∧ ∀ i ≤ N, g ((i : ℝ) / N) = v i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : 0 ≤ d := dist_nonneg.trans (hd 0)
  have hsum : ∀ i j, i ≤ j → dist (v i) (v j) ≤ d * ((j : ℝ) - i) := by
    intro i j hij
    refine (dist_le_Ico_sum_dist v hij).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ d fun k _ => hd k).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij, mul_comm]
  have hdist : ∀ i j : ℕ, dist (v i) (v j) ≤ L * dist ((i : ℝ) / N) ((j : ℝ) / N) := by
    intro i j
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm, dist_comm ((i : ℝ) / N)]; exact this j i (le_of_not_ge hij)
    refine (hsum i j hij).trans ?_
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (by linarith) hN'.le)]
    calc d * ((j : ℝ) - i) = d * N * (((j : ℝ) - i) / N) := by field_simp
      _ ≤ L * (((j : ℝ) - i) / N) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) hN'.le)
  let S : Set ℝ := (fun i : ℕ => (i : ℝ) / N) '' Iic N
  let w : ℝ → Plane := fun s => v ⌊s * N⌋₊
  have hw : ∀ i : ℕ, w ((i : ℝ) / N) = v i := fun i => by
    simp only [w, div_mul_cancel₀ _ hN'.ne', Nat.floor_natCast]
  have hwS : ∀ k : Fin 2, LipschitzOnWith L (fun s => w s k) S := by
    intro k
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    have h1 : dist (w ((i : ℝ) / N) k) (w ((j : ℝ) / N) k) ≤ dist (v i) (v j) := by
      rw [hw, hw, dist_eq_norm, dist_eq_norm]
      have := PiLp.norm_apply_le (v i - v j) k
      simpa using this
    exact h1.trans (hdist i j)
  have hex := fun k => (hwS k).extend_real
  choose f hf hfS using hex
  refine ⟨fun s => WithLp.toLp 2 fun k => f k s, ?_, fun i hi => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    have hc : ∀ k : Fin 2, |f k s - f k s'| ≤ L * dist s s' := fun k => by
      have := (hf k).dist_le_mul s s'
      rwa [Real.dist_eq] at this
    have h0 : (0 : ℝ) ≤ L * dist s s' := mul_nonneg L.2 dist_nonneg
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by push_cast; positivity)]
    have s0 : ‖f 0 s - f 0 s'‖ ^ 2 ≤ (L * dist s s') ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
    have s1 : ‖f 1 s - f 1 s'‖ ^ 2 ≤ (L * dist s s') ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
    simp only [PiLp.sub_apply]
    push_cast
    nlinarith
  · have hmem : (i : ℝ) / N ∈ S := ⟨i, hi, rfl⟩
    ext k
    change f k ((i : ℝ) / N) = v i k
    rw [← hfS k hmem]
    exact congrArg (fun z : Plane => z k) (hw i)

/-- A compact connected set that meets few mesh squares contains a Lipschitz path between any two of
its points (proof of Proposition 7.1). -/
theorem LipschitzPaths.proof : LipschitzPaths.Stmt := by
  intro Γ hΓ hΓc M r hr hr0 hcount x hx y hy
  have hM : 0 ≤ M := by
    have h := (Nat.cast_nonneg (α := ℝ) _).trans (hcount 0)
    exact le_of_not_gt fun hM => (div_neg_of_neg_of_pos hM (hr 0)).not_ge h
  set L0 : NNReal := ⟨2 * M + 6, by linarith⟩ with hL0
  set C : ℝ := (2 * L0 : NNReal) / 2 + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have hstep : ∀ n, ∃ g : ℝ → Plane, LipschitzWith (2 * L0) g ∧ (r n ≤ 1 → g 0 = x ∧ g 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Metric.infDist (g t) Γ ≤ C * r n) := by
    intro n
    by_cases hn : r n ≤ 1
    swap
    · exact ⟨fun _ => x, LipschitzWith.const' x, fun h => absurd h hn⟩
    obtain ⟨v, hv0, hvN, hvd, hvΓ⟩ := exists_chain hΓ hΓc (hr n) hn (hcount n) hx hy
    set N := ⌈(M + 2) / r n⌉₊ with hNdef
    have hNr : (M + 2) / r n ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.2 (div_pos (by linarith) (hr n))
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hstepN : 2 * r n * N ≤ (L0 : ℝ) := by
      have h1 : (N : ℝ) ≤ (M + 2) / r n + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by linarith) (hr n).le)).le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * r n by linarith [hr n])
      have h3 : 2 * r n * ((M + 2) / r n + 1) = 2 * (M + 2) + 2 * r n := by
        have := (hr n).ne'
        field_simp
      change 2 * r n * N ≤ 2 * M + 6
      linarith
    obtain ⟨g, hg, hgv⟩ := exists_lipschitz_of_chain (v := v) hN hvd hstepN
    refine ⟨g, hg, fun _ => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · have := hgv 0 (Nat.zero_le _)
      rwa [Nat.cast_zero, zero_div, hv0] at this
    · have := hgv N le_rfl
      rwa [div_self hN'.ne', hvN N le_rfl] at this
    · set i := ⌊t * N⌋₊ with hi
      have htN : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
      have hiN : i ≤ N := by
        refine Nat.floor_le_of_le ?_
        exact mul_le_of_le_one_left hN'.le ht.2
      have hti : dist t ((i : ℝ) / N) ≤ r n / 2 := by
        have h1 : (i : ℝ) ≤ t * N := Nat.floor_le htN
        have h2 : t * N < i + 1 := Nat.lt_floor_add_one _
        have h3 : (i : ℝ) / N ≤ t := (div_le_iff₀ hN').2 h1
        have h4 : t - (i : ℝ) / N ≤ 1 / N := by
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']; linarith
        have h5 : 1 / (N : ℝ) ≤ r n / 2 := by
          rw [div_le_iff₀ hN']
          have h6 := (div_le_iff₀ (hr n)).1 hNr
          nlinarith [mul_comm (r n) (N : ℝ)]
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact h4.trans h5
      have h1 := hg.dist_le_mul t ((i : ℝ) / N)
      rw [hgv i hiN] at h1
      have h2 : Metric.infDist (g t) Γ ≤ Metric.infDist (v i) Γ + dist (g t) (v i) :=
        Metric.infDist_le_infDist_add_dist
      have h3 := mul_le_mul_of_nonneg_left hti (NNReal.coe_nonneg (2 * L0))
      have h4 : C * r n = ((2 * L0 : NNReal) : ℝ) * (r n / 2) + r n := by rw [hC]; ring
      linarith [hvΓ i]
  choose g hg hgx using hstep
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hr1 : ∀ᶠ n in (U : Filter ℕ), r n ≤ 1 :=
    hUle ((hr0.eventually_lt_const one_pos).mono fun _ h => h.le)
  have hlim : ∀ t, ∃ z, Tendsto (fun n => g n t) U (𝓝 z) := by
    intro t
    set R : ℝ := (2 * L0 : NNReal) * dist t 0 with hR
    have hmem : ∀ᶠ n in (U : Filter ℕ), g n t ∈ Metric.closedBall x R := hr1.mono fun n hn => by
      rw [Metric.mem_closedBall, ← (hgx n hn).1]
      exact (hg n).dist_le_mul t 0
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall x R).ultrafilter_le_nhds (U.map fun n => g n t)
      (le_principal_iff.2 hmem)
    exact ⟨z, hz⟩
  choose G hG using hlim
  have hGlip : LipschitzWith (2 * L0) G := LipschitzWith.of_dist_le_mul fun s t =>
    le_of_tendsto ((hG s).dist (hG t)) (Eventually.of_forall fun n => (hg n).dist_le_mul s t)
  have hGx : G 0 = x := tendsto_nhds_unique (hG 0)
    (tendsto_const_nhds.congr' (hr1.mono fun n hn => (hgx n hn).1.symm))
  have hGy : G 1 = y := tendsto_nhds_unique (hG 1)
    (tendsto_const_nhds.congr' (hr1.mono fun n hn => (hgx n hn).2.1.symm))
  refine ⟨G, 2 * L0, hGlip, hGx, hGy, fun s hs => ?_⟩
  have h1 : Tendsto (fun n => Metric.infDist (g n s) Γ) U (𝓝 (Metric.infDist (G s) Γ)) :=
    ((Metric.continuous_infDist_pt Γ).tendsto _).comp (hG s)
  have h2 : Tendsto (fun n => C * r n) U (𝓝 (C * 0)) := (hr0.mono_left hUle).const_mul C
  rw [mul_zero] at h2
  have h3 : Metric.infDist (G s) Γ ≤ 0 :=
    le_of_tendsto_of_tendsto h1 h2 (hr1.mono fun n hn => (hgx n hn).2.2 s hs)
  have h4 : Metric.infDist (G s) Γ = 0 := le_antisymm h3 Metric.infDist_nonneg
  exact (hΓ.isClosed.mem_iff_infDist_zero ⟨x, hx⟩).2 h4

end PlanarASD
