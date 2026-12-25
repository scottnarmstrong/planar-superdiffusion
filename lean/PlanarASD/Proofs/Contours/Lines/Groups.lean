module

public import PlanarASD.Proofs.Contours.Lines.Boundary
public import PlanarASD.Proofs.Topology.CyclicOrder
public import PlanarASD.Statements.Contours.Curves

/-! Lemma 9.4, §9.3 (`CyclicNeighbours.Stmt`), from the order of the end points of disjoint curves
between two disks, `order_of_disjoint_curves`. The angles of the end points, seen from the centres
and measured from those of one curve, are in the same order on both squares, or in the reverse order
(`order_of_family`). The file `CurveGroups` uses this for the groups of curves. -/

public section

open Set Topology Real

namespace PlanarASD.CurveLines

variable {z z' : Plane} {l l' : ℝ}

lemma continuous_bd (z : Plane) (l : ℝ) : Continuous (bd z l) := by
  have h : Continuous supCos := by
    unfold supCos
    fun_prop
  have hc : Continuous circlePoint := by
    unfold circlePoint
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_cos
    · exact continuous_sin
  unfold bd
  exact continuous_const.add ((continuous_const.div h fun α => (supCos_pos α).ne').smul hc)

lemma circlePoint_add_int (α : ℝ) (k : ℤ) : circlePoint (α + k * (2 * π)) = circlePoint α := by
  simp only [circlePoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma bd_add_int (z : Plane) (l α : ℝ) (k : ℤ) : bd z l (α + k * (2 * π)) = bd z l α := by
  unfold bd supCos
  rw [circlePoint_add_int, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The angle `α - θ`, reduced to `[0, 2π)`. -/
@[expose] noncomputable def rel (θ α : ℝ) : ℝ := toIcoMod two_pi_pos 0 (α - θ)

lemma rel_mem (θ α : ℝ) : rel θ α ∈ Ico 0 (2 * π) := by
  have h := toIcoMod_mem_Ico two_pi_pos 0 (α - θ)
  rwa [zero_add] at h

lemma exists_rel (θ α : ℝ) : ∃ k : ℤ, θ + rel θ α = α + k * (2 * π) := by
  refine ⟨-toIcoDiv two_pi_pos 0 (α - θ), ?_⟩
  have h := self_sub_toIcoDiv_zsmul two_pi_pos 0 (α - θ)
  rw [rel, ← h, zsmul_eq_mul]
  push_cast
  ring

lemma bd_rel (z : Plane) (l θ α : ℝ) : bd z l (θ + rel θ α) = bd z l α := by
  obtain ⟨k, hk⟩ := exists_rel θ α
  rw [hk, bd_add_int]

lemma circlePoint_rel (θ α : ℝ) : circlePoint (θ + rel θ α) = circlePoint α := by
  obtain ⟨k, hk⟩ := exists_rel θ α
  rw [hk, circlePoint_add_int]

lemma rel_self (θ : ℝ) : rel θ θ = 0 := by
  rw [rel, sub_self]
  exact (toIcoMod_eq_self two_pi_pos).2 ⟨le_rfl, by simpa using two_pi_pos⟩

/-! ### The order of the end points -/

section Family

variable {ι : Type} {γ : ι → Set Plane} {x y : ι → Plane}

/-- The angles of the end points, measured from those of the curve `o`, are in the same order on
both squares, or in the reverse order. -/
lemma order_of_family (hl : 0 < l) (hl' : 0 < l')
    (hdisj : Disjoint (closedSquare z l) (closedSquare z' l'))
    (F : IsCurveFamily z z' l l' γ x y) (o : ι) {θ τ : ι → ℝ} (hx : ∀ j, x j = bd z l (θ j))
    (hy : ∀ j, y j = bd z' l' (τ j)) :
    (∀ i j, rel (θ o) (θ i) = rel (θ o) (θ j) → i = j) ∧
    (∀ i j, rel (τ o) (τ i) = rel (τ o) (τ j) → i = j) ∧
    (∀ j, j ≠ o → 0 < rel (θ o) (θ j)) ∧ (∀ j, j ≠ o → 0 < rel (τ o) (τ j)) ∧
    ((∀ i j, i ≠ o → j ≠ o → rel (θ o) (θ i) < rel (θ o) (θ j) →
        rel (τ o) (τ i) < rel (τ o) (τ j)) ∨
      (∀ i j, i ≠ o → j ≠ o → rel (θ o) (θ i) < rel (θ o) (θ j) →
        rel (τ o) (τ j) < rel (τ o) (τ i))) := by
  have xinj : ∀ i j, x i = x j → i = j := by
    intro i j h
    by_contra hij
    exact disjoint_left.1 (F.disjoint hij) (F.start_mem i).1 (h ▸ (F.start_mem j).1)
  have yinj : ∀ i j, y i = y j → i = j := by
    intro i j h
    by_contra hij
    exact disjoint_left.1 (F.disjoint hij) (F.end_mem i).1 (h ▸ (F.end_mem j).1)
  have inj1 : ∀ i j, rel (θ o) (θ i) = rel (θ o) (θ j) → i = j := by
    intro i j h
    refine xinj i j ?_
    rw [hx i, hx j, ← bd_rel z l (θ o) (θ i), h, bd_rel]
  have inj2 : ∀ i j, rel (τ o) (τ i) = rel (τ o) (τ j) → i = j := by
    intro i j h
    refine yinj i j ?_
    rw [hy i, hy j, ← bd_rel z' l' (τ o) (τ i), h, bd_rel]
  have pos1 : ∀ j, j ≠ o → 0 < rel (θ o) (θ j) := by
    intro j hj
    refine lt_of_le_of_ne (rel_mem _ _).1 fun h => hj (inj1 j o ?_)
    rw [← h, rel_self]
  have pos2 : ∀ j, j ≠ o → 0 < rel (τ o) (τ j) := by
    intro j hj
    refine lt_of_le_of_ne (rel_mem _ _).1 fun h => hj (inj2 j o ?_)
    rw [← h, rel_self]
  refine ⟨inj1, inj2, pos1, pos2, ?_⟩
  obtain ⟨Ψ, c1, c2, c3⟩ := exists_disk_chart hl z
  obtain ⟨Ψ', d1, d2, d3⟩ := exists_disk_chart hl' z'
  have hsep : ∀ w, ‖Ψ w‖ ≤ 1 → 1 < ‖Ψ' w‖ := by
    intro w hw
    refine lt_of_not_ge fun h => ?_
    exact disjoint_left.1 hdisj ((c1 w).1 hw) ((d1 w).1 h)
  have h1 : ∀ i, ∀ w ∈ γ i, 1 ≤ ‖Ψ w‖ := by
    intro i w hw
    refine le_of_not_gt fun h => ?_
    exact disjoint_left.1 (F.outside i) hw (Or.inl ((c2 w).1 h))
  have h2 : ∀ i, ∀ w ∈ γ i, 1 ≤ ‖Ψ' w‖ := by
    intro i w hw
    refine le_of_not_gt fun h => ?_
    exact disjoint_left.1 (F.outside i) hw (Or.inr ((d2 w).1 h))
  have h := order_of_disjoint_curves Ψ Ψ' hsep F.compact F.connected F.disjoint h1 h2
    (x := x) (y := y) (fun i => (F.start_mem i).1) (fun i => (F.end_mem i).1) o (φ := θ o)
    (φ' := τ o) (a := fun i => rel (θ o) (θ i)) (b := fun i => rel (τ o) (τ i))
    (by rw [hx o, c3]) (by rw [hy o, d3])
    (fun i => ⟨pos1 i i.2, (rel_mem _ _).2⟩)
    (fun i => by rw [hx, c3, circlePoint_rel])
    (fun i => ⟨pos2 i i.2, (rel_mem _ _).2⟩)
    (fun i => by rw [hy, d3, circlePoint_rel])
  rcases h with h | h
  · exact Or.inl fun i j hi hj => h ⟨i, hi⟩ ⟨j, hj⟩
  · exact Or.inr fun i j hi hj => h ⟨i, hi⟩ ⟨j, hj⟩

end Family

/-- The equation of the chord between two points of the unit circle, on the circle. -/
lemma chord_eq (φ b t : ℝ) :
    (circlePoint (φ + t) 0 - cos φ) * (sin (φ + b) - sin φ) -
        (circlePoint (φ + t) 1 - sin φ) * (cos (φ + b) - cos φ) =
      4 * sin (t / 2) * sin (b / 2) * sin ((b - t) / 2) := by
  have hc : ∀ s, cos (φ + s) - cos φ = -2 * sin (φ + s / 2) * sin (s / 2) := by
    intro s
    rw [cos_sub_cos]
    ring_nf
  have hs : ∀ s, sin (φ + s) - sin φ = 2 * sin (s / 2) * cos (φ + s / 2) := by
    intro s
    rw [sin_sub_sin]
    ring_nf
  have h2 : sin ((b - t) / 2) = sin (φ + b / 2) * cos (φ + t / 2) -
      cos (φ + b / 2) * sin (φ + t / 2) := by
    rw [← sin_sub]
    ring_nf
  have e0 : circlePoint (φ + t) 0 = cos (φ + t) := by simp [circlePoint]
  have e1 : circlePoint (φ + t) 1 = sin (φ + t) := by simp [circlePoint]
  rw [e0, e1, hc, hs, hc, hs, h2]
  ring

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines

/-- **Lemma 9.4**: neighbours arrive as neighbours. -/
theorem CyclicNeighbours.proof : CyclicNeighbours.Stmt := by
  intro z z' l l' hl hl' hdisj ι _ γ x y F i k hN
  rcases eq_or_ne i k with rfl | hik
  · refine ⟨{y i}, singleton_subset_iff.2 (F.end_mem i).2, isConnected_singleton, rfl, rfl, ?_⟩
    exact inter_subset_left.trans (singleton_subset_iff.2 (mem_insert _ _))
  choose θ hθ using fun j => exists_bd_eq (F.start_mem j).2
  choose τ hτ using fun j => exists_bd_eq (F.end_mem j).2
  obtain ⟨inj1, inj2, pos1, pos2, hord⟩ := order_of_family hl hl' hdisj F i hθ hτ
  set u : ι → ℝ := fun j => rel (θ i) (θ j) with hu
  set v : ι → ℝ := fun j => rel (τ i) (τ j) with hv
  obtain ⟨A, hAf, hAc, hAi, hAk, hAX⟩ := hN
  have notin : ∀ j, j ≠ i → j ≠ k → x j ∉ A := by
    intro j hji hjk h
    rcases hAX ⟨h, mem_range_self j⟩ with h' | h'
    · exact disjoint_left.1 (F.disjoint hji) (F.start_mem j).1 (h' ▸ (F.start_mem i).1)
    · exact disjoint_left.1 (F.disjoint hjk) (F.start_mem j).1
        ((mem_singleton_iff.1 h') ▸ (F.start_mem k).1)
  -- `x k` is extremal among the other points
  have ext1 : (∀ j, j ≠ i → j ≠ k → u k < u j) ∨ (∀ j, j ≠ i → j ≠ k → u j < u k) := by
    by_contra h
    rw [not_or] at h
    push Not at h
    obtain ⟨⟨j₁, h1i, h1k, h1⟩, ⟨j₂, h2i, h2k, h2⟩⟩ := h
    have l1 : u j₁ < u k := lt_of_le_of_ne h1 fun e => h1k (inj1 _ _ e)
    have l2 : u k < u j₂ := lt_of_le_of_ne h2 fun e => h2k (inj1 _ _ e.symm)
    obtain ⟨Ψ, c1, c2, c3⟩ := exists_disk_chart hl z
    set φ := θ i + u j₁ with hφ
    set b := u j₂ - u j₁ with hb
    set f : Plane → ℝ := fun w => (Ψ w 0 - cos φ) * (sin (φ + b) - sin φ) -
      (Ψ w 1 - sin φ) * (cos (φ + b) - cos φ) with hf
    have hfc : Continuous f := by
      have h0 : Continuous fun w => Ψ w 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp Ψ.continuous
      have h1 : Continuous fun w => Ψ w 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp Ψ.continuous
      exact ((h0.sub continuous_const).mul continuous_const).sub
        ((h1.sub continuous_const).mul continuous_const)
    have u1 : 0 < u j₁ := pos1 j₁ h1i
    have u2 : u j₂ < 2 * π := (rel_mem _ _).2
    have hb0 : 0 < b := by linarith
    have hb1 : b < 2 * π := by linarith
    have val : ∀ (w : Plane) (t : ℝ), Ψ w = circlePoint (φ + t) →
        f w = 4 * sin (t / 2) * sin (b / 2) * sin ((b - t) / 2) := by
      intro w t h
      simp only [hf, h]
      exact chord_eq φ b t
    have sb : 0 < sin (b / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have vi : f (x i) < 0 := by
      have e : Ψ (x i) = circlePoint (φ + (2 * π - u j₁)) := by
        rw [hθ, c3, show φ + (2 * π - u j₁) = θ i + ((1 : ℤ) : ℝ) * (2 * π) by
          rw [hφ]
          push_cast
          ring, circlePoint_add_int]
      rw [val _ _ e]
      have s1 : 0 < sin ((2 * π - u j₁) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : sin ((b - (2 * π - u j₁)) / 2) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos four_pos s1) sb) s2
    have vk : 0 < f (x k) := by
      have e : Ψ (x k) = circlePoint (φ + (u k - u j₁)) := by
        rw [hθ, c3, show φ + (u k - u j₁) = θ i + u k by rw [hφ]; ring]
        exact (circlePoint_rel _ _).symm
      rw [val _ _ e]
      have u3 : u k < 2 * π := (rel_mem _ _).2
      have s1 : 0 < sin ((u k - u j₁) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < sin ((b - (u k - u j₁)) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pos1 k hik.symm])
      exact mul_pos (mul_pos (mul_pos four_pos s1) sb) s2
    obtain ⟨w, hwA, hw0⟩ := hAc.isPreconnected.intermediate_value hAi hAk hfc.continuousOn
      ⟨vi.le, vk.le⟩
    -- a zero of `f` on the circle is one of the two points
    have hw1 : ‖Ψ w‖ = 1 := by
      have hwf := hAf hwA
      rw [mem_frontier_closedSquare_iff] at hwf
      refine le_antisymm ((c1 w).2 (mem_closedSquare_iff.2 hwf.le)) (not_lt.1 fun h => ?_)
      exact (mem_openSquare_iff.1 ((c2 w).1 h)).ne hwf
    obtain ⟨α, hα⟩ : ∃ α, w = bd z l α := exists_bd_eq (hAf hwA)
    set t := rel φ α with ht
    have e : Ψ w = circlePoint (φ + t) := by
      rw [hα, c3, ht, circlePoint_rel]
    rw [val w t e] at hw0
    have t0 : 0 ≤ t := (rel_mem _ _).1
    have t1 : t < 2 * π := (rel_mem _ _).2
    rcases mul_eq_zero.1 hw0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · have : t / 2 = 0 :=
            (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith)).1 h
          have ht0 : t = 0 := by linarith
          have : w = x j₁ := by
            rw [hα, hθ, ← bd_rel z l φ α, ← ht, ht0, add_zero, hφ]
            exact bd_rel _ _ _ _
          exact notin j₁ h1i h1k (this ▸ hwA)
      · exact sb.ne' h
    · have : (b - t) / 2 = 0 :=
        (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith [pi_pos])).1 h
      have htb : t = b := by linarith
      have : w = x j₂ := by
        rw [hα, hθ, ← bd_rel z l φ α, ← ht, htb, show φ + b = θ i + u j₂ by rw [hφ, hb]; ring]
        exact bd_rel _ _ _ _
      exact notin j₂ h2i h2k (this ▸ hwA)
  have ext2 : (∀ j, j ≠ i → j ≠ k → v k < v j) ∨ (∀ j, j ≠ i → j ≠ k → v j < v k) := by
    rcases hord with h | h <;> rcases ext1 with e | e
    · exact Or.inl fun j hi hk => h k j hik.symm hi (e j hi hk)
    · exact Or.inr fun j hi hk => h j k hi hik.symm (e j hi hk)
    · exact Or.inr fun j hi hk => h k j hik.symm hi (e j hi hk)
    · exact Or.inl fun j hi hk => h j k hi hik.symm (e j hi hk)
  -- the arc on the second square
  have vk0 : 0 < v k := pos2 k hik.symm
  have vk1 : v k < 2 * π := (rel_mem _ _).2
  have yv : ∀ j, y j = bd z' l' (τ i + v j) := fun j => by rw [hτ j, hv, bd_rel]
  have yi : y i = bd z' l' (τ i) := hτ i
  have yi2 : bd z' l' (τ i + 2 * π) = y i := by
    rw [yi, ← bd_add_int z' l' (τ i) 1, Int.cast_one, one_mul]
  have arc : ∀ a b : ℝ, a ≤ b → IsConnected (bd z' l' '' Icc a b) := fun a b hab =>
    (isConnected_Icc hab).image _ (continuous_bd z' l').continuousOn
  have sub : ∀ S : Set ℝ, bd z' l' '' S ⊆ frontier (closedSquare z' l') := by
    rintro S _ ⟨α, -, rfl⟩
    exact bd_mem_frontier hl' α
  have other : ∀ j α, y j = bd z' l' α → α ∈ Ico (τ i) (τ i + 2 * π) → α = τ i + v j := by
    intro j α h hα
    have hm : τ i + v j ∈ Ico (τ i) (τ i + 2 * π) :=
      ⟨le_add_of_nonneg_right (rel_mem _ _).1, add_lt_add_right (rel_mem _ _).2 _⟩
    exact bd_injOn hl' (τ i) hα hm (h.symm.trans (yv j))
  rcases ext2 with e | e
  · refine ⟨bd z' l' '' Icc (τ i) (τ i + v k), sub _, arc _ _ (le_add_of_nonneg_right vk0.le),
      ⟨τ i, left_mem_Icc.2 (le_add_of_nonneg_right vk0.le), yi.symm⟩,
      ⟨_, right_mem_Icc.2 (le_add_of_nonneg_right vk0.le), (yv k).symm⟩, ?_⟩
    rintro _ ⟨⟨α, hα, rfl⟩, j, hj⟩
    by_cases hji : j = i
    · exact Or.inl (by rw [← hj, hji])
    by_cases hjk : j = k
    · exact Or.inr (by rw [← hj, hjk]; rfl)
    have := other j α hj ⟨hα.1, hα.2.trans_lt (add_lt_add_right vk1 _)⟩
    have h1 := e j hji hjk
    linarith [hα.2]
  · have le2 : τ i + v k ≤ τ i + 2 * π := add_le_add_right vk1.le _
    refine ⟨bd z' l' '' Icc (τ i + v k) (τ i + 2 * π), sub _, arc _ _ le2,
      ⟨_, right_mem_Icc.2 le2, yi2⟩, ⟨_, left_mem_Icc.2 le2, (yv k).symm⟩, ?_⟩
    rintro _ ⟨⟨α, hα, rfl⟩, j, hj⟩
    by_cases hji : j = i
    · exact Or.inl (by rw [← hj, hji])
    by_cases hjk : j = k
    · exact Or.inr (by rw [← hj, hjk]; rfl)
    rcases hα.2.lt_or_eq with h | h
    · have := other j α hj ⟨(le_add_of_nonneg_right vk0.le).trans hα.1, h⟩
      have h1 := e j hji hjk
      linarith [hα.1]
    · rw [h, yi2] at hj
      exact absurd ((F.end_mem i).1) (disjoint_left.1 (F.disjoint hji) (hj ▸ (F.end_mem j).1))

end PlanarASD

end
