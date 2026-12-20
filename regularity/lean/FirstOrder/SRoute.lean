import FirstOrder.SReserve

/-! Separated address routes realized by three colors of radial homotheties. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric FiniteOrderTools.Assembly

variable {n : ℕ} {I D : Type} {Q : I × D → ℝ}

private theorem translation_allowed (k : Fin 3) :
    Address.Allowed (Address.Phase.translation k) := by
  unfold Address.Phase.translation
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Each node uses the same unscaled radius as the input slot, multiplied
by its radial address. The two clearance bounds give separation at both ends. -/
private theorem phase_link (hQ : ∀ s, 1 ≤ Q s) (e : E n) (he : ‖e‖ = 1)
    (δ : I → ℝ) (hd : ∀ i, 0 < δ i) (hd1 : ∀ i, δ i ≤ 1)
    (actors : ∀ h, Address.Allowed h → ∃ A : Local.Actor n I,
      ∀ i x, x ∈ closedBall (0 : E n) 2 → A.toPerm i x = radius (δ i) h • x)
    {a : Address.Addresses D} (μ : I × D → ℝ) (hp : ∀ s, 0 < μ s)
    (hb : ∀ s, μ s * Q s ≤ δ s.1 * Address.clearance (a.old s.2) / 16)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in cofinite, μ s * Q s ≤ ε)
    (r : Address.Phase a) :
    Link Q (located e δ (fun t => r.pos t 0) μ)
      (located e δ (fun t => r.pos t (r.len t)) μ) := by
  have hm0 (s : I × D) : 0 ≤ μ s * Q s :=
    mul_nonneg (hp s).le (zero_le_one.trans (hQ s))
  have hm1 (s : I × D) : μ s * Q s ≤ 1 := by
    have hc := mul_le_one₀ (hd1 s.1) (Address.clearance_pos (a.old s.2)).le
      (Address.clearance_small _)
    linarith only [hb s, hc]
  let t : Track n I D Q := {
    len := fun s => r.len s.2
    c := fun s j => radius (δ s.1) (r.pos s.2 j) • e
    l := fun s j => radius (δ s.1) (r.pos s.2 j) * μ s
    pos := fun s _ => mul_pos (radius_pos _ _) (hp s)
    sep := by
      intro i u v j k hj hk hne
      have h := r.spaced u v j k hj hk hne
      have h' := r.spaced v u k j hk hj (Ne.symm hne)
      rw [abs_sub_comm] at h'
      refine (radius_disjoint he (hd i) (hd1 i) (Address.clearance_pos _)
        (Address.clearance_small _) (Address.clearance_pos _) (Address.clearance_small _)
        h h').mono (closedBall_subset_closedBall ?_) (closedBall_subset_closedBall ?_)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb (i,u)) (radius_pos _ _).le
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb (i,v)) (radius_pos _ _).le
    bdd := by
      intro s j hj
      have hr := radius_le_one (hd s.1).le (r.bounded s.2 j hj).1
      rw [norm_smul, Real.norm_of_nonneg (radius_pos _ _).le, he, mul_one, mul_assoc]
      linarith only [hr, mul_le_one₀ hr (hm0 s) (hm1 s)]
    small := by
      intro ε hε
      filter_upwards [hs ε hε] with s h
      intro j hj
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (hm0 s)
        (radius_le_one (hd s.1).le (r.bounded s.2 j hj).1)).trans h
  }
  let color : (I × D) × ℕ → Fin 3 := fun z => r.color (z.1.2,z.2)
  let act : Fin 3 → Local.Actor n I := fun k => (actors _ (translation_allowed k)).choose
  have hm : Moves t color act := by
    intro s j hj y hy
    have hball : t.c s j + t.l s j • y ∈ closedBall (0 : E n) 2 := by
      rw [mem_closedBall, dist_zero_right]
      apply (norm_add_le _ _).trans
      rw [norm_smul (t.l s j) y, Real.norm_of_nonneg (t.pos s j).le]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (t.pos s j).le)).trans
        (t.bdd s j hj.le)
    have hstep : r.pos s.2 (j+1) - r.pos s.2 j =
        Address.Phase.translation (color (s,j)) := r.one_move (s.2,j) hj
    have ha := (actors _ (translation_allowed (color (s,j)))).choose_spec s.1 _ hball
    refine ha.trans ?_
    dsimp only [t]
    rw [sub_eq_iff_eq_add'.mp hstep, radius_add, smul_add, smul_smul, smul_smul, mul_assoc]
  exact Link.track t color act hm

/-- Enter the private lane, move along it, and reverse the terminal sweep. -/
theorem route (hQ : ∀ s, 1 ≤ Q s) (e : E n) (he : ‖e‖ = 1)
    (δ : I → ℝ) (hd : ∀ i, 0 < δ i) (hd1 : ∀ i, δ i ≤ 1)
    (actors : ∀ h, Address.Allowed h → ∃ A : Local.Actor n I,
      ∀ i x, x ∈ closedBall (0 : E n) 2 → A.toPerm i x = radius (δ i) h • x)
    (a : Address.Addresses D) (μ : I × D → ℝ) (hp : ∀ s, 0 < μ s)
    (hb : ∀ s, μ s * Q s ≤ δ s.1 * Address.clearance (a.old s.2) / 16)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in cofinite, μ s * Q s ≤ ε) :
    Link Q (located e δ (fun t => (a.old t : ℝ)) μ)
      (located e δ (fun t => (a.new t : ℝ)) μ) := by
  have enter := phase_link hQ e he δ hd hd1 actors μ hp hb hs a.enter
  have middle := phase_link hQ e he δ hd hd1 actors μ hp hb hs a.middle
  have leave := phase_link hQ e he δ hd hd1 actors μ hp hb hs a.leave
  rw [funext a.from_old, funext a.join_in] at enter
  rw [funext a.to_new, funext a.join_out] at leave
  exact enter.trans (middle.trans leave.symm)

end HTFirst.S
