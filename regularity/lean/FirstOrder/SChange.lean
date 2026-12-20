import FirstOrder.SBounds
import FirstOrder.SScale

/-! Scale changes in disjoint reserves via a pair of finite tracks. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric

variable {n : ℕ} {I D : Type} {Q : I × D → ℝ} {δ : ℝ} {u : Site n I D}

private theorem Reserve.half (R : Reserve Q δ u) (s : I × D) :
    u.l s * Q s ≤ R.B s / 2 := by
  have h := mul_le_of_le_one_left (R.big s).1.le (R.tiny s).2.1.le
  linarith only [h, R.margin s, (R.big s).1]

private theorem Reserve.small (R : Reserve Q δ u) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ s in cofinite, u.l s * Q s ≤ a := by
  filter_upwards [R.decay a ha] with s hs
  have h := mul_le_of_le_one_right (R.tiny s).1.le (R.big s).2.1
  linarith only [h, R.margin s, hs, ha]

private theorem Reserve.smaller_safe (R : Reserve Q δ u) (hQ : ∀ s, 1 ≤ Q s)
    (l' : I × D → ℝ) (hp : ∀ s, 0 < l' s) (hle : ∀ s, l' s ≤ u.l s) :
    Safe Q (⟨u.c, l'⟩ : Site n I D) := by
  have hrad (s : I × D) : l' s * Q s ≤ u.l s * Q s :=
    mul_le_mul_of_nonneg_right (hle s) (zero_le_one.trans (hQ s))
  have hfit (s : I × D) : l' s * Q s ≤ R.B s :=
    (hrad s).trans ((R.half s).trans (half_le_self (R.big s).1.le))
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i a b hab
    exact (R.sep i hab).mono (closedBall_subset_closedBall (hfit (i,a)))
      (closedBall_subset_closedBall (hfit (i,b)))
  · intro s
    exact (add_le_add_right (hfit s) _).trans (R.big s).2.2
  · intro a ha
    exact (R.small a ha).mono fun s hs => (hrad s).trans hs

/-- One simultaneous local actor, with all the reserve slots active. -/
private theorem Reserve.motion (R : Reserve Q δ u) (C : Clock n I δ)
    (v : I × D → E n) (α : I × D → ℝ)
    (hv : ∀ s, ‖v s‖ ≤ R.B s / 4) (hp : ∀ s, 0 < α s)
    (ha : ∀ s, |α s - 1| ≤ 2 * R.ε s) :
    ∃ A : Local.Actor n I, ∀ s : I × D, ∀ x, x ∈ closedBall (u.c s) (R.B s / 2) →
      A.toPerm s.1 x = u.c s + v s + α s • (x - (u.c s + v s)) := by
  obtain ⟨A,hA⟩ := C.localAction (fun (_ : I) (_ : D) => True)
    (fun i t => u.c (i,t)) (fun i t => v (i,t))
    (fun i t => R.B (i,t)) (fun i t => α (i,t))
    (fun i _ _ h _ _ => R.sep i h)
    (fun i t _ => ⟨(R.big (i,t)).1, (R.big (i,t)).2.1, (R.big (i,t)).2.2,
      hv (i,t), hp (i,t), (ha (i,t)).trans (R.tiny (i,t)).2.2⟩)
    (by
      intro a ha'
      filter_upwards [R.decay (a/2) (half_pos ha')] with s hs
      intro _
      exact (ha s).trans (by linarith only [hs]))
  exact ⟨A, fun s => hA s.1 s.2 trivial⟩

private theorem Reserve.sweepLink (R : Reserve Q δ u) (hQ : ∀ s, 1 ≤ Q s)
    (C : Clock n I δ) (N : I × D → ℕ)
    (w : ∀ s, Sweep (u.c s) (R.B s) (u.l s * Q s) (R.ε s) (N s)) :
    Link Q (⟨fun s => (w s).center 0, fun s => u.l s * (w s).scale 0⟩ : Site n I D)
      ⟨fun s => (w s).center (N s), fun s => u.l s * (w s).scale (N s)⟩ := by
  have hpos (s : I × D) := mul_pos (R.pos s) (zero_lt_one.trans_le (hQ s))
  have hsub (s : I × D) (j : ℕ) (hj : j ≤ N s) :
      closedBall ((w s).center j) (u.l s * Q s * (w s).scale j) ⊆
        closedBall (u.c s) (R.B s) :=
    ((w s).inside j hj).trans (closedBall_subset_closedBall (half_le_self (R.big s).1.le))
  let t : Track n I D Q := {
    len := N
    c := fun s => (w s).center
    l := fun s j => u.l s * (w s).scale j
    pos := fun s j => mul_pos (R.pos s) ((w s).pos j)
    sep := by
      intro i a b j k hj hk hne
      rw [mul_right_comm (u.l (i,a)) _ (Q (i,a)), mul_right_comm (u.l (i,b)) _ (Q (i,b))]
      by_cases hab : a = b
      · subst b
        exact (w (i,a)).apart j k hj hk (fun e => hne (by rw [e]))
      · exact (R.sep i hab).mono (hsub (i,a) j hj) (hsub (i,b) k hk)
    bdd := by
      intro s j hj
      have hm : (w s).center j ∈ closedBall (u.c s) (R.B s / 2) :=
        (w s).inside j hj (mem_closedBall_self (mul_pos (hpos s) ((w s).pos j)).le)
      have hdist := mem_closedBall.mp hm
      have hnorm := dist_triangle ((w s).center j) (u.c s) 0
      rw [dist_zero_right, dist_zero_right] at hnorm
      have hrad := (mul_le_of_le_one_right (hpos s).le ((w s).le j)).trans (R.half s)
      rw [mul_right_comm]
      linarith only [hdist, hnorm, hrad, (R.big s).2.2]
    small := by
      intro a ha
      filter_upwards [R.small a ha] with s hs
      intro j _
      rw [mul_right_comm]
      exact (mul_le_of_le_one_right (hpos s).le ((w s).le j)).trans hs
  }
  obtain ⟨A,hA⟩ := R.motion C (fun s => (w s).v) (fun s => 1 - R.ε s)
    (fun s => (w s).v_le) (fun s => sub_pos.mpr (R.tiny s).2.1)
    (fun s => by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (R.tiny s).1]
      linarith only [(R.tiny s).1])
  refine Link.track t (fun _ => ()) (fun _ => A) ?_
  intro s j hj y hy
  exact (hA s _ ((w s).chart_inside (R.pos s) rfl hj.le hy)).trans ((w s).step j (u.l s) y)

/-- Simultaneously shrink the physical scale in every occupied reserve. -/
theorem Reserve.reduce (R : Reserve Q δ u) (hQ : ∀ s, 1 ≤ Q s)
    (C : Clock n I δ) (l' : I × D → ℝ) (hp : ∀ s, 0 < l' s)
    (hle : ∀ s, l' s ≤ u.l s) : Link Q u ⟨u.c,l'⟩ := by
  have hP (s : I × D) := zero_lt_one.trans_le (hQ s)
  let a : ∀ s, Scale (u.c s) (R.B s) (u.l s * Q s) (l' s * Q s) (R.ε s) :=
    fun s => Classical.choice (scale_exists (u.c s) C.e C.he
      (R.big s).1 (R.tiny s).1 (R.tiny s).2.1 (mul_pos (hp s) (hP s))
      (mul_le_mul_of_nonneg_right (hle s) (hP s).le) (R.margin s))
  let mid : Site n I D := ⟨fun s => (a s).out.center (a s).N,
    fun s => u.l s * (a s).out.scale (a s).N⟩
  let lfin := fun s => u.l s * (a s).back.scale (a s).N
  have hout : Link Q u mid := by
    simpa only [Scale.start, Scale.start_scale, mul_one] using
      R.sweepLink hQ C (fun s => (a s).N) (fun s => (a s).out)
  have hback : Link Q mid (⟨u.c,lfin⟩ : Site n I D) := by
    simpa only [Scale.join, Scale.join_scale, Scale.finish] using
      R.sweepLink hQ C (fun s => (a s).N) (fun s => (a s).back)
  have hfin := R.smaller_safe hQ lfin
    (fun s => mul_pos (R.pos s) ((a s).back.pos _))
    (fun s => mul_le_of_le_one_right (R.pos s).le ((a s).back.le _))
  obtain ⟨A,hA⟩ := R.motion C (fun _ => 0) (fun s => (a s).h)
    (fun s => by rw [norm_zero]; exact div_nonneg (R.big s).1.le (by norm_num))
    (fun s => (a s).h_pos) (fun s => (a s).h_bound)
  refine hout.trans (hback.trans (Link.direct hfin (R.smaller_safe hQ l' hp hle) A ?_))
  intro s y hy
  have hm := (a s).back.chart_inside (R.pos s) rfl (le_refl (a s).N) hy
  have he := (hA s _ hm).trans ((a s).finish_step (hP s) rfl rfl y)
  rw [(a s).finish] at he
  exact he

end HTFirst.S
