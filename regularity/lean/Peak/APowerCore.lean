import Peak.AMetric

/-! A first moment below scale one and a weighted second moment imply
the unweighted power estimate on the representatives. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
    {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι}
    {P : Packet d ι L} {m C : ℝ}

private theorem scale_power {t a K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (ht : 0 < t) (hle : t ≤ 1) (hK : 1 ≤ K)
    (hs : t < 1 → |a| ≤ K * t) (hh : t ^ (p - 2) * a ^ 2 ≤ K) :
    |a| ^ p ≤ K ^ (p - 2) * (t ^ (p - 2) * a ^ 2) := by
  have ha : |a| ≤ K * t := by
    rcases hle.eq_or_lt with h | h
    · subst t
      rw [one_pow, one_mul] at hh
      rw [mul_one]
      nlinarith [sq_abs a]
    · exact hs h
  calc
    |a| ^ p = |a| ^ (p-2) * |a| ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hp]
    _ ≤ (K*t) ^ (p-2) * |a| ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha _) (sq_nonneg _)
    _ = _ := by rw [mul_pow, sq_abs, mul_assoc]

theorem power_le_cost (h : TestOK f A e m C P) (l : L) (g : Maps d) (i : Fin d.p)
    {K : ℝ} (hK : 1 ≤ K) (he : cost P l g i ≤ K)
    (hb : ∀ a, P.t l a < 1 → |coeff P l g i a| ≤ K * P.t l a) :
    (∑ a, if P.rep l a = a then |coeff P l g i a| ^ d.p else 0)
      ≤ K ^ (d.p - 2) * cost P l g i := by
  unfold cost at he ⊢
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hr : P.rep l a = a
  · rw [ite_eq_left hr, ite_eq_left hr]
    apply scale_power d.hp (h.pos l a) (h.le l a) hK (hb a)
    have hterm := Finset.single_le_sum (f := fun b =>
      if P.rep l b = b then P.t l b ^ (d.p-2) * (coeff P l g i b)^2 else 0)
        (fun b _ => by
          split
          · exact mul_nonneg (pow_nonneg (h.pos l b).le _) (sq_nonneg _)
          · exact le_rfl) ha
    rw [ite_eq_left hr] at hterm
    exact hterm.trans he
  · simp [hr]

end Peak.A
