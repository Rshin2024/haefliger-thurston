import Pair.BWeight

/-! Proper colors agree on each lifted row, with a positive lower bound
on the identity class. Other colors and off-anchor terms vanish. -/
noncomputable section
namespace HTPair.B.GoodAt
open scoped Classical

variable {d : Shape} {G : Type} [Group G] {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop} {D : Coeffs P F flatG}
    {y : P.Y} {q : Freq d} (h : GoodAt D y q)

include h

theorem raw_equal (u b : G) :
    raw D (F 0,0) u y q b = raw D (F 1,1) u y q b := by
  rw [raw_eq, raw_eq]
  by_cases hw : P.cov b y q.val ∈ window d
  · rw [dite_eq_left hw, dite_eq_left hw]
    have t := h.test u b hw
    by_cases ht : P.tie (P.T u y) (b * u⁻¹) 1
    · rw [t.hit 0 0 _ rfl ht, t.hit 1 1 _ rfl ht]
    · rw [t.miss 0 0 _ (fun e => ht e.2), t.miss 1 1 _ (fun e => ht e.2)]
  · rw [dite_eq_right hw, dite_eq_right hw]

theorem raw_miss (i j : Fin d.p) (hne : i ≠ j) (u b : G) :
    raw D (F i,j) u y q b = 0 := by
  rw [raw_eq]
  split
  · rename_i hw
    rw [(h.test u b hw).miss i j _ (fun e => hne e.1), mul_zero]
  · rfl

theorem raw_anchor_eq (b : G) (hb : P.tie y b 1) :
    raw D (F 0,0) 1 y q b = density d q.val * P.b y := by
  have ht : P.tie (P.T b y) b⁻¹ 1 := by
    rw [P.tie_shift, inv_mul_cancel, one_mul]
    exact (P.tie_equiv y).symm hb
  have hc : P.cov b y q.val = q.val := by
    rw [Dynamics.cov, P.tie_A ht]
    simpa only [Dynamics.cov, inv_one, P.A_one] using P.cov_one y q.val
  have hw : P.cov b y q.val ∈ window d := hc.symm ▸ q.property
  have hj : P.J b y = 1 := by
    rw [Dynamics.J, P.tie_A hb]
    exact P.J_one y
  have ha := (h.test 1 b hw).hit 0 0 b rfl (by rwa [P.T_one])
  rw [raw_eq, dite_eq_left hw, inv_one, mul_one, ha, P.T_one, hj, Real.sqrt_one, div_one]

theorem raw_anchor {c : ℝ} (hc : 0 < c) (hy : c ≤ P.b y) (b : G)
    (hb : P.tie y b 1) : c ≤ raw D (F 0,0) 1 y q b := by
  rw [h.raw_anchor_eq b hb]
  exact hy.trans (le_mul_of_one_le_left (hc.le.trans hy)
    (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)))

theorem raw_off (b : G) (hb : ¬ P.tie y b 1) : raw D (F 0,0) 1 y q b = 0 := by
  rw [raw_eq]
  split
  · rename_i hw
    have ha := (h.test 1 b hw).miss 0 0 b (fun e => hb (by simpa only [P.T_one] using e.2))
    rw [inv_one, mul_one, ha, mul_zero]
  · rfl

end HTPair.B.GoodAt
