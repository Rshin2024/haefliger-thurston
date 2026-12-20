import Range.AGridDef
import Range.ARecover
import Range.ATerminal
import Range.AData

/-! # Head and tail separation of the grid -/
noncomputable section
namespace HTRange.A.Digits
open FiniteTransport Metric

variable {p n d B L J : ℕ} {s : Params p n d B L J} (V : Digits s)

lemma head_gap (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (hab : a.1 ≤ b.1) (hne : a ≠ b) :
    s.σ/2 * s.q^a.1 ≤ dist (V.center a) (V.center b) := by
  by_contra! hc
  have hp := V.recover a b ha hb a.1 le_rfl hab hc
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact hc.not_ge (V.terminal a b ha hb hlt hp)
  · exact hne (V.eq_depth a b ha hb heq hp hc)

lemma center_gap (a b : Addr p) (ha : Legal B a) (hb : Legal B b) (hne : a ≠ b) :
    s.σ/2 * s.q^(min a.1 b.1) ≤ dist (V.center a) (V.center b) := by
  rcases le_total a.1 b.1 with hab|hba
  · rw [min_eq_left hab]
    exact V.head_gap a b ha hb hab hne
  · rw [min_eq_right hba,dist_comm]
    exact V.head_gap b a hb ha hba hne.symm

lemma slot_sep {a b : Addr p} (ha : Legal B a) (hb : Legal B b) (hne : a ≠ b) :
    Disjoint (V.grid.slot a) (V.grid.slot b) := by
  apply closedBall_disjoint_closedBall
  apply lt_of_lt_of_le _ (V.center_gap a b ha hb hne)
  change s.q^(a.1+1) + s.q^(b.1+1) < _
  have hw : s.q+s.q < s.σ/2 := by
    linarith only [s.wide,s.pos, mul_le_mul_of_nonneg_right s.H_one s.pos.le]
  rw [pow_succ, pow_succ, mul_comm (s.σ/2)]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hw (pow_pos s.pos _))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one s.pos.le s.qlt.le (min_le_left _ _)) s.pos.le)
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one s.pos.le s.qlt.le (min_le_right _ _)) s.pos.le)

lemma partial_near (a : Addr p) (ha : Legal B a) (k : ℕ) (hk : k < a.1) :
    dist (V.center a) (V.pre a (k+1)) ≤ 3*s.C*s.q^(k+1) := by
  have h := V.pre_cost a ha (k+1) hk
  have he : dist (V.pre a (k+1+1)) (V.pre a (k+1)) ≤ s.q^(k+1)*s.C := by
    rw [pre_succ,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (pow_nonneg s.pos.le _)]
    exact mul_le_mul_of_nonneg_left (V.bound _ _ ha hk) (pow_nonneg s.pos.le _)
  have hC : 2*s.C*s.q+s.σ ≤ 2*s.C := by
    linarith only [s.marker,s.short,s.C_one]
  refine (dist_triangle _ (V.pre a (k+1+1)) _).trans ?_
  linarith only [h,he,mul_le_mul_of_nonneg_right hC (pow_nonneg s.pos.le (k+1))]

theorem separated : Separation V.grid s.H (s.σ/2) s.C (fun k a => V.pre a (k+1)) := by
  refine ⟨s.hB,s.C_one,s.high,s.wide,?_,fun k a ha hk => V.partial_near a ha k hk,?_⟩
  · intro k a b ha hb h
    rcases lt_or_ge k (min a.1 b.1) with he|he
    · rw [min_eq_left he.le]
      obtain ⟨hk,hl⟩ := lt_min_iff.mp he
      exact le_of_not_gt fun ht =>
        h (.inr ⟨hk,hl,V.recover a b ha hb k hk.le hl.le ht⟩)
    · rw [min_eq_right he]
      exact V.center_gap a b ha hb fun e => h (.inl e)
  · rintro k a b ha hb (rfl|⟨hm,hn,h⟩) ht
    · rfl
    · rw [pre_succ,pre_succ,V.pre_eq a b ha hb k hm.le hn.le h,
        V.same k a b ha hb hm.le hn.le h.1 ht]

end HTRange.A.Digits
