import Range.ACenterDef
import Range.ANearBase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The marker is kept separate when comparing digit tails. At the final
level the repeated last digit contributes a geometric tail as well. -/

noncomputable section
namespace HTRange.A.Digits
open FiniteTransport

variable {p n d B L J : ℕ} {s : Params p n d B L J}

lemma pre_eq (V : Digits s) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (k : ℕ) (hk : k ≤ a.1) (hl : k ≤ b.1) (h : Prefix B k a b) :
    V.pre a k = V.pre b k := by
  unfold pre
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Finset.mem_range.mp hj
  rw [V.same j a b ha hb (hjk.le.trans hk) (hjk.le.trans hl)
    (h.1.mono hjk.le) (h.2 j hjk)]

private lemma pre_up (V : Digits s) (a : Addr p) (ha : Legal B a)
    (k : ℕ) (hk : k ≤ a.1) :
    V.pre (up B a) (k+1) = V.F 0 a + s.q • V.pre a k := by
  unfold pre
  rw [Finset.sum_range_succ', pow_zero, one_smul, V.depth_zero a ha, add_comm,
    Finset.smul_sum]
  apply congrArg (V.F 0 a + ·)
  apply Finset.sum_congr rfl
  intro j hj
  rw [V.depth j a ha ((Finset.mem_range.mp hj).le.trans hk), pow_succ', smul_smul]

lemma center_up (V : Digits s) (a : Addr p) (ha : Legal B a) :
    V.center (up B a) = V.F 0 a + s.q • V.center a := by
  have hup : (up B a).1 = a.1+1 := rfl
  have ht : s.q^(a.1+1) / (1-s.q) = s.q * (s.q^a.1 / (1-s.q)) := by
    rw [pow_succ', mul_div_assoc]
  have hm : s.σ * s.q^(a.1+1) = s.q * (s.σ * s.q^a.1) := by
    rw [pow_succ', mul_left_comm]
  rw [center, center, hup, V.pre_up a ha a.1 le_rfl, V.depth a.1 a ha le_rfl]
  simp only [smul_add, smul_smul, ht, hm, add_assoc]

private lemma tail_at_end (V : Digits s) (a : Addr p) :
    V.center a - V.pre a (a.1+1) - (s.σ * s.q^a.1) • V.marker =
    (s.q^(a.1+1) / (1-s.q)) • V.F a.1 a := by
  have hd : 1 - s.q ≠ 0 := by linarith [s.small]
  have he : s.q^a.1 / (1-s.q) - s.q^a.1 = s.q^(a.1+1) / (1-s.q) := by
    rw [pow_succ]
    field_simp
    ring
  rw [center, pre_succ, ← he, sub_smul]
  abel

/-- The digits strictly after level k contribute at most this amount,
including when k is the depth and only the repeated digit remains. -/
lemma tail_est (V : Digits s) (a : Addr p) (ha : Legal B a)
    (k : ℕ) (hk : k ≤ a.1) :
    ‖V.center a - V.pre a (k+1) - (s.σ * s.q^a.1) • V.marker‖ ≤
      2 * s.C * s.q^(k+1) := by
  have hq := s.pos
  have hC : 0 ≤ s.C := (norm_nonneg _).trans (V.bound a.1 a ha le_rfl)
  induction hk using Nat.decreasingInduction with
  | self =>
    have hd : 0 < 1 - s.q := by linarith [s.small]
    have hm : s.q^(a.1+1) / (1-s.q) ≤ 2 * s.q^(a.1+1) := by
      rw [div_le_iff₀ hd]
      have hs : 1 ≤ 2 * (1-s.q) := by linarith [s.small]
      exact (le_mul_of_one_le_left (pow_nonneg hq.le _) hs).trans_eq (by ring)
    rw [V.tail_at_end, norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hq.le _) hd.le)]
    exact (mul_le_mul hm (V.bound a.1 a ha le_rfl) (norm_nonneg _)
      (mul_nonneg (by norm_num) (pow_nonneg hq.le _))).trans_eq (by ring)
  | of_succ k h ih =>
    have he : V.center a - V.pre a (k+1) - (s.σ * s.q^a.1) • V.marker =
        (V.center a - V.pre a (k+1+1) - (s.σ * s.q^a.1) • V.marker) +
          s.q^(k+1) • V.F (k+1) a := by
      rw [V.pre_succ a (k+1)]
      abel
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq.le _)]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (V.bound (k+1) a ha h)
      (pow_nonneg hq.le _))).trans ?_
    rw [pow_succ _ (k+1)]
    have hs : 2 * s.q ≤ 1 := by linarith [s.small]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hC (pow_nonneg hq.le (k+1)))]

end HTRange.A.Digits
