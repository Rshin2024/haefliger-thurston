import Range.ACenter
import Range.AEst

/-! # Recovering long common prefixes from close centers -/
noncomputable section
namespace HTRange.A.Digits
open FiniteTransport

variable {p n d B L J : ℕ} {s : Params p n d B L J} (V : Digits s)

lemma pre_cost (a : Addr p) (ha : Legal B a) (k : ℕ) (hk : k ≤ a.1) :
    dist (V.center a) (V.pre a (k+1)) ≤ (2*s.C*s.q+s.σ)*s.q^k := by
  have ht := V.tail_est a ha k hk
  have hm : ‖V.marker‖ = 1 := by simp [marker]
  rw [dist_eq_norm]
  let v := (s.σ*s.q^a.1) • V.marker
  have hv : ‖v‖ ≤ s.σ * s.q^k := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg s.σpos.le (pow_nonneg s.pos.le _)),
      hm, mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s.pos.le s.qlt.le hk) s.σpos.le
  calc
    _ ≤ ‖V.center a - V.pre a (k+1) - v‖ + ‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (V.center a - V.pre a (k+1) - v) v
    _ ≤ 2*s.C*s.q^(k+1) + s.σ*s.q^k := add_le_add ht hv
    _ = _ := by rw [pow_succ]; ring

lemma pre_close (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (k : ℕ) (hk : k ≤ a.1) (hl : k ≤ b.1)
    (h : dist (V.center a) (V.center b) < s.σ/2 * s.q^k) :
    dist (V.pre a (k+1)) (V.pre b (k+1)) < detect p L * s.q^k := by
  have h1 := V.pre_cost a ha k hk
  rw [dist_comm] at h1
  have h2 := V.pre_cost b hb k hl
  have h3 := dist_triangle (V.pre a (k+1)) (V.center a) (V.center b)
  have h4 := dist_triangle (V.pre a (k+1)) (V.center b) (V.pre b (k+1))
  linarith only [h,h1,h2,h3,h4,mul_le_mul_of_nonneg_right s.budget (pow_nonneg s.pos.le k)]

lemma digit_close (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (k : ℕ) (hk : k ≤ a.1) (hl : k ≤ b.1)
    (h : dist (V.center a) (V.center b) < s.σ/2 * s.q^k)
    (he : V.pre a k = V.pre b k) : dist (V.F k a) (V.F k b) < detect p L := by
  have ht := V.pre_close a b ha hb k hk hl h
  rw [V.pre_succ, V.pre_succ, he, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (pow_nonneg s.pos.le k), ← dist_eq_norm, mul_comm (detect p L)] at ht
  exact lt_of_mul_lt_mul_left ht (pow_nonneg s.pos.le _)


private lemma pair_small {u v : ℝ} {Q q : ℝ} (hq : 0 < q) (hQ : 0 < Q)
    (h : |q*u+Q*v| ≤ Q) :
    ¬((0 ≤ u ∧ 3 ≤ v) ∨ (u ≤ 0 ∧ v ≤ -3)) := by
  rcases abs_le.mp h with ⟨ha,hb⟩
  rintro (⟨hu,hv⟩|⟨hu,hv⟩)
  · linarith only [hb,hQ,mul_nonneg hq.le hu,mul_le_mul_of_nonneg_left hv hQ.le]
  · linarith only [ha,hQ,mul_nonpos_of_nonneg_of_nonpos hq.le hu,
      mul_le_mul_of_nonneg_left hv hQ.le]

lemma status_eq (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (k : ℕ) (hk : k < a.1) (hl : k < b.1)
    (h : dist (V.center a) (V.center b) < s.σ/2 * s.q^(k+1))
    (hp : Prefix B k a b) : status B k a = status B k b := by
  have hpre := V.pre_eq a b ha hb k hk.le hl.le hp
  by_contra hn
  obtain ⟨i, -, hor⟩ := V.collar k a b ha hb hk hl hp.1 hn
  rcases hor with h1 | h2
  · have hk' := h.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one s.pos.le s.qlt.le (Nat.le_succ k)) (half_pos s.σpos).le)
    have he := (V.digit_close a b ha hb k hk.le hl.le hk' hpre).trans_le s.detect_le
    have hc := (PiLp.dist_apply_le (V.F k a) (V.F k b) i).trans_lt he
    rw [Real.dist_eq] at hc
    linarith only [h1,hc]
  · have hcost := (V.pre_close a b ha hb (k+1) hk hl h).le.trans
      (mul_le_of_le_one_left (pow_nonneg s.pos.le (k+1)) s.detect_le)
    have hc := (PiLp.dist_apply_le _ _ i).trans hcost
    rw [Real.dist_eq] at hc
    have heq : V.pre a (k+1+1) i - V.pre b (k+1+1) i =
        s.q^k * (V.F k a i - V.F k b i) +
          s.q^(k+1) * (V.F (k+1) a i - V.F (k+1) b i) := by
      simp only [pre_succ, hpre, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq] at hc
    exact pair_small (pow_pos s.pos _) (pow_pos s.pos _) hc h2

lemma recover (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (k : ℕ) (hk : k ≤ a.1) (hl : k ≤ b.1)
    (h : dist (V.center a) (V.center b) < s.σ/2 * s.q^k) : Prefix B k a b := by
  induction k with
  | zero =>
    exact ⟨fun i => by rw [pow_zero,Nat.mod_one,Nat.mod_one],fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    have hp := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hl)
      (h.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one s.pos.le s.qlt.le (Nat.le_succ k)) (half_pos s.σpos).le))
    have ht := V.status_eq a b ha hb k hk hl h hp
    constructor
    · by_contra hn
      have hpre : V.pre a (k+1) = V.pre b (k+1) := by
        rw [pre_succ,pre_succ,V.pre_eq a b ha hb k (Nat.le_of_succ_le hk)
          (Nat.le_of_succ_le hl) hp,V.same k a b ha hb (Nat.le_of_succ_le hk)
            (Nat.le_of_succ_le hl) hp.1 ht]
      exact (V.digit_close a b ha hb (k+1) hk hl h hpre).not_ge
        (V.sep k a b ha hb hk hl hp.1 hn)
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
      · exact hp.2 j h'
      · exact ht

end HTRange.A.Digits
