import Range.ACenter
import Range.AEst

/-! Distinguishing addresses once the common prefix reaches one of the depths. -/

noncomputable section
namespace HTRange.A.Digits
open FiniteTransport

variable {p n d B L J : ℕ} {s : Params p n d B L J}

private lemma shared_tail (V : Digits s) (a : Addr p) (ha : Legal B a)
    (k : ℕ) (hk : k ≤ a.1) :
    |V.center a V.shared - V.pre a (k+1) V.shared - s.σ * s.q^a.1| ≤
      2 * s.C * s.q^(k+1) := by
  have he := (PiLp.norm_apply_le _ V.shared).trans (V.tail_est a ha k hk)
  simpa [marker] using he

/-- The last common residue determines the shared coordinate through that digit.
The marker gap dominates both remaining tails. -/
lemma terminal (V : Digits s) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (h : a.1 < b.1) (hp : Prefix B a.1 a b) :
    s.σ/2 * s.q^a.1 ≤ dist (V.center a) (V.center b) := by
  have hpre : V.pre a (a.1+1) V.shared = V.pre b (a.1+1) V.shared := by
    rw [V.pre_succ, V.pre_succ, V.pre_eq a b ha hb a.1 le_rfl h.le hp]
    simp [V.common a.1 a b ha hb le_rfl h.le hp.1]
  have ht := (abs_le.mp (V.shared_tail a ha a.1 le_rfl)).1
  have hu := (abs_le.mp (V.shared_tail b hb a.1 h.le)).2
  have he : s.q^b.1 ≤ s.q^(a.1+1) := pow_le_pow_of_le_one s.pos.le s.qlt.le h
  have hm := mul_le_mul_of_nonneg_left he s.σpos.le
  have hc := mul_le_mul_of_nonneg_right s.gap_budget (pow_nonneg s.pos.le a.1)
  have hd : V.center a V.shared - V.center b V.shared ≤ dist (V.center a) (V.center b) :=
    (le_abs_self _).trans (by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le (V.center a) (V.center b) V.shared)
  rw [pow_succ] at ht hu hm
  linarith only [hpre, ht, hu, hm, hc, hd]

private lemma tag_zero_test (hB : 4 ≤ B) (m x : ℕ) :
    tag B m 0 x = 1 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [tag, hx]
  have hn : ¬4*B*x < B^0 := by
    rw [pow_zero]
    exact Nat.not_lt.mpr (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hx))
  simp only [tag, hn, ↓reduceIte, hx]
  split <;> decide

private lemma endpoint_eq {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (he : x % m = y % m) (hz : x = 0 ↔ y = 0) : x = y := by
  rcases hx.eq_or_lt with h | h <;> rcases hy.eq_or_lt with k | k
  · exact h.trans k.symm
  · rw [h, Nat.mod_self, Nat.mod_eq_of_lt k] at he
    exact (hz.mpr he.symm).trans he
  · rw [k, Nat.mod_self, Nat.mod_eq_of_lt h] at he
    exact he.trans (hz.mp he).symm
  · rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k] at he

private lemma center_zero (V : Digits s) (a : Addr p) (h : a.1 = 0) :
    V.center a = (1 / (1-s.q)) • V.F 0 a + s.σ • V.marker := by
  rw [center, h]
  simp [pre]

/-- Equal depth and full prefix distinguish the endpoint coordinates by the
level-zero status, except at depth zero where the bottom digit supplies a gap. -/
lemma eq_depth (V : Digits s) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (h : a.1 = b.1) (hp : Prefix B a.1 a b)
    (hc : dist (V.center a) (V.center b) < s.σ/2 * s.q^a.1) : a = b := by
  by_cases h0 : a.1 = 0
  · by_contra hn
    have h1 := h.symm.trans h0
    have hd := V.bottom a b ha hb h0 h1 hn
    have hs : 1 ≤ 1 / (1-s.q) :=
      (le_div_iff₀ (sub_pos.mpr s.qlt)).mpr (by linarith only [s.pos])
    rw [V.center_zero a h0, V.center_zero b h1, dist_add_right, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs),
      ← dist_eq_norm, h0, pow_zero] at hc
    have he := le_mul_of_one_le_left (dist_nonneg (x := V.F 0 a) (y := V.F 0 b)) hs
    linarith only [hd, he, hc, s.short]
  · apply Prod.ext h
    funext i
    have ht := congrFun (hp.2 0 (Nat.pos_of_ne_zero h0)) i
    change tag B a.1 0 (a.2 i) = tag B b.1 0 (b.2 i) at ht
    refine endpoint_eq (ha i) (h.symm ▸ hb i) (hp.1 i) ?_
    rw [← tag_zero_test s.hB a.1, ← tag_zero_test s.hB b.1 (b.2 i), ht]

end HTRange.A.Digits
