import Range.ACenter
import Range.AEst
import Range.ANear
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Digit contributions of a depth-preserving address step. The last digit
has the geometric continuation coefficient, and the shared marker cancels. -/

noncomputable section
namespace HTRange.A.Digits
open FiniteTransport

variable {p n d B L J : ℕ} {s : Params p n d B L J}

/-- The displacement is taken to be zero on slots with an illegal destination. -/
def moveCoeff (V : Digits s) (e : Addr p → Addr p) (j : ℕ) (a : Addr p) : E n := by
  classical
  exact if Legal B (e a) ∧ j ≤ a.1 then
    (if j = a.1 then s.q^j / (1-s.q) else s.q^j) • (V.F j (e a) - V.F j a)
  else 0

lemma moveCoeff_sum (V : Digits s) (e : Addr p → Addr p) {a : Addr p}
    (he : Legal B (e a)) (hd : (e a).1 = a.1) :
    (∑' j, V.moveCoeff e j a) = V.center (e a) - V.center a := by
  have ho (j : ℕ) (hj : j ∉ Finset.range (a.1+1)) : V.moveCoeff e j a = 0 := by
    have h : ¬ j ≤ a.1 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [moveCoeff, h]
  have hp : (∑ j ∈ Finset.range a.1, V.moveCoeff e j a) =
      V.pre (e a) a.1 - V.pre a a.1 := by
    rw [pre, pre, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    simp [moveCoeff, he, h.le, h.ne, smul_sub]
  rw [tsum_eq_sum (s := Finset.range (a.1+1)) ho, Finset.sum_range_succ, hp,
    center, center, hd]
  simp only [moveCoeff, he, le_refl, and_self, ite_true, smul_sub]
  abel

lemma moveCoeff_bound (V : Digits s) (e : Addr p → Addr p)
    (hs : ∀ j a, Legal B a → Legal B (e a) → j ≤ a.1 →
      dist (V.F j (e a)) (V.F j a) ≤ V.D / (B:ℝ)^j)
    (j : ℕ) (a : Addr p) (ha : Legal B a) :
    ‖V.moveCoeff e j a‖ ≤ 2 * V.D * (s.q / (B:ℝ)) ^ j := by
  have hd := V.Dpos
  have hq := s.pos
  have hd' : 0 < 1-s.q := sub_pos.mpr s.qlt
  have ht : 1 ≤ 2 * (1-s.q) := by linarith only [s.small]
  have hb : ‖(if j = a.1 then s.q^j / (1-s.q) else s.q^j)‖ ≤ 2 * s.q^j := by
    split
    · rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hd']
      exact (le_mul_of_one_le_left (pow_nonneg hq.le j) ht).trans_eq (by ring)
    · rw [Real.norm_of_nonneg (pow_nonneg hq.le j)]
      exact le_mul_of_one_le_left (pow_nonneg hq.le j) (by norm_num)
  unfold moveCoeff
  split
  · next h =>
      rw [norm_smul, ← dist_eq_norm]
      exact (mul_le_mul hb (hs j a ha h.1 h.2) dist_nonneg (by positivity)).trans_eq
        (by rw [div_pow]; ring)
  · rw [norm_zero]
    positivity

private lemma digit_of_near (V : Digits s) {j : ℕ} {a b : Addr p}
    (ha : Legal B a) (hb : Legal B b) (h : Near B j a b) (ha' : j ≤ a.1) (hb' : j ≤ b.1) :
    V.F j a = V.F j b := by
  obtain ⟨hr,ht⟩ := near_prefix s.hB ha hb h
  exact V.same j a b ha hb ha' hb' hr.1 ht

lemma moveCoeff_near (V : Digits s) (e : Addr p → Addr p)
    (hg : ∀ a b, Legal B a → Legal B b → ∀ j, Near B (j+1) a b →
      (Legal B (e a) ↔ Legal B (e b)) ∧ Near B j (e a) (e b))
    (he : ∀ a, (e a).1 = a.1)
    (j : ℕ) (a b : Addr p) (ha : Legal B a) (hb : Legal B b) (h : Near B (j+1) a b) :
    V.moveCoeff e j a = V.moveCoeff e j b := by
  obtain ⟨hl,hn⟩ := hg a b ha hb j h
  have hj := h.mono s.hB (Nat.le_succ j)
  rcases h with rfl | ⟨ha',hb',_⟩
  · rfl
  have hja := Nat.lt_of_succ_lt ha'
  have hjb := Nat.lt_of_succ_lt hb'
  by_cases he₁ : Legal B (e a)
  · have he₂ := hl.mp he₁
    have hsrc := V.digit_of_near ha hb hj hja.le hjb.le
    have hdst := V.digit_of_near he₁ he₂ hn ((he a).symm ▸ hja.le) ((he b).symm ▸ hjb.le)
    simp [moveCoeff, he₁, he₂, hja.le, hjb.le, hja.ne, hjb.ne, hsrc, hdst]
  · have he₂ : ¬ Legal B (e b) := fun h => he₁ (hl.mpr h)
    simp [moveCoeff, he₁, he₂]

end HTRange.A.Digits
