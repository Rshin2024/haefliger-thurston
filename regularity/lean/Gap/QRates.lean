import Gap.PInterface
import Mathlib.Data.Nat.Prime.Infinite

/-! # Scaling the dyadic trace estimates

The ratio q satisfies q^400 = 2. For the resolution 2^i use X = q^i.
Choose the alphabet's prime before the dyadic level. An even word length
can then be chosen with X^800 ≤ p^(2k) ≤ X^801. -/
noncomputable section
namespace Gap.Q
open Filter
open scoped Topology

def q : ℝ := (2:ℝ) ^ ((↑(400:ℕ) : ℝ)⁻¹)

theorem q_gt : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)

theorem scale (i : ℕ) : (q^i)^400 = (2:ℝ)^i := by
  have he : q^400 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  rw [pow_right_comm, he]

lemma even {p x : ℝ} (hp : 1 < p) (hx : p^2 ≤ x) :
    ∃ k : ℕ, 0 < k ∧ x^800 ≤ p^(2*k) ∧ p^(2*k) ≤ x^801 := by
  have h₂ := one_lt_pow₀ hp (by decide : (2:ℕ) ≠ 0)
  have h := h₂.le.trans hx
  obtain ⟨t, h₀, h₁⟩ := exists_nat_pow_near (one_le_pow₀ h (n := 800)) h₂
  refine ⟨t+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [pow_mul]
    exact h₁.le
  rw [pow_mul, pow_succ, show (801:ℕ) = 800+1 from rfl, pow_succ x]
  exact mul_le_mul h₀ hx (sq_nonneg _) (by have := zero_le_one.trans h; positivity)

lemma power_le {p x b : ℝ} {j : ℕ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hbp : b^801 ≤ p) (hj : p^j ≤ x^801) : b^j ≤ x := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hb _) hx (by decide : (801:ℕ) ≠ 0)).mp
  rw [pow_right_comm]
  exact (pow_le_pow_left₀ (pow_nonneg hb _) hbp j).trans hj

lemma prime (D c : ℝ) : ∃ p : ℕ, p.Prime ∧ 64 ≤ p ∧
    (4:ℝ)^801 ≤ p ∧ (4/c^2)^801 ≤ (p:ℝ) ∧ D^801 ≤ (p:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max ((4:ℝ)^801) (max ((4/c^2)^801) (D^801)))
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max 64 n)
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hp
  have hx : (n:ℝ) ≤ p := by exact_mod_cast h₁
  obtain ⟨a,bc⟩ := max_le_iff.mp (hn.trans hx)
  exact ⟨p,hq,h₀,a,max_le_iff.mp bc⟩

end Gap.Q
