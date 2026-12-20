import Peak.WSInterface
import Peak.SWeight

/-! # Conditional energy bounds for the marked waves -/
noncomputable section
namespace Peak.ToneLaw

variable {d : Shape} {n : ℕ} {Ω : Type} [Fintype Ω] {C η : ℝ}
  {u : Fin n → Ω → Tone d}

private theorem avg_le_two (a b : ℝ) (X Y Z : Ω → ℝ)
    (h : ∀ i, a * X i ≤ b * Y i + Z i) :
    a * avg X ≤ b * avg Y + avg Z := by
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem first [Nonempty Ω] (h : ToneLaw n C η u) (k : Fin n) {A : Matrix d}
    (hA : MatOK C A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t^(d.p-1) * avg (fun b => ‖dual (trans A (u k b).θ)‖ ^ d.d) ≤
      t^d.p + A.det⁻¹ + η := by
  let z (b : Ω) := ‖dual (trans A (u k b).θ)‖
  have hb := avg_le_two (t^(d.p-1)) (t^d.p) (fun b => z b ^ d.d) (fun _ => 1)
    (fun b => z b ^ d.n) (fun i => by
      rw [mul_one]
      exact s_weight_first d ht ht' (norm_nonneg _))
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : avg (fun _ : Ω => (1:ℝ)) = 1 := by simp [avg, hn]
  rw [e, mul_one] at hb
  have hq : avg (fun b => z b ^ d.n) - A.det⁻¹ ≤ η := (abs_le.mp (h.polar k A hA)).2
  exact hb.trans (by linarith only [hq])

theorem second (h : ToneLaw n C η u) (k : Fin n) (i : Fin d.p) (y : E d)
    {A : Matrix d} (hA : MatOK C A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t^(d.p-2) * avg (fun b => ((u k b).eval i y)^2 *
      ‖dual (trans A (u k b).θ)‖ ^ (2*d.d)) ≤
        (2*(d.p:ℝ))⁻¹ * (t^d.p + A.det⁻¹) + η := by
  let z (b : Ω) := ‖dual (trans A (u k b).θ)‖
  let e (b : Ω) := ((u k b).eval i y)^2
  have hb := avg_le_two (t^(d.p-2)) (t^d.p)
    (fun b => e b * z b ^ (2*d.d)) e (fun b => e b * z b ^ d.n) (fun j => by
      rw [mul_left_comm, mul_comm _ (e j), ← mul_add]
      exact mul_le_mul_of_nonneg_left (s_weight_second d ht ht' (norm_nonneg _))
        (sq_nonneg _))
  rw [show avg e = (2*(d.p:ℝ))⁻¹ from h.energy k i y] at hb
  have hq : avg (fun b => e b * z b ^ d.n) - (2*(d.p:ℝ))⁻¹ * A.det⁻¹ ≤ η :=
    (abs_le.mp (h.polar_sq k i y A hA)).2
  exact hb.trans (by linarith only [hq])

end Peak.ToneLaw
