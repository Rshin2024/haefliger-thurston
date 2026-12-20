import Orbit.BBase
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A large diagonal coordinate dominates the signed off-diagonal mass. -/
noncomputable section
namespace HTOrbit.B
open Filter

private theorem mass_abs_sum {Q : Type} {v b : Q → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hs : ∀ s : Finset Q, ∑ a ∈ s, (v a)^2 ≤ 1)
    (hb : ∀ a, v a ≠ 0 → c ≤ b a ∧ b a ≤ C) (s : Finset Q) :
    ∑ a ∈ s, |(b a * v a)^n| ≤ C^n * ∑ a ∈ s, (v a)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : v a = 0
  · have hn' : n ≠ 0 := by omega
    simp [ha, hn']
  have h := hb a ha
  have hv : (v a)^2 ≤ 1 := by simpa using hs {a}
  have hv' := (sq_le_one_iff_abs_le_one _).mp hv
  rw [abs_pow, abs_mul, abs_of_pos (hc.trans_le h.1), mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (hc.le.trans h.1) h.2 n)
    ((pow_le_pow_of_le_one (abs_nonneg _) hv' hn).trans_eq (sq_abs _))
    (by positivity) (by positivity)

/-- The same threshold works for every index type, including uncountable ones,
    and also in odd degrees where individual powers can be negative. -/
theorem mass_pos (n : ℕ) (hn : 2 ≤ n) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (Q : Type) (o : Q) (v b : Q → ℝ),
      1 - ε ≤ v o →
      (∀ s : Finset Q, ∑ a ∈ s, (v a)^2 ≤ 1) →
      (∀ a, v a ≠ 0 → c ≤ b a ∧ b a ≤ C) →
      (∑' a, (b a * v a)^n) ≠ 0 := by
  classical
  let ε := min (1/2 : ℝ) ((c/2)^n / (4*C^n))
  have he : 0 < ε := by unfold ε; positivity
  have he2 : ε ≤ 1/2 := min_le_left _ _
  have hgap : 0 < (c/2)^n - C^n * (2*ε) := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*C^n)).mp
      (show ε ≤ (c/2)^n/(4*C^n) from min_le_right _ _)
    linarith only [h, pow_pos (half_pos hc) n]
  refine ⟨ε, he, by linarith, ?_⟩
  intro Q o v b ho hs hb
  have htail := mass_abs_sum hn hc hC hs hb
  have ht : Summable (fun a => (b a * v a)^n) := by
    apply Summable.of_norm
    apply summable_of_sum_le (c := C^n) (fun _ => norm_nonneg _)
    intro s
    simp only [Real.norm_eq_abs]
    exact (htail s).trans (mul_le_of_le_one_right (by positivity) (hs s))
  have ho2 : 1/2 ≤ v o := by linarith
  have ho0 : 0 < v o := by linarith
  have hdiag : (c/2)^n ≤ (b o * v o)^n := by
    refine pow_le_pow_left₀ (half_pos hc).le ?_ n
    rw [div_eq_mul_one_div c]
    exact mul_le_mul (hb o ho0.ne').1 ho2 (by norm_num) (hc.le.trans (hb o ho0.ne').1)
  apply ne_of_gt
  refine hgap.trans_le (ge_of_tendsto ht.hasSum ?_)
  filter_upwards [eventually_ge_atTop ({o} : Finset Q)] with s hso
  have hom : o ∈ s := hso (Finset.mem_singleton_self _)
  have hsq := hs s
  rw [← Finset.add_sum_erase _ _ hom] at hsq ⊢
  have hrest : ∑ a ∈ s.erase o, (v a)^2 ≤ 2*ε := by
    linarith only [hsq, ho, sq_nonneg (v o - 1)]
  have hbound := (Finset.abs_sum_le_sum_abs (fun a => (b a * v a)^n) (s.erase o)).trans
    ((htail _).trans (mul_le_mul_of_nonneg_left hrest (by positivity)))
  linarith only [hdiag, (abs_le.mp hbound).1]

end HTOrbit.B

