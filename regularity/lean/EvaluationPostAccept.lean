import EvaluationPostSobolev
/-!
# A common exponential-in-stage high estimate in the Sobolev norms
-/
noncomputable section
namespace HaefligerThurston.Post
open Width Smooth Rapid MeasureTheory Tame
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {nMin r i N J : ℕ} {σ : Param} {M : ℕ → ℝ}
  {μ : Measure (Space ι)}

namespace Comparison
variable (c : Comparison μ nMin)

lemma adapted_cost (q : Gate r) (f : Envelope) (hj : 1 ≤ J)
    (σ : Param) (hm : ∀ n, 0 ≤ M n) (n i : ℕ) :
    c.output n * f.cost (fourth σ) (stageWidth i) n (c.adapted M n) ≤
      (c.configure q f hj).C n^(i+1) * σ.val⁻¹^(c.configure q f hj).P * (1+M n) := by
  let A := c.output n * (1+f.C n) * (1+c.input n)
  have ha := c.in_ge n
  have hb := c.out_ge n
  have hn := hm n
  have hc := f.nn n
  have hi := σ.property.1
  have hw := (stageWidth i).property.1
  have he : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hb (le_add_of_nonneg_right hc))
    (le_add_of_nonneg_right (zero_le_one.trans ha))
  have hv : 1 + c.adapted M n ≤ (1+c.input n)*(1+M n) := by
    unfold adapted;linarith
  have hpow : (fourth σ).val⁻¹^f.P = σ.val⁻¹^(4*f.P) := by
    rw [pow_mul,inv_pow σ.val 4];rfl
  rw [Envelope.cost,hpow]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (absorb i (f.A n) he)
      (pow_nonneg (inv_pos.mpr hi).le (4*f.P))) (by positivity : 0 ≤ 1+M n))
  calc
    _ ≤ c.output n * ((1+f.C n) * (stageWidth i).val⁻¹^(f.A n) *
        σ.val⁻¹^(4*f.P) * ((1+c.input n)*(1+M n))) := by
      have hi' := zero_le_one.trans ha
      have ho := zero_le_one.trans hb
      unfold adapted at *
      gcongr
      · linarith
    _ = _ := by unfold A;ring

theorem accepts (q : Gate r) (f : Envelope) (hj : 1 ≤ J)
    (hm : ∀ n, 0 ≤ M n) :
    Accept f (stageRadius i) (fourth σ) (stageWidth i) (c.adapted M) r
      ((c.configure q f hj).high μ nMin i σ.val M) := by
  intro g h _ hg n _
  have he : Tame.inBall g := inside_enlarge h (stage_inside i)
  exact (c.to_sob n g he).trans
    ((mul_le_mul_of_nonneg_left (hg n) (zero_le_one.trans (c.out_ge n))).trans
      (c.adapted_cost q f hj σ hm n i))

end Comparison

theorem base_fourth (b : Budget) :
    Base (stageRadius i) (fourth σ) (stageWidth i) r (b.high μ nMin i σ.val M) =
      b.base μ nMin r i σ.val M := by
  funext g;rw [Base,Budget.base,sqrt_fourth];rfl

theorem tiny_fourth (b : Budget) :
    Residue (stageRadius i) (fourth σ) (stageWidth i) r N b.J (b.high μ nMin i σ.val M) =
      b.tiny μ nMin r N i σ.val M := by
  funext g
  rw [Residue,Budget.tiny,base_fourth,Small,
    show (fourth σ).val^(N-1) = σ.val^(4*(N-1)) by rw [pow_mul];rfl]
  rfl

end HaefligerThurston.Post
