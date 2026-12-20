import Pair.LRead
import Pair.LLong

/-!
# Exact contraction energy on a longitudinal tensor

The weighted scalar energy is the sum of the squared tensor coordinates
times the frequency norm to the power twice the order.
-/
noncomputable section
namespace HTPair.Local
open MeasureTheory Filter
variable {d : Shape} {G : Type} [Group G]

lemma power_energy (w : E d) (c : ℝ) :
    (∑ j : Ind d, ((c • power w) j)^2) = c^2 * (‖w‖^2)^d.d := by
  rw [← real_inner_self_eq_norm_sq, ← dot_power]
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_energy_eq (P : Dynamics d G) (y : P.Y) (a : G) (q : Freq d)
    (V : Tensor d) (h : Longitudinal (trans (P.A a y) q.val) V) :
    (‖trans (P.A a y) q.val‖^d.d * evaluate P y a q V)^2 =
      (‖q.val‖^d.d)^2 * ∑ j, (V j)^2 := by
  have hn : trans (P.A a y) q.val ≠ 0 := by
    intro he
    have k := direction_trans P y a q
    rw [he,inner_zero_right] at k
    exact (zero_lt_one.trans_le (norm_freq q).1).ne k
  obtain ⟨c,rfl⟩ := h.scalar hn
  rw [power_energy,evaluate_power,direction_trans,← pow_mul _ 2 d.d,
    Nat.mul_comm 2 d.d,pow_mul]
  ring

lemma evaluate_energy_le (P : Dynamics d G) (y : P.Y) (a : G) (q : Freq d)
    (V : Tensor d) (h : Longitudinal (trans (P.A a y) q.val) V) :
    (‖trans (P.A a y) q.val‖^d.d * evaluate P y a q V)^2 ≤
      ((2:ℝ)^d.d)^2 * ∑ j, (V j)^2 := by
  rw [evaluate_energy_eq P y a q V h]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_freq q).2 d.d
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable [Countable G] {P : Dynamics d G} {F : Fin d.p → G} {flatG : G → Prop}

lemma energy (data : TensorData P F flatG) (g : G) (i : Fin d.p) :
    ∃ w : P.Y × Freq d → ℝ, Integrable w (P.μ.prod (law d)) ∧
    ∀ᵐ x ∂P.μ.prod (law d), ∀ S : Finset G,
      (∀ a ∈ S, ∀ b ∈ S, P.tie x.1 a b → a = b) →
        (∑ a ∈ S, (‖trans (P.A a x.1) x.2.val‖^d.d *
          evaluate P x.1 a x.2 (data.V g i x.1 a x.2))^2) ≤ w x := by
  classical
  choose w hw hw' using data.energy g i
  refine ⟨fun x => ((2:ℝ)^d.d)^2 * ∑ j, w j x,?_,?_⟩
  · exact (integrable_finsetSum Finset.univ (f := w) fun j _ => hw j).const_mul _
  filter_upwards [ae_all_iff.mpr hw', ae_all_iff.mpr (data.long g i)] with x h hlong
  intro S hs
  refine (Finset.sum_le_sum fun a (_ : a ∈ S) =>
    evaluate_energy_le P x.1 a x.2 _ (hlong a)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j S hs) (by positivity)

end HTPair.Local
