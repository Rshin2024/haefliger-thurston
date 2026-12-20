import Pair.LTrans
import Pair.LEval

/-!
# A linear reading of the measured derivative tensors

At label a evaluate all slots on the inverse derivative applied to the
unit frequency. This functional intertwines pullback with reindexing
pointwise and needs no shift of an almost-everywhere assertion.
-/
noncomputable section
namespace HTPair.Local
open MeasureTheory
variable {d : Shape} {G : Type} [Group G] (P : Dynamics d G)

def direction (y : P.Y) (a : G) (q : Freq d) : E d :=
  P.A a⁻¹ (P.T a y) (unit d q)

def evaluate (y : P.Y) (a : G) (q : Freq d) (V : Tensor d) : ℝ :=
  dot (power (direction P y a q)) V

lemma direction_one (y : P.Y) (q : Freq d) : direction P y 1 q = unit d q := by
  simp [direction,P.A_one]

lemma direction_tie {y : P.Y} {a b : G} (ht : P.tie y a b) (q : Freq d) :
    direction P y a q = direction P y b q := by
  have e : P.A a⁻¹ (P.T a y) * P.A a y = 1 := by
    rw [← P.A_mul,inv_mul_cancel,P.A_one]
  have f : P.A b y * P.A b⁻¹ (P.T b y) = 1 := by
    have T : P.T b⁻¹ (P.T b y) = y := by rw [← P.T_mul,inv_mul_cancel,P.T_one]
    have k := (P.A_mul b b⁻¹ (P.T b y)).symm
    rwa [T,mul_inv_cancel,P.A_one] at k
  have i : P.A a⁻¹ (P.T a y) = P.A b⁻¹ (P.T b y) := by
    rw [← mul_one (P.A a⁻¹ _), ← f, ← mul_assoc, ← P.tie_A ht, e, one_mul]
  unfold direction
  rw [i]

lemma direction_mul (y : P.Y) (a h : G) (q : Freq d) :
    P.A h y (direction P y a q) = direction P (P.T h y) (a*h⁻¹) q := by
  have t : P.T (a*h⁻¹) (P.T h y) = P.T a y := by
    rw [← P.T_mul,inv_mul_cancel_right]
  have u : P.T a⁻¹ (P.T a y) = y := by rw [← P.T_mul,inv_mul_cancel,P.T_one]
  unfold direction
  rw [t,mul_inv_rev,inv_inv,P.A_mul,u]
  rfl

lemma direction_trans (y : P.Y) (a : G) (q : Freq d) :
    inner ℝ (direction P y a q) (trans (P.A a y) q.val) = ‖q.val‖ := by
  rw [inner_trans,direction_mul P y a a q,mul_inv_cancel,direction_one,inner_freq]

lemma evaluate_mul (y : P.Y) (a h : G) (q : Freq d) (V W : Tensor d) :
    evaluate P y a q (V + pull (P.A h y) W) =
      evaluate P y a q V + evaluate P (P.T h y) (a*h⁻¹) q W := by
  have add (u v w : Tensor d) : dot u (v + w) = dot u v + dot u w := by
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  unfold evaluate
  rw [add,dot_pull,direction_mul]

lemma evaluate_zero (y : P.Y) (a : G) (q : Freq d) :
    evaluate P y a q 0 = 0 := by simp [evaluate,dot]

lemma evaluate_power (y : P.Y) (a : G) (q : Freq d) (c : ℝ) (v : E d) :
    evaluate P y a q (c • power v) = c * (inner ℝ (direction P y a q) v)^d.d := by
  unfold evaluate
  rw [← dot_power]
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma evaluate_hit {y : P.Y} {a : G} (ht : P.tie y a 1) (q : Freq d) (c : ℝ) :
    evaluate P y a q (c • power (unit d q)) = c := by
  rw [evaluate_power,direction_tie P ht,direction_one,
    real_inner_self_eq_norm_sq,norm_unit,one_pow,one_pow,mul_one]

lemma direction_meas (a : G) :
    Measurable (fun x : P.Y × Freq d => direction P x.1 a x.2) := by
  have m : Measurable (fun x : P.Y × Freq d => P.T a x.1) :=
    (P.T_meas a).comp measurable_fst
  have t : Measurable (fun x : P.Y × Freq d => x.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have u : Measurable (fun x : P.Y × Freq d => unit d x.2) :=
    t.norm.inv.smul t
  have he : Continuous (fun x : P.Y × E d => P.A a⁻¹ x.1 x.2) :=
    ((P.A_cont a⁻¹).comp continuous_fst).clm_apply continuous_snd
  exact he.measurable.comp (m.prodMk u)

lemma evaluate_meas (a : G) (V : P.Y × Freq d → Tensor d)
    (hV : ∀ j, Measurable fun x => V x j) :
    Measurable fun x : P.Y × Freq d => evaluate P x.1 a x.2 (V x) := by
  unfold evaluate dot power
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.mul ?_ (hV i)
  apply Finset.measurable_fun_prod
  intro j _
  exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (i j)).measurable.comp
    (direction_meas P a)

end HTPair.Local
