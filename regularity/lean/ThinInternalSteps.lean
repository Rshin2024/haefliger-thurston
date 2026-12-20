import ThinInternalWeight
import ThinArrayIdentify

/-!
# Spacing on a straight translation track

The direction of the track is any unit vector in the narrow factor.
Its length is exp(-C), the number of steps is ceil(exp(E)), and each
input strip is eventually narrower than one fourth of a step.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Real Set Metric Assembly

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : Weight I}

structure Track (a b : Weight I) (D : Type) [NormedAddCommGroup D] extends Gap a b where
  dir : D
  unit : ‖dir‖ = 1

namespace Track

variable (T : Track a b D)

def spanAt (i : I) := exp (-T.collar.val i)
def count (_T : Track a b D) (i : I) := ⌈exp (b.val i)⌉₊
def spacing (i : I) := T.spanAt i / T.count i

omit [NormedSpace ℝ D] in
lemma count_eq (i : I) : T.count i = ⌈exp (b.val i)⌉₊ := rfl

omit [NormedSpace ℝ D] in
lemma count_pos (i : I) : 0 < T.count i := by rw [count_eq];exact Nat.ceil_pos.mpr (exp_pos _)

omit [NormedSpace ℝ D] in
lemma count_high (i : I) : (T.count i : ℝ) ≤ 2 * exp (b.val i) := by
  rw [count_eq]
  linarith [Nat.ceil_lt_add_one (exp_pos (b.val i)).le,one_le_exp (b.positive i).le]

omit [NormedSpace ℝ D] in
lemma count_low (i : I) : exp (b.val i) ≤ T.count i := by rw [count_eq];exact Nat.le_ceil _

omit [NormedSpace ℝ D] in
lemma distance_pos (i : I) : 0 < T.spacing i :=
  div_pos (exp_pos _) (by exact_mod_cast T.count_pos i)

omit [NormedSpace ℝ D] in
lemma distance_span (i : I) : T.spacing i ≤ T.spanAt i :=
  div_le_self (exp_pos _).le (by exact_mod_cast T.count_pos i)

omit [NormedSpace ℝ D] in
lemma finish (i : I) : T.count i * T.spacing i = T.spanAt i :=
  mul_div_cancel₀ _ (by exact_mod_cast (T.count_pos i).ne')

omit [NormedSpace ℝ D] in
lemma distance_rate : Rates.Rapid T.collar.val T.spacing := by
  have h := T.fast.rapid (c:=1) (u:=fun i => exp (-b.val i))
    zero_le_one (fun _ => (one_mul _).symm.le)
  apply h.smaller
  intro i
  rw [spacing,exp_neg,← one_div]
  exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (neg_nonpos.mpr (T.collar.nonneg i)))
    (exp_pos _) (T.count_low _)

omit [NormedSpace ℝ D] in
lemma distance_cost : Moderate b.val (fun i => (T.spacing i)⁻¹) := by
  refine ⟨fun i => (inv_pos.mpr (T.distance_pos i)).le,2,2,by norm_num,by norm_num,?_⟩
  intro i
  change (T.spacing i)⁻¹ ≤ 2 * exp (2 * b.val i)
  rw [spacing,inv_div,spanAt,div_eq_mul_inv,← exp_neg,neg_neg]
  apply (mul_le_mul_of_nonneg_right (T.count_high i) (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [T.le i])) (by norm_num)

omit [NormedSpace ℝ D] in
lemma narrow (w : Witness b) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ i in cofinite, exp (-w.val i)*R ≤ T.spacing i/4 := by
  have h := T.distance_cost.cost w.exponential (fun _ => (exp_pos _).le)
  have k := rate_scale hr h
  filter_upwards [rate_little b.proper.diverge k (show (0:ℝ) < 1/4 by norm_num)] with i hi
  simp only [Pi.mul_apply] at hi
  have g := mul_le_mul_of_nonneg_right hi (T.distance_pos i).le
  rw [mul_assoc R, mul_right_comm _ _ (T.spacing i),inv_mul_cancel₀ (T.distance_pos i).ne',
    one_mul] at g
  linarith

def jump (P : Type) [NormedAddCommGroup P] (i : I) (j : ℕ) : D × P :=
  (((j:ℝ) * T.spacing i) • T.dir,0)

variable {i : I} {j k : ℕ}

omit [NormedSpace ℝ P] in
lemma jump_succ (P : Type) [NormedAddCommGroup P] (i : I) (j : ℕ) :
    T.jump P i (j+1) = T.jump P i j + T.jump P i 1 := by
  simp [jump,add_mul,add_smul]

omit [NormedSpace ℝ P] in
lemma jump_bound (P : Type) [NormedAddCommGroup P] (h : j ≤ T.count i) :
    ‖(T.jump P i j).1‖ ≤ T.spanAt i := by
  rw [jump,norm_smul,T.unit,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.distance_pos i).le)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (T.distance_pos i).le).trans_eq (T.finish i)

omit [NormedSpace ℝ P] in
lemma jump_step (P : Type) [NormedAddCommGroup P] (i : I) :
    ‖T.jump P i 1‖ = T.spacing i := by
  simp [jump,Prod.norm_def,norm_smul,T.unit,Real.norm_of_nonneg (T.distance_pos i).le,
    (T.distance_pos i).le]

omit [NormedSpace ℝ P] in
lemma separated (P : Type) [NormedAddCommGroup P] (i : I) (h : j < k) :
    T.spacing i ≤ ‖(T.jump P i k).1 - (T.jump P i j).1‖ := by
  simp only [jump,← sub_smul,← sub_mul,norm_smul,T.unit,mul_one,Real.norm_eq_abs]
  have hl : (j:ℝ)+1 ≤ k := by exact_mod_cast h
  exact (le_mul_of_one_le_left (T.distance_pos i).le (by linarith : 1 ≤ (k:ℝ)-j)).trans
    (le_abs_self _)

end Track
end HaefligerThurston.ThinArray.Internal
