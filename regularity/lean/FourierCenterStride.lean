import FourierCenterCost
/-!
# A uniform stride for the whole central hierarchy

The same stride applies to every active grade and every nominal
radius. It is chosen from dimension, final precision and column depth.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p k : ℕ} {R B : ℝ}

def stride (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) := (Price.all ι N p).bound.choose + 1
def level (ι : Type) [Fintype ι] [DecidableEq ι] (N p k : ℕ) := stride ι N p*k

lemma stride_pos (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) : 0 < stride ι N p :=
  Nat.succ_pos _

lemma level_mono (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) :
    Monotone (level ι N p) := fun _ _ e => Nat.mul_le_mul_left _ e

lemma level_advance (ι : Type) [Fintype ι] [DecidableEq ι] (N p k : ℕ) :
    level ι N p k+1 ≤ level ι N p (k+1) := by
  rw [level,level,Nat.mul_succ]
  exact Nat.add_le_add_left (stride_pos ..) _

lemma section_nn (n : ℕ) (hr : 0≤R) : 0 ≤ sectionCost n R := hr.trans (section_ge n hr)

lemma axis_one (ι : Type) [Fintype ι] (H : Radius) (m : ℕ) : 1 ≤ axisCost ι H m :=
  (basic ι (zero_le_one.trans (Stage.topRadius_one H m))).1

lemma product_nn (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ) (hr : 0≤R) :
    0 ≤ Stage.productPrice ι N m R := by unfold Stage.productPrice;positivity

lemma returned_ge (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n p : ℕ) (hr : 0≤R) :
    amount (centerCost ι H n R) (height ι H (n+1) p) ≤ returnCost ι H n p R :=
  (le_mul_of_one_le_left (amount_nn (hr.trans (center_ge _ _ _ hr)) _) (axis_one ι H (n+1))).trans
    (le_add_of_nonneg_right (section_nn n (hr.trans (base_ge _ _ _ hr))))

lemma returns_nn (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n p : ℕ) (hr : 0≤R) :
    0 ≤ returnCost ι H n p R :=
  (amount_nn (hr.trans (center_ge _ _ _ hr)) _).trans (returned_ge _ _ _ _ hr)

lemma test_ge (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) (hr : 0≤R) :
    amount R 1 + amount R (height ι H m p) ≤ testCost ι H m p R :=
  le_mul_of_one_le_left (add_nonneg (amount_nn hr _) (amount_nn hr _)) (axis_one _ _ _)

lemma test_nn (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) (hr : 0≤R) :
    0 ≤ testCost ι H m p R :=
  (add_nonneg (amount_nn hr _) (amount_nn hr _)).trans (test_ge _ _ _ _ hr)

lemma charge_nn (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (N p m : ℕ) (hr : 0≤R) :
    0 ≤ charge ι H N p m R :=
  add_nonneg (add_nonneg (product_nn _ _ _ hr) (returns_nn _ _ _ _ hr)) (test_nn _ _ _ _ hr)

structure Paid (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (N p m : ℕ)
    (R B : ℝ) : Prop where
  nn : 0 ≤ R
  product : Stage.productPrice ι N m R ≤ B
  restore : returnCost ι H m p R ≤ B
  test : testCost ι H m p R ≤ B

namespace Paid
variable (a : Paid ι H N p m R B)
include a
lemma labels : amount (centerCost ι H m R) (height ι H (m+1) p) ≤ B :=
  (returned_ge _ _ _ _ a.nn).trans a.restore
lemma center : centerCost ι H m R ≤ B :=
  (le_mul_of_one_le_left (a.nn.trans (center_ge _ _ _ a.nn)) (one_le_pow₀ (by norm_num))).trans
    a.labels
lemma base : baseCost ι H m R ≤ B :=
  ((section_ge m (a.nn.trans (base_ge ι H m a.nn))).trans
    (center_ge_section ι H m a.nn)).trans a.center
lemma section_bound : sectionCost m R ≤ B := by
  apply le_trans _ a.center
  apply le_trans _ (center_ge_section ι H m a.nn)
  exact mul_le_mul_of_nonneg_left (base_ge _ _ _ a.nn) (by positivity)
lemma row : axisCost ι H m*amount R 1 ≤ B :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (amount_nn a.nn _))
    (zero_le_one.trans (axis_one ι H m))).trans a.test
lemma row_labels : amount R 1 ≤ B :=
  (le_mul_of_one_le_left (amount_nn a.nn _) (axis_one ι H m)).trans a.row
lemma initial : axisCost ι H m * amount R (height ι H m p) ≤ B :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (amount_nn a.nn _))
    (zero_le_one.trans (axis_one ι H m))).trans a.test
lemma initial_labels : amount R (height ι H m p) ≤ B :=
  (le_mul_of_one_le_left (amount_nn a.nn _) (axis_one ι H m)).trans a.initial
end Paid

lemma exponent_large (s : Schedule ι H N) : 2 ≤ exponent ι N := by
  by_contra! h
  have hr : 0<s.R := by linarith [s.limits.large]
  have e := (prices ι N s.limits).logs
  have he : s.R^exponent ι N ≤ s.R :=
    (pow_le_pow_right₀ (by linarith [s.limits.large] : 1≤s.R) (show exponent ι N ≤ 1 by omega)).trans_eq
      (pow_one _)
  linarith [pow_pos hr (logExp ι N)]

theorem paid (s : Schedule ι H N) (p k : ℕ) (e : m ≤ N) :
    Paid ι H N p m (s.bound (level ι N p k)) (s.bound (level ι N p (k+1))) := by
  let i := level ι N p k
  let x : Price.Instance := ⟨H,s.t,s.rad i,s.bound i,s.range i⟩
  have h₁ := (Price.all ι N p).bound.choose_spec x
  have h₂ : charge ι H N p m (s.bound i) ≤ (s.bound i)^(Price.all ι N p).bound.choose :=
    (Finset.single_le_sum (f:=fun j => charge ι H N p j (s.bound i))
      (fun j _ => charge_nn ι H N p j (s.nn i))
      (mem_range.mpr (Nat.lt_succ_of_le e))).trans h₁
  have hb : (Price.all ι N p).bound.choose ≤ (exponent ι N)^stride ι N p :=
    (Nat.le_succ _).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (exponent_large s) _))
  have h₃ := h₂.trans (pow_le_pow_right₀ (by linarith [s.big i]) hb)
  have e' : (s.bound i)^(exponent ι N ^ stride ι N p) = s.bound (level ι N p (k+1)) := by
    unfold i level Schedule.bound
    rw [Nat.mul_succ,pow_add,pow_mul s.R]
  have q := h₃.trans_eq e'
  have a := product_nn ι N m (s.nn i)
  have b := returns_nn ι H m p (s.nn i)
  have c := test_nn ι H m p (s.nn i)
  unfold charge at q
  exact ⟨s.nn i,by unfold i at *;linarith,by unfold i at *;linarith,by unfold i at *;linarith⟩

end HaefligerThurston.Fourier.Center
