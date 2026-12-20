import ThinScaleRatio

/-!
# Inserting the line chart at the last point of the track
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Line
open Rapid Real Set Filter
open HaefligerThurston.ThinArray.Internal.Positive (clip)

variable {I : Type} {A d : I → ℝ} {a : Weight I}

def dilation (r : ℝ) (hr : 0 < r) : Spatial ℝ where
  perm := {
    toFun := fun x => r*x
    invFun := fun x => r⁻¹*x
    left_inv := fun x => inv_mul_cancel_left₀ hr.ne' x
    right_inv := fun x => mul_inv_cancel_left₀ hr.ne' x }
  smooth := contDiff_const.mul contDiff_id
  inverse := contDiff_const.mul contDiff_id

lemma regular_dilation (h : Positive a d) :
    Regular a.val (fun i => dilation (d i) (h.pos i)) :=
  ⟨(Jets.identity _ _).scale (moderate_abs h.direct),
    (Jets.identity _ _).scale (moderate_abs h.inverse)⟩

def zoom (t : ℝ) : Spatial ℝ where
  perm := {
    toFun := fun x => exp t * x - 1
    invFun := fun y => exp (-t) * (y+1)
    left_inv := fun x => by dsimp only;rw [sub_add_cancel,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
    right_inv := fun y => by dsimp only;rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul,
      add_sub_cancel_right] }
  smooth := (contDiff_const.mul contDiff_id).sub contDiff_const
  inverse := contDiff_const.mul (contDiff_id.add contDiff_const)

lemma regular_zoom (ha : ∀ i, 0 ≤ A i) : Regular A (fun i => zoom (A i)) := by
  have hp : Moderate A (fun i => exp (A i)) :=
    ⟨fun _ => (exp_pos _).le,1,1,zero_le_one,zero_le_one,fun _ => by simp⟩
  have hm : Moderate A (fun i => exp (-A i)) := moderate_smaller (Moderate.one _)
    (fun _ => (exp_pos _).le) (fun i => exp_le_one_iff.mpr (neg_nonpos.mpr (ha i)))
  exact ⟨((Jets.identity A _).scale (moderate_abs hp)).add
    (Jets.constant A _ (fun _ => (-1:ℝ))) ha,
    ((Jets.identity A _).add (Jets.constant A _ (fun _ => (1:ℝ))) ha).scale (moderate_abs hm)⟩

def finalChart (h : Positive a d) (A : I → ℝ) (i : I) : Spatial ℝ :=
  (zoom (A i)).rev.after ((ratio h i).after (zoom (A i)))

lemma final_apply (h : Positive a d) (A : I → ℝ) (i : I) (x : ℝ) :
    (finalChart h A i).perm x = exp (-A i) * ((ratio h i).perm (exp (A i) * x - 1) + 1) := rfl

lemma regular_final (h : Positive a d) (ha : ∀ i, 0 ≤ A i)
    (he : ∀ᶠ i in cofinite, a.val i ≤ A i) : Regular A (finalChart h A) :=
  (regular_zoom ha).rev.after (((regular_ratio h).raise ha he).after (regular_zoom ha) ha) ha

lemma undo (t x : ℝ) : exp (-t) * (exp t * x) = x := by
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

lemma final_zero (h : Positive a d) {i : I} {x : ℝ} (hx : |exp (A i) * x| ≤ 1/4) :
    (finalChart h A i).perm x = x := by
  have hh : 1/2 ≤ |exp (A i) * x - 1| :=
    (show 1/2 ≤ -(exp (A i) * x - 1) by linarith [(abs_le.mp hx).2]).trans (neg_le_abs _)
  rw [final_apply,ratio_far h i hh,sub_add_cancel,undo]

lemma final_slope (h : Positive a d) {i : I} {x : ℝ}
    (hx : |exp (A i) * x| ≤ clip d⁻¹ i/4) :
    (finalChart h A i).perm (x + exp (-A i)) = d i*x + exp (-A i) := by
  rw [final_apply,mul_add (exp (A i)),← exp_add,add_neg_cancel,exp_zero,add_sub_cancel_right,
    ratio_near h hx,mul_add,mul_one,mul_left_comm,undo]

lemma final_move (h : Positive a d) (A : I → ℝ) (i : I) (x : ℝ) :
    |(finalChart h A i).perm x - x| ≤ exp (-A i) := by
  let z := exp (A i) * x - 1
  have e : (finalChart h A i).perm x - x = exp (-A i) * ((ratio h i).perm z - z) := by
    rw [final_apply]
    unfold z
    linear_combination undo (A i) x
  rw [e,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (ratio_move _ _ _)

end HaefligerThurston.ThinArray.Internal.Line
