import HigherRealRatMotion

/-!
# Solving the group-coefficient equation for one generator

A height increasing by one along the generator permits a two-sided
recurrence on unrestricted cochains with at least one vertex. For
length zero we need the same difference equation on coefficients.
-/

noncomputable section
namespace HaefligerThurston.RationalCE.Motion
open Homogeneous

variable {G A : Type} [Group G] [AddCommGroup A] [Module ℚ A] {n : ℕ}
  (T : Motion G A) (g : G)

def recursion (f : C G A n) (k : ℤ) : C G A n :=
  Int.inductionOn' (motive := fun _ => C G A n) k 0 0
    (fun _ _ b => T.move g⁻¹ (f+b)) (fun _ _ b => T.move g b - f)

lemma recursion_step (f : C G A n) (k : ℤ) :
    T.move g (T.recursion g f (k+1)) - T.recursion g f k = f := by
  by_cases h : 0 ≤ k
  · unfold recursion
    rw [Int.inductionOn'_add_one h,T.move_mul,inv_mul_cancel,T.move_one,add_sub_cancel_right]
  · have e : T.recursion g f k = T.move g (T.recursion g f (k+1)) - f := by
      conv_lhs => rw [show k = k+1-1 by omega]
      unfold recursion
      rw [Int.inductionOn'_sub_one (by omega : k+1 ≤ 0)]
    rw [e,sub_sub_cancel]

theorem solve_move (height : G → ℤ) (inc : ∀ y, height (g*y) = height y + 1)
    (solve : ∀ a : A, ∃ b, T.tr g b - b = a) (f : C G A n) :
    ∃ b : C G A n, T.move g b - b = f := by
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := solve (f (nilVec G))
    refine ⟨fun _ => b,funext fun v => ?_⟩
    rw [show v = nilVec G from Subsingleton.elim _ _]
    exact hb
  | succ n =>
    refine ⟨fun v => T.recursion g f (height (v 0)) v,funext fun v => ?_⟩
    rw [Pi.sub_apply,move_apply,Function.comp_apply,L,inc]
    exact congrFun (T.recursion_step g f (height (v 0))) v

theorem solve_generator (height : G → ℤ) (inc : ∀ y, height (g*y) = height y + 1)
    (solve : ∀ a : A, ∃ b, T.tr g b - b = a)
    (f : C G A (n+2)) (hi : T.move g f = f) (hc : δ f = 0) :
    ∃ b : C G A (n+1), T.move g b = b ∧ δ b = f := by
  let v := ins (1:G) f
  have hv : δ v = f := by
    have h := ins_δ (1:G) f
    rw [hc,map_zero,eq_comm,sub_eq_zero] at h
    exact h.symm
  have he : δ (T.move g v - v) = 0 := by rw [map_sub,T.δ_move,hv,hi,sub_self]
  let u := ins (1:G) (T.move g v - v)
  have hu : δ u = T.move g v - v := by
    have h := ins_δ (1:G) (T.move g v - v)
    rw [he,map_zero,eq_comm,sub_eq_zero] at h
    exact h.symm
  obtain ⟨a,ha⟩ := T.solve_move g height inc solve u
  refine ⟨v - δ a,?_,by rw [map_sub,hv,square,sub_zero]⟩
  have h := congrArg δ ha
  rw [map_sub,T.δ_move,hu] at h
  rw [map_sub,eq_add_of_sub_eq h];abel

lemma move_inv {f : C G A n} (h : T.move g f = f) : T.move g⁻¹ f = f := by
  have he := T.move_mul g⁻¹ g f
  rw [h,mul_inv_cancel,T.move_one] at he
  exact he

end HaefligerThurston.RationalCE.Motion
