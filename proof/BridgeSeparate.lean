import BridgeBoth

/-! Inverse coordinates and the two right actions. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


lemma old_new (h : I → ℕ) (z : Col (I × J) G) : back (target h z) = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add a v _ _ _ ih =>
    obtain ⟨i,j⟩ := a
    rw [map_add,map_add,ih,target_single,sign_natural,back_some,map_zero,add_zero]

lemma new_new (h : I → ℕ) (z : Col (I × J) G) : forth h (target h z) = z := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add a v _ _ _ ih =>
    obtain ⟨i,j⟩ := a
    rw [map_add,map_add,ih,target_single,sign_natural,forth_some,sign_twice]

lemma decompose (h : I → ℕ) (w : Col (I × Option J) G) :
    prior J (back w) + target h (forth h w) = w := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add a u _ _ _ ih =>
    rw [map_add,map_add,map_add (forth _),map_add,add_add_add_comm,ih]
    rcases a with ⟨i,_|j⟩
    · rw [back_none,prior_single,forth_none,map_zero,add_zero]
    · rw [back_some,map_zero,zero_add,forth_some,sign_natural,target_single,sign_twice]

lemma target_act (h : I → ℕ) (a : Normal G) (z : Col (I × J) G) :
    target h (Wall.act a z) = Wall.act a (target h z) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add t u _ _ _ ih =>
    obtain ⟨i,j⟩ := t
    rw [map_add,map_add,ih,map_add (target _),map_add (Wall.act _),act_single,target_single,
      target_single,sign_natural,act_single]

lemma back_act (a : Normal G) (w : Col (I × Option J) G) :
    back (Wall.act a w) = Wall.act a (back w) := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add t u _ _ _ ih =>
    rw [map_add,map_add,ih,map_add back,map_add (Wall.act _),act_single]
    rcases t with ⟨i,_|j⟩
    · rw [back_none,back_none,act_single]
    · rw [back_some,back_some,map_zero]

lemma forth_act (h : I → ℕ) (a : Normal G) (w : Col (I × Option J) G) :
    forth h (Wall.act a w) = Wall.act a (forth h w) := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add t u _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (forth _),map_add (Wall.act _),act_single]
    rcases t with ⟨i,_|j⟩
    · rw [forth_none,forth_none,map_zero]
    · rw [forth_some,forth_some,sign_natural,act_single]

end HaefligerThurston.Wall.Tuples.Bridge
