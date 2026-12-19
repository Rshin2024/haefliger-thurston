import WallFinalRows

/-! The relative construction preserves an integral resolution with
uniform polynomial row and primitive rates. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Relative
open Test
variable {b : Relative φ X} {g : I × J → Col (I × J) G}
    {x : Col (I × J) G} {y : Col I B} {z : Col J G}
    {i : I} {j : J}

namespace Efficient
variable (e : b.Efficient S T M p d)


def fillCost (p v w d : ℕ) : ℕ :=
  let a := 1+w+1
  let t := result p v d
  a+(0+(a+derive (p+1) t)+1+repairCost p t d (p+1))+1

def nextCost (p t d : ℕ) := max (result p t d) (fillCost p t t d)

include e

theorem final_fill {u : Y.Filler} (g : S.limited h Y.row M (p+1) v)
    (a : S.quick Y u M p w) :
    (joint S T).quick (b.matrix Y) (b.fill u) M p (fillCost p v w d) := by
  intro k n t x z
  have s' := e.seed_bound a t z
  have f := e.final_rows g
  have q := (b.matrix Y).small
  have y := Test.differential q f (Nat.succ_le_succ t) s'
  have r := Test.sub (start z M) y
  have d' := e.correct_bound q f t r (Nat.succ_le_succ t)
  simp only [fill,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,defect_value]
  exact Test.sum s' d'

theorem uniform {u : Y.Filler} (g : S.limited h Y.row M (p+1) t) (a : S.quick Y u M p t) :
    (joint S T).limited (ht h l) (b.matrix Y).row M (p+1) (nextCost p t d) ∧
    (joint S T).quick (b.matrix Y) (b.fill u) M p (nextCost p t d) :=
  ⟨limited_more (e.final_rows g) (le_max_left _ _),
    quick_more (e.final_fill g a) (le_max_right _ _)⟩

end Efficient

lemma drop_fill (b : Relative φ X) (u : Y.Filler) (n : ℕ) (x : Col (I × J) G) :
    b.drop ((b.fill u).value n x) = u.value n (b.drop x) := by
  simp only [fill,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add,correct_zero,add_zero,
    seed_value,drop_place]

end Relative
end HaefligerThurston.Wall.Tuples
