import TransportCore.DiagramJoin

/-! The shuffle product on normalized family chains. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


def rightRecipe (F : Family π X) (x : Normal X) : Recipe π (Chains π) where
  run H := (draw (F.join H)).comp (pair x)
  nat H g y := by
    have e := Family.join_pull F H id g
    rw [Family.pull_id] at e
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,e,draw_pull,←pair_natural,induced_id]

lemma right_of_draw (F : Family π X) (x : Normal X) (H : Family π Y) (y : Normal Y) :
    (rightRecipe F x).map (draw H y) = draw (F.join H) (pair x y) :=
  Recipe.on_draw (rightRecipe F x) H y

def familyTimes (F : Family π X) : Normal X →+ Chains π →+ Chains π where
  toFun x := (rightRecipe F x).map
  map_zero' := by
    apply Diagram.ext
    intro Y H y
    rw [right_of_draw,map_zero,AddMonoidHom.zero_apply,map_zero,AddMonoidHom.zero_apply]
  map_add' x y := by
    apply Diagram.ext
    intro Y H z
    rw [right_of_draw,AddMonoidHom.add_apply,right_of_draw,right_of_draw,
      map_add,AddMonoidHom.add_apply,map_add]

lemma times_draw (F : Family π X) (x : Normal X) (H : Family π Y) (y : Normal Y) :
    familyTimes F x (draw H y) = draw (F.join H) (pair x y) :=
  right_of_draw _ _ _ _

def timesRecipe (π : G →* A) : Recipe π (Chains π →+ Chains π) where
  run F := familyTimes F
  nat F f z := by
    apply Diagram.ext
    intro Z H y
    have e := Family.join_pull F H f id
    rw [Family.pull_id] at e
    rw [times_draw,times_draw,e,draw_pull,←pair_natural,induced_id]

def shuffle (π : G →* A) : Chains π →+ Chains π →+ Chains π := (timesRecipe π).map

lemma shuffle_draw (F : Family π X) (x : Normal X) (H : Family π Y) (y : Normal Y) :
    shuffle π (draw F x) (draw H y) = draw (F.join H) (pair x y) := by
  have r : shuffle π (draw F x) = familyTimes F x := (timesRecipe π).on_draw F x
  rw [r,times_draw]

end FiniteOrderTools.Diagram
