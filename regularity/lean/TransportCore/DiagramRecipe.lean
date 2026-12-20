import TransportCore.DiagramDraw

/-! Operations on family chains determined by natural operations
on the simplices of every parameter set. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples

variable [AddCommGroup V]

structure Recipe {G A : Type} (π : G → A) (V : Type) [AddCommGroup V] where
  run : ∀ {X : Type}, Family π X → Normal X →+ V
  nat : ∀ {X Y : Type} (F : Family π Y) (f : X → Y) z,
    run (F.pull f) z = run F (induced f z)

namespace Recipe
variable (r : Recipe π V)

def value (c : Cell π) : V := r.run c.2 (simplex (whole c.1))

lemma value_label (F : Family π X) (v : List X) :
    r.value (label F v) = r.run F (simplex v) := by
  dsimp only [value,label]
  rw [r.nat,induced_simplex,label_whole]

lemma vanishes (c : Cell π) (e : erased c) : r.value c = 0 := by
  obtain ⟨X,F,v,a,rfl⟩ := e
  rw [value_label]
  rcases a with rfl|h
  · rw [simplex_nil,map_zero]
  · rw [simplex_degenerate h,map_zero]

def map := applyCell r.value r.vanishes

lemma on_draw (F : Family π X) (z : Normal X) :
    r.map (draw F z) = r.run F z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init x xs => rw [draw_list,map,apply_gen,value_label]

end Recipe

lemma ext {f g : Chains π →+ V}
    (a : ∀ {X : Type} (F : Family π X) (z : Normal X), f (draw F z) = g (draw F z)) :
    f = g := by
  apply AddMonoidHom.ext
  intro u
  induction u using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | neg _ ih => rw [map_neg,map_neg,ih]
  | init n F => exact a _ _

def boundaryRecipe (π : G → A) : Recipe π (Chains π) where
  run {_} F := (draw F).comp (d _)
  nat F f z := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,draw_pull,induced_chain]

def D (π : G → A) := (boundaryRecipe π).map

lemma d_draw (F : Family π X) (z : Normal X) :
    D π (draw F z) = draw F (d X z) := Recipe.on_draw _ _ _

lemma square (a : Chains π) : D π (D π a) = 0 := by
  induction a using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | init n F => rw [d_draw,d_draw,d_sq,map_zero]

end FiniteOrderTools.Diagram
