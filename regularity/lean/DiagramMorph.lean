import DiagramBalanceMap

/-! A simultaneous change of vertex and parameter values, including
diagonal embeddings and restrictions of colors. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G H K A B C : Type} [Monoid G] [Monoid H] [Monoid K]
    [Monoid A] [Monoid B] [Monoid C] {π : G →* A} {ρ : H →* B} {σ : K →* C}
    {X Y I J : Type} {n m : ℕ}

structure Morph {G H A B : Type} [Monoid G] [Monoid H] [Monoid A] [Monoid B]
    (π : G →* A) (ρ : H →* B) where
  points : G →* H
  maps : A →* B
  comm : ∀ g, maps (π g) = ρ (points g)

namespace Morph
variable (f : Morph π ρ)

def send (F : Family π X) : Family ρ X where
  vertex x := f.points (F.vertex x)
  value t := f.maps (F.value t)
  valid x := by rw [F.valid,f.comm]

def recipe : Recipe π (Chains ρ) where
  run F := draw (f.send F)
  nat F g z := draw_pull (f.send F) g z

def apply := f.recipe.map

lemma on_draw (F : Family π X) (z : Normal X) :
    f.apply (draw F z) = draw (f.send F) z := f.recipe.on_draw _ _

lemma point (g : G) : f.apply (vertex π g) = vertex ρ (f.points g) := by
  have t : f.send (Family.point π Unit g) = Family.point ρ Unit (f.points g) := by
    apply Family.ext
    · rfl
    · exact funext fun _ => f.comm _
  rw [vertex,on_draw,t];rfl

lemma join (F : Family π X) (H' : Family π Y) :
    f.send (F.join H') = (f.send F).join (f.send H') := by
  apply Family.ext
  · exact funext fun _ => map_mul _ _ _
  · exact funext fun _ => map_mul _ _ _

lemma mul (a b : Chains π) : f.apply (a*b) = f.apply a * f.apply b := by
  induction a using Diagram.induction with
  | zero => simp
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | init n F =>
    induction b using Diagram.induction with
    | zero => simp
    | neg _ ih => simp only [mul_neg,map_neg,ih]
    | add _ _ ih ik => simp only [mul_add,map_add,ih,ik]
    | init m H => rw [times,on_draw,on_draw,on_draw,join,times]

def algebra : Chains π →+* Chains ρ where
  __ := f.apply
  map_mul' := f.mul
  map_one' := by
    change f.apply (vertex π 1) = vertex ρ 1
    rw [point,map_one]

lemma preserves {x : Chains π} (a : x ∈ grade π n) : f.apply x ∈ grade ρ n := by
  apply map_of_span _ a
  rintro _ ⟨Z,F,t,b,rfl⟩
  rw [on_draw]
  exact draw_grade _ (simplex_grade b)

lemma commutes (x : Chains π) : f.apply (D π x) = D ρ (f.apply x) := by
  apply DFunLike.congr_fun (Diagram.ext (f:=f.apply.comp (D π)) (g:=(D ρ).comp f.apply) _) x
  intro X F z
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d_draw,on_draw,on_draw,d_draw]

lemma parity_eq (x : Chains π) : f.apply (parity π x) = parity ρ (f.apply x) := by
  apply DFunLike.congr_fun (Diagram.ext (f:=f.apply.comp (parity π))
    (g:=(parity ρ).comp f.apply) _) x
  intro X F z
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,parity_draw,on_draw,on_draw,parity_draw]

end Morph
end HaefligerThurston.Diagram
