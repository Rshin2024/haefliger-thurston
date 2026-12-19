import DiagramForget

/-! The ordered prism is the shuffle of the interval with the
given family of parameters. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

namespace Style
variable (s : Style π)


def path (F : Family π X) : Family π (Bool × X) where
  vertex p := F.vertex p.2
  value t := s.blend (t.map Prod.fst) (s.sectionAt (t.map (F.vertex ∘ Prod.snd)))
    (F.value (t.map Prod.snd))
  valid x := by
    rw [Bary.map_point,Bary.map_point,Bary.map_point,s.point,F.valid,
      Function.comp_apply,s.fixed]

lemma path_pull (F : Family π Y) (f : X → Y) :
    s.path (F.pull f) = (s.path F).pull (Prod.map id f) := rfl

def side (b : Bool) (x : X) := (b,x)

lemma endpoint (F : Family π X) : (s.path F).pull (side true) = F := by
  apply Family.ext
  · rfl
  · funext t
    dsimp only [Family.pull,path,Bary.map_map]
    rw [show Prod.fst ∘ (side true : X → Bool × X) = (fun _ => true) from rfl,
      Bary.map_const,s.finish]
    rfl

lemma beginning (F : Family π X) :
    (s.path F).pull (side false) = s.simplexFamily.pull F.vertex := by
  apply Family.ext
  · rfl
  · funext t
    dsimp only [Family.pull,path,Bary.map_map]
    rw [show Prod.fst ∘ (side false : X → Bool × X) = (fun _ => false) from rfl,
      Bary.map_const,s.start]
    rfl

def interval := simplex [false,true]

def operator : Recipe π (Chains π) where
  run F := (draw (s.path F)).comp (pair interval)
  nat F f z := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,path_pull,
      draw_pull,←pair_natural,induced_id]

def H := s.operator.map

lemma H_draw (F : Family π X) (x : Normal X) :
    s.H (draw F x) = draw (s.path F) (pair interval x) :=
  s.operator.on_draw F x

lemma interval_d : d Bool interval = simplex [true] - simplex [false] := by
  have a := Tuples.contraction false (simplex [true])
  rw [cone_simplex,d_point,map_zero,add_zero,eps_point] at a
  have e : (Tuples.augmentation false).unit 1 = simplex [false] := by
    change Tuples.q Bool ((1:ℤ) • word [false]) = _
    rw [one_zsmul];rfl
  rw [e] at a
  exact a

end Style
end HaefligerThurston.Diagram
