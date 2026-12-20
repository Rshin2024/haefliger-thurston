import TransportCore.DiagramVertex

/-! Pointwise product over independent parameter sets. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples

namespace Family

def join (F : Family π X) (H : Family π Y) : Family π (X × Y) where
  vertex u := F.vertex u.1 * H.vertex u.2
  value t := F.value (t.map Prod.fst) * H.value (t.map Prod.snd)
  valid u := by rw [Bary.map_point,Bary.map_point,F.valid,H.valid,map_mul]

lemma join_pull (F : Family π X) (H : Family π Y) (f : Z → X) (g : V → Y) :
    join (F.pull f) (H.pull g) = (F.join H).pull (Prod.map f g) := rfl

lemma join_assoc (F : Family π X) (H : Family π Y) (K : Family π Z) :
    (F.join H).join K = (F.join (H.join K)).pull (fun p => (p.1.1,p.1.2,p.2)) := by
  apply Family.ext
  · funext x; exact mul_assoc _ _ _
  · funext t; exact mul_assoc _ _ _

lemma one_left (F : Family π Y) :
    (point π X 1).join F = F.pull Prod.snd := by
  apply Family.ext
  · funext x;exact one_mul _
  · funext t
    dsimp only [join,point,pull];rw [map_one,one_mul]

lemma one_right (F : Family π X) :
    F.join (point π Y 1) = F.pull Prod.fst := by
  apply Family.ext
  · funext x;exact mul_one _
  · funext t
    dsimp only [join,point,pull];rw [map_one,mul_one]

end Family
end FiniteOrderTools.Diagram
