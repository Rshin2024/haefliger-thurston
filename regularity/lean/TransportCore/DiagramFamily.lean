import TransportCore.DiagramBary

/-! Families of maps with tagged vertices. Regularity is imposed as
a condition on individual terms separately. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}


@[ext] structure Family {G A : Type} (π : G → A) (X : Type) where
  vertex : X → G
  value : Bary X → A
  valid : ∀ x, value (Bary.atPoint x) = π (vertex x)

namespace Family

def pull (F : Family π Y) (f : X → Y) : Family π X where
  vertex x := F.vertex (f x)
  value t := F.value (t.map f)
  valid x := F.valid (f x)

@[simp] lemma pull_id (F : Family π X) : F.pull id = F := rfl
@[simp] lemma pull_pull (F : Family π Z) (g : Y → Z) (f : X → Y) :
    (F.pull g).pull f = F.pull (g ∘ f) := rfl

def point (π : G → A) (X : Type) (g : G) : Family π X where
  vertex _ := g
  value _ := π g
  valid _ := rfl

@[simp] lemma point_pull (g : G) (f : X → Y) :
    (point π Y g).pull f = point π X g := rfl

lemma pull_const (F : Family π X) (x : X) :
    F.pull (fun _ : Y => x) = point π Y (F.vertex x) := by
  apply Family.ext
  · rfl
  · funext p
    exact (congrArg F.value (p.map_const x)).trans (F.valid x)

lemma trivial {X : Type} [Subsingleton X] (F : Family π X) (x : X) :
    F = point π X (F.vertex x) := by
  exact (congrArg F.pull (show id = fun _ : X => x from funext fun t =>
    Subsingleton.elim _ _)).trans (F.pull_const x)

end Family
end FiniteOrderTools.Diagram
