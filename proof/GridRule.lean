import GridHom
import GridAvoids
import DiagramColors

/-! Spatial substitution on plots which have values in the actual
group at every parameter. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

variable {G H : Type} [Group G] [Monoid H] {π : G →* H}

abbrev model (G : Type) [Group G] := MonoidHom.id G

structure Evaluation (Ω G : Type) [Group G] where
  eval : (Ω → G) → G
  same : ∀ g, eval (fun _ => g) = g
  moves : ∀ f g, eval (fun x => f x * g) = eval f * g

def average (t : Bary (Parameter Ω X)) : Parameter Ω X := fun x => t.bind (fun u => u x)

namespace Evaluation
variable (E : Evaluation Ω G)

def substitute (F : Family (model G) X) : Family (model G) (Parameter Ω X) where
  vertex v := E.eval fun x => F.value (v x)
  value t := E.eval fun x => F.value (average t x)
  valid _ := rfl

lemma pull (F : Family (model G) Y) (f : X → Y) :
    E.substitute (F.pull f) = (E.substitute F).pull (change Ω f) := rfl

lemma fixed (F : Family (model G) X) :
    (E.substitute F).pull (constant Ω) = F := by
  apply Family.ext
  · funext x
    exact (E.same (F.value (Bary.atPoint x))).trans (F.valid x)
  · funext t
    exact E.same (F.value t)

lemma equivariant (F : Family (model G) X) (g : G) :
    E.substitute (F.move g) = (E.substitute F).move g := by
  apply Family.ext
  · funext v
    exact E.moves (fun x => F.value (v x)) g
  · funext t
    exact E.moves (fun x => F.value (average t x)) g

end Evaluation

structure Rule (Ω : Type) where
  op : ∀ X : Type, Raw X →+ Raw (Parameter Ω X)
  natural : ∀ {X Y : Type} (f : X → Y) z, reindex (change Ω f) (op X z) = op Y (reindex f z)
  empty : ∀ X : Type, q _ (op X (word [])) = 0

def top (a : List (Weight Ω)) : Rule Ω where
  op X := mesh Ω X a
  natural := mesh_natural a
  empty X := by rw [mesh_empty];exact simplex_nil

def straight (a : List (Weight Ω)) : Rule Ω where
  op := prism a
  natural := prism_maps a
  empty X := by rw [prism_empty,map_zero]

end HaefligerThurston.Diagram.Grid
