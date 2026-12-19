import GridAverage
import GridSection

/-! Spatially varying dyadic subdivisions. The selector λ is a smooth
spatial function when this is used on plots. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
abbrev Parameter (Ω X : Type) := Ω → Bary X
abbrev Weight (Ω : Type) := Ω → Set.Icc (0:ℝ) 1

def constant (Ω : Type) (x : X) : Parameter Ω X := fun _ => Bary.atPoint x
def change (Ω : Type) (f : X → Y) (u : Parameter Ω X) : Parameter Ω Y :=
  fun x => (u x).map f
def blend (w : Weight Ω) (a : Parameter Ω X × Parameter Ω X) : Parameter Ω X :=
  fun x => Bary.mix (w x) (a.1 x) (a.2 x)

lemma change_blend (w : Weight Ω) (f : X → Y) :
    change Ω f ∘ blend w = blend w ∘ Prod.map (change Ω f) (change Ω f) := rfl

def split (w : Weight Ω) (X : Type) : Raw (Parameter Ω X) →+ Raw (Parameter Ω X) :=
  (reindex (blend w)).comp (divide _)

lemma split_empty (w : Weight Ω) : split w X (word []) = word [] := by
  rw [split,AddMonoidHom.comp_apply,divide_nil,reindex_word,List.map_nil]

lemma split_comm (w : Weight Ω) (z : Raw (Parameter Ω X)) :
    boundary _ (split w X z) = split w X (boundary _ z) := by
  rw [split,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←reindex_boundary,divide_boundary]

lemma split_natural (w : Weight Ω) (f : X → Y) (z : Raw (Parameter Ω X)) :
    reindex (change Ω f) (split w X z) = split w Y (reindex (change Ω f) z) := by
  rw [split,split,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,reindex_comp,←divide_map,
    reindex_comp,change_blend]

def mesh (Ω X : Type) : List (Weight Ω) → Raw X →+ Raw (Parameter Ω X)
  | [] => reindex (constant Ω)
  | w :: a => (split w X).comp (mesh Ω X a)

lemma mesh_cons (w : Weight Ω) (a : List (Weight Ω)) (z : Raw X) :
    mesh Ω X (w::a) z = split w X (mesh Ω X a z) := rfl

lemma mesh_nil (Ω : Type) (z : Raw X) :
    mesh Ω X [] z = reindex (constant Ω) z := rfl

lemma mesh_empty (a : List (Weight Ω)) : mesh Ω X a (word []) = word [] := by
  induction a with
  | nil => rw [mesh_nil,reindex_word,List.map_nil]
  | cons w a ih => rw [mesh_cons,ih,split_empty]

lemma mesh_comm (a : List (Weight Ω)) (z : Raw X) :
    boundary _ (mesh Ω X a z) = mesh Ω X a (boundary X z) := by
  induction a with
  | nil => rw [mesh_nil,mesh_nil,reindex_boundary]
  | cons w a ih => rw [mesh_cons,mesh_cons,split_comm,ih]

lemma mesh_natural (a : List (Weight Ω)) (f : X → Y) (z : Raw X) :
    reindex (change Ω f) (mesh Ω X a z) = mesh Ω Y a (reindex f z) := by
  induction a with
  | nil =>
    rw [mesh_nil,mesh_nil,reindex_comp,reindex_comp]
    rfl
  | cons w a ih => rw [mesh_cons,split_natural,ih,mesh_cons]

end HaefligerThurston.Diagram.Grid
