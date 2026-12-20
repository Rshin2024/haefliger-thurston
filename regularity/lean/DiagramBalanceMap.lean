import DiagramTranslate
import DiagramLinkEquation

/-! The evaluation splitting commutes with quotient by constant
right translations, for every equivariant interpolation style. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples


def constantMap (π : G →* A) : G →* Chains π where
  toFun := vertex π
  map_one' := rfl
  map_mul' a b := (point_times (π:=π) a b).symm

def pointMap (G : Type) [Monoid G] : G →* Normal G where
  toFun g := simplex [g]
  map_one' := rfl
  map_mul' a b := (mix_vertex (·*·) a b).symm

lemma vertex_grade (g : G) : vertex π g ∈ grade π 0 :=
  draw_grade _ (gen_degree () [])

lemma Style.Right.balanced {s : Style π} (e : s.Right) :
    Wall.Balanced s.split (constantMap π) (pointMap G) where
  unit g := vertex_grade (π:=π) g
  pass := projection_point (π:=π)
  lift := e.lift
  vertical := e.H

end HaefligerThurston.Diagram
