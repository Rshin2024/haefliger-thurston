import DiagramTranslate

/-! The only global choice required on the spatial set is an
assignment of a center to each finite barycentric combination.
It will be affine on every sufficiently small configuration. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} {π : G → A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples


structure Mean (X : Type) where
  center : Bary X → X
  point : ∀ x, center (Bary.atPoint x) = x

namespace Mean
variable (c : Mean X)

def blend (t : Bary Bool) (x y : X) := c.center (t.map (fun a => if a then y else x))

lemma first (x y : X) : c.blend (Bary.atPoint false) x y = x := c.point _

lemma last (x y : X) : c.blend (Bary.atPoint true) x y = y := c.point _

lemma fixed (t : Bary Bool) (x : X) : c.blend t x x = x := by
  simp only [blend,ite_self,Bary.map_const,point]

variable [Monoid G] (ρ : G →* Function.End X)

def style : Style ρ where
  sectionAt t x := c.center (t.map (fun g => ρ g x))
  point g := by funext x;exact c.point _
  blend t u v x := c.blend t (u x) (v x)
  start u v := by funext x;exact c.first _ _
  finish u v := by funext x;exact c.last _ _
  fixed t u := by funext x;exact c.fixed _ _

theorem equivariant : (c.style ρ).Right where
  section_right g t := by
    funext x
    change c.center (t.map (fun a => ρ (a*g) x)) = c.center (t.map (fun a => ρ a (ρ g x)))
    simp only [map_mul];rfl
  blend_right _ _ _ _ := rfl

end Mean
end HaefligerThurston.Diagram
