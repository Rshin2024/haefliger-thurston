import TransportCore.DiagramAlgebra

/-! Actual algebra map on normalized integral chains. A realization
style supplies the affine section and its straight prism. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


def shape (π : G →* A) : Wall.Shape (ring π) where
  grade := grade π
  unit := draw_grade (Family.point π Unit 1) (gen_degree () [])
  bottom := bottom
  down := down
  mul := product_grade
  parity := on_grade
  positive h := supported_eps (projection_grade h)

def forget (π : G →* A) : Wall.Map (shape π) (Wall.Tuples.shape G) where
  f := evaluate π
  chain := projection_d
  deg := projection_grade
  eps _ := rfl

structure Style (π : G →* A) where
  sectionAt : Bary G → A
  point : ∀ g, sectionAt (Bary.atPoint g) = π g
  blend : Bary Bool → A → A → A
  start : ∀ u v, blend (Bary.atPoint false) u v = u
  finish : ∀ u v, blend (Bary.atPoint true) u v = v
  fixed : ∀ b u, blend b u u = u

namespace Style
variable (s : Style π)

def simplexFamily : Family π G where
  vertex := id
  value := s.sectionAt
  valid := s.point

def lift := draw s.simplexFamily

theorem rightInverse (x : Normal G) : P π (s.lift x) = x := by
  rw [lift,vertex_draw]
  exact induced_id _

lemma point_eq (g : G) : s.lift (simplex [g]) = vertex π g := by
  rw [lift]
  have e := draw_pull s.simplexFamily (fun _ : Unit => g) (simplex [()])
  rw [Family.pull_const,induced_simplex] at e
  exact e.symm

end Style
end FiniteOrderTools.Diagram
