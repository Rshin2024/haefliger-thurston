import DiagramPath

/-! Homotopy, exact projection kernel, and grading. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

namespace Style
variable (s : Style π)


lemma boundary_path (F : Family π X) (x : Normal X) :
    D π (s.H (draw F x)) + s.H (D π (draw F x)) =
      draw F x - s.lift (P π (draw F x)) := by
  have l : interval ∈ level Bool 1 := gen_degree false [true]
  rw [H_draw,d_draw,d_draw,H_draw,pair_leibniz l,interval_d,
    show ∀ y, sign (Normal (Bool × X)) 1 y = -y from fun _ => rfl,
    map_add,map_neg,neg_add_cancel_right,map_sub,AddMonoidHom.sub_apply,
    single_pair,single_pair,map_sub]
  rw [←draw_pull,←draw_pull,vertex_draw,lift,←draw_pull]
  rw [show (fun y : X => (true,y)) = side true from rfl,
    show (fun y : X => (false,y)) = side false from rfl,s.endpoint,s.beginning]

theorem homotopy (x : Chains π) :
    D π (s.H x) + s.H (D π x) = x - s.lift (P π x) := by
  induction x using Diagram.induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,←neg_add,ih,neg_sub_neg,neg_sub]
  | add _ _ ih ik =>
    simp only [map_add]
    rw [add_add_add_comm,ih,ik,sub_add_sub_comm]
  | init n F => exact s.boundary_path _ _

lemma erased_path (F : Family π X) (x : Normal X) :
    P π (s.H (draw F x)) = 0 := by
  rw [H_draw,vertex_draw]
  let f : Bool → Bool := fun _ => false
  have g : induced f interval = 0 := by
    rw [interval,induced_simplex]
    exact simplex_degenerate (.repeated ..)
  have e := pair_natural f (id : X → X) interval x
  rw [g,map_zero,AddMonoidHom.zero_apply] at e
  have t := congrArg (induced (s.path F).vertex) e.symm
  rw [induced_comp,map_zero] at t
  exact t

theorem projected (x : Chains π) : P π (s.H x) = 0 := by
  induction x using Diagram.induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | init n F => exact s.erased_path _ _

lemma rise {x : Chains π} (u : x ∈ grade π n) : s.H x ∈ grade π (n+1) := by
  apply map_of_span _ u
  rintro _ ⟨Y,F,v,e,rfl⟩
  rw [H_draw,add_comm n 1]
  exact draw_grade _ (pair_level (show interval ∈ level Bool 1 from gen_degree false [true])
    (simplex_grade e))

def split : Wall.Split (forget π) where
  lift := s.lift
  section_eq := s.rightInverse
  deg := draw_grade s.simplexFamily
  H := s.H
  rise := s.rise
  projected := s.projected
  filler x e := by
    change P π x = 0 at e
    rw [show (ring π).d = D π from rfl,s.homotopy,e,map_zero,sub_zero]

end Style
end HaefligerThurston.Diagram
