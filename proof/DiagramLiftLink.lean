import DiagramData

/-! The lifted classes and oriented transition identities, using
the chosen right-constant equivariant interpolation. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Tensor Wall.Tuples.Paired
variable {G I J A : Type} [Group G] [Monoid A] {π : G →* A}
    {h : I → ℕ} {l : J → ℕ} {n : ℕ} {s : Style π}
    {U : Matrix (Wall.Tuples.shape G) h} {V : Matrix (Wall.Tuples.shape G) l}
    {x : Col I G} {y z : Col J G}


structure Lifted (s : Style π) (U : Matrix (Wall.Tuples.shape G) h)
    (n : ℕ) (x : Col I G) : Prop where
  degree : liftZ s U n x ∈ graded (shape π) h n
  positive : liftZ s U n x ∈ low (Chains π) h n
  closed : (liftModule s U).d (liftZ s U n x) ∈ rel (constantMap π) I
  eval : (forget π).send (liftZ s U n x) = x

structure Joined (s : Style π) (F : Arrow U V)
    (n : ℕ) (x : Col I G) (y z : Col J G) : Prop where
  degree : liftB s F n x y z ∈ graded (shape π) l (n+1)
  positive : liftB s F n x y z ∈ low (Chains π) l n
  relation : liftZ s V n y - (liftMap s F).apply (liftZ s U n x) -
    (liftModule s V).d (liftB s F n x y z) ∈ rel (constantMap π) J
  eval : (forget π).send (liftB s F n x y z) = -z
  eval_map : ∀ a, (forget π).send ((liftMap s F).apply a) = F.apply ((forget π).send a)

theorem lift_cycle (e : s.Right) (u : TupleCycle U n x) : Lifted s U n x where
  degree := s.split.cycle_grade _ u.grade
  positive := s.split.cycle_height _ u.low _
  closed := e.balanced.cycle (s.split.port U) u.grade (class_zero.mp u.closed)
  eval := s.split.cycle_evaluates _ _ _

theorem lift_link (e : s.Right) (u : TupleCycle U n x) (v : TupleCycle V n y)
    {F : Arrow U V} (a : TupleLink F n x y z) : Joined s F n x y z where
  degree := s.split.link_grade _ u.grade v.grade (AddSubgroup.neg_mem _ a.grade)
  positive := s.split.link_height _ u.low v.low (AddSubgroup.neg_mem _ a.low) _
  relation := e.balanced.link (s.split.port U) (s.split.port V) u.grade v.grade
    (AddSubgroup.neg_mem _ a.grade) (class_zero.mp u.closed) (class_zero.mp v.closed)
    (s.split.projectsArrow F) a.rev
  eval := s.split.link_evaluates _ _ _ _ _
  eval_map := (liftMap s F).sends (s.split.projectsArrow F)

end HaefligerThurston.Diagram
