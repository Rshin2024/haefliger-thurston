import DiagramBalanceMap
import PairedCycle

/-! The sign conversion from the paired lift convention to the
telescope convention. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Tensor Wall.Tuples.Paired
variable {G I J A : Type} [Group G] [Monoid A] {π : G →* A}
    {h : I → ℕ} {l : J → ℕ} {n : ℕ} {s : Style π}
    {U : Matrix (Wall.Tuples.shape G) h} {V : Matrix (Wall.Tuples.shape G) l}
    {x : Col I G} {y z : Col J G}


lemma class_zero {x : Col I G} : classes x = 0 ↔ x ∈ rel (pointMap G) I :=
  (Wall.Tuples.Paired.translations I G).q_zero _

structure TupleCycle (U : Matrix (Wall.Tuples.shape G) h) (n : ℕ) (x : Col I G) : Prop where
  grade : x ∈ graded (Wall.Tuples.shape G) h n
  low : x ∈ Wall.low (Normal G) h n
  closed : classes (U.d x) = 0

structure TupleLink (F : Arrow U V) (n : ℕ) (x : Col I G) (y z : Col J G) : Prop where
  grade : z ∈ graded (Wall.Tuples.shape G) l (n+1)
  low : z ∈ Wall.low (Normal G) l n
  boundary : classes (F.apply x) - classes y = classes (V.d z)

lemma TupleLink.rev {F : Arrow U V} (a : TupleLink F n x y z) :
    y - F.apply x - V.d (-z) ∈ rel (pointMap G) J := by
  rw [←class_zero,map_sub,map_sub,map_neg,map_neg,←a.boundary]
  abel

def comparison {W : Matrix (Wall.Tuples.shape G) h}
    (E : Wall.Tuples.Bridge.Extension W l) : Arrow E.matrix W :=
  Arrow.ofMap E.compare (fun _ _ g => E.homogeneous g) E.compare_chain E.commutes

lemma comparison_value {W : Matrix (Wall.Tuples.shape G) h}
    (E : Wall.Tuples.Bridge.Extension W l) :
    (comparison E).apply = E.compare := Arrow.ofMap_apply _ _ _ _

def liftModule (s : Style π) (U : Matrix (Wall.Tuples.shape G) h) :=
  s.split.lifted U

def liftMap (s : Style π) (F : Arrow U V) : Arrow (liftModule s U) (liftModule s V) :=
  s.split.liftArrow F

def liftZ (s : Style π) (U : Matrix (Wall.Tuples.shape G) h) (n : ℕ) (x : Col I G) :=
  s.split.liftCycle (liftModule s U) n x

def liftB (s : Style π) (F : Arrow U V) (n : ℕ)
    (x : Col I G) (y z : Col J G) := s.split.liftLink (liftMap s F) n x y (-z)

end HaefligerThurston.Diagram
