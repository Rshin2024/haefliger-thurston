import WallCenterCost

/-! A semifree relative resolution of a coefficient algebra. Its
homotopy is defined on every column and contracts the kernel.
This is precisely the input for lifting another based resolution. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}


def landing (φ : Map (shape G) (shape B)) (j : J) : Col J G →+ Normal B where
  toFun z := φ.f (z j)
  map_zero' := by simp
  map_add' a b := by simp

lemma land_val (φ : Map (shape G) (shape B)) (j : J) (z : Col J G) :
    landing φ j z = φ.f (z j) := rfl

structure Relative (φ : Map (shape G) (shape B)) (X : Matrix (shape G) l) where
  root : Mark X
  chain : ∀ z, landing φ root.at0 (X.d z) = d B (landing φ root.at0 z)
  lift : Normal B →+ Col J G
  sec : ∀ z, landing φ root.at0 (lift z) = z
  grade : ∀ {n z}, z ∈ level B n → lift z ∈ graded (shape G) l n
  H : Col J G →+ Col J G
  degree : ∀ {n z}, z ∈ graded (shape G) l n → H z ∈ graded (shape G) l (n+1)
  stay : ∀ z, landing φ root.at0 (H z) = 0
  contract : ∀ z, landing φ root.at0 z = 0 → X.d (H z) + H (X.d z) = z

def Coords.relative {Z : Type} [Monoid Z] {U : Matrix (shape Z) l} {s : Mark U}
    (C : Coords Z B G) (A : Contraction s) : Relative (push C.lower) (C.extendMatrix U) where
  root := s.along (U.changed (push C.inject))
  chain := C.onto_d s
  lift := C.liftBase s
  sec := C.onto_lift s
  grade := C.grade_lift s
  H := C.homotopy A
  degree := C.homotopy_grade A
  stay := C.kernel_stays A
  contract _ e := (C.kernel_equation A e).2

end HaefligerThurston.Wall.Tuples
