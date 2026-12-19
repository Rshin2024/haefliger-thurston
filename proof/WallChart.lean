import WallRetractionDG

/-! A coordinate system on a free action and a reference value in
each fiber. The chosen section need not be multiplicative. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}


structure Coords (Z B G : Type) [Monoid Z] [Monoid B] [Monoid G] where
  split : G ≃ (Z × B)
  inject : Z →* G
  lower : G →* B
  ref : B → Z
  anti : B → Z
  proj : ∀ x, (split x).2 = lower x
  act : ∀ z x, split (inject z * x) = (z * (split x).1,(split x).2)
  rev : ∀ y, anti y * ref y = 1
  rev' : ∀ y, ref y * anti y = 1

namespace Coords
variable (C : Coords Z B G)

lemma lower_inject (z : Z) : C.lower (C.inject z) = 1 := by
  have h := C.act z 1
  rw [mul_one] at h
  rw [←C.proj,h]
  exact (C.proj 1).trans (map_one C.lower)

lemma back (x : Z × B) : C.lower (C.split.symm x) = x.2 := by
  rw [←C.proj,Equiv.apply_symm_apply]

lemma translate (z y : Z) (b : B) :
    C.inject z * C.split.symm (y,b) = C.split.symm (z*y,b) := by
  apply C.split.injective
  rw [C.act,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def sectionPoint (a b : B) := C.split.symm (C.ref a,b)

lemma section_lower (a b : B) : C.lower (C.sectionPoint a b) = b := C.back _

end Coords
end HaefligerThurston.Wall.Tuples
