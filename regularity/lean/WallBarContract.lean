import WallMark

/-! Augmentations under transfer, and the concrete bar input. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open HaefligerThurston.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}



variable {X : Matrix L h} {Y : Matrix M h} {φ : Map L M}

namespace Mark
def along (a : Mark X) (e : X.Port Y φ) : Mark Y where
  at0 := a.at0
  unique := a.unique
  cycles i := (e i) ▸ (Matrix.projected φ _).mpr (a.cycles i)

def back (a : Mark Y) (e : X.Port Y φ) : Mark X where
  at0 := a.at0
  unique := a.unique
  cycles i := (Matrix.projected φ _).mp (by rw [e];exact a.cycles i)

end Mark

def Contraction.fill {a : Mark X} (c : Contraction a) : X.Filler where
  value _ := c.H
  fits _ _ v := c.degree v
  fills n x _ t u := by
    have p := c.contraction x
    rwa [t,map_zero,add_zero,a.reduced.mp u,zero_smul,sub_zero] at p

namespace Grading
variable {B : Basis I D} (J : Grading B L)

def mark : Mark J.matrix where
  at0 := []
  unique _ := J.bottom_iff
  cycles := J.row_aug

def contract : Contraction J.mark where
  H := B.append
  degree := J.append_gr
  base := by
    change B.append (empty I 1) = 0
    rw [B.append_empty,B.put_one,AddMonoidHom.zero_apply,neg_zero]
  contraction x := by
    rw [J.matrix_d,J.matrix_d,B.contract,aug_coord]
    rfl

end Grading

namespace Tuples
open HaefligerThurston.Refinement.Tuples
variable (F G : Type) [Monoid F] [Monoid G]

def barMark : Mark (bar F) := (grading F).mark
def barContract : Contraction (barMark F) := (grading F).contract

def transferMark {F G : Type} [Monoid F] [Monoid G] (ω : F → G)
    {Y : Matrix (shape F) h} (a : Mark Y) : Mark (transfer ω Y) :=
  (a.back (intermediate_port ω Y)).along ((intermediate ω Y).changed _)

end Tuples
end HaefligerThurston.Wall
