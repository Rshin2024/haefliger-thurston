import TransportCore.WallBarMatrix

/-! The right bar resolution and its integral primitive for every
nonnegative degree, for any monoid of vertices. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {D : DGA A} {L : Shape D} {B : Basis I D} {n m k : ℕ}

namespace Grading
variable (J : Grading B L) {a : A} {v : Bar I A}


lemma aug_coord (B : Basis I D) (v : Bar I A) : B.aug v = D.e (v []) := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l y a _ _ ih =>
    rw [map_add,add_apply,map_add,ih]
    congr 1
    cases l with
    | nil => rw [single_eq_same];exact B.aug_empty _
    | cons i l => rw [as_slot B,B.aug_intro,B.put_gen,prefix_one,single_eq_of_ne (by simp),map_zero]

lemma aug_iff (v : Bar I A) : Matrix.Reduced D J.height v ↔ B.aug v = 0 := by
  rw [aug_coord]
  constructor
  · exact fun h => h _ rfl
  · intro h l e
    rw [J.bottom_iff.mp e]
    exact h

lemma row_aug (l : List I) : Matrix.Reduced D J.height (J.matrix.row l) :=
  (J.aug_iff _).mpr (B.aug_diff _)

def filler : J.matrix.Filler where
  value _ := B.append
  fits _ _ x := J.append_gr x
  fills n v _ h t := by
    have e := B.contract v
    rw [J.matrix_d] at h ⊢
    rw [h,map_zero,add_zero,(J.aug_iff _).mp t,zero_smul,sub_zero] at e
    exact e

end Grading

namespace Tuples
open FiniteOrderTools.Refinement.Tuples

def bar (G : Type) [Monoid G] : Matrix (shape G) (grading G).height :=
  (grading G).matrix

def barFill (G : Type) [Monoid G] : (bar G).Filler := (grading G).filler

theorem bar_aug {G : Type} [Monoid G] (l : List (Label G)) :
    Matrix.Reduced (ringData G) (grading G).height ((bar G).row l) :=
  (grading G).row_aug l

end Tuples
end FiniteOrderTools.Wall
