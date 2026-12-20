import TransportCore.WallTransfer
import TransportCore.WallBasis

/-! Homogeneous coordinates in the augmentation ideal of A(G). -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {D : DGA A} {L : Shape D} {B : Basis I D} {n m k : ℕ}

structure Grading (B : Basis I D) (L : Shape D) where
  wt : I → ℕ
  gen : ∀ i, B.gen i ∈ L.grade (wt i)
  coord : ∀ {n x}, x ∈ L.grade n → ∀ i ∈ (B.coeff x).support, wt i = n

lemma Shape.center {a : A} (h : a ∈ L.grade n) : D.center a ∈ L.grade n := by
  cases n with
  | zero =>
    rw [DGA.center_eq]
    exact (L.grade 0).sub_mem h ((L.grade 0).zsmul_mem L.unit _)
  | succ n => rwa [D.centered (L.positive h)]

lemma Shape.symm {a : A} (h : a ∈ L.grade n) : D.s a ∈ L.grade n := by
  rw [L.parity h];exact sign_mem _ h

namespace Tuples
open FiniteOrderTools.Refinement.Tuples
variable {G : Type} [Monoid G]

def dim (u : Label G) := u.val.length - 1

lemma label_size (u : Label G) : u.val.length = dim u + 1 := by
  have := List.length_pos_iff.mpr u.property.1
  unfold dim
  omega

lemma coords_dim {a : Normal G} (h : a ∈ level G n) :
    ∀ i ∈ (coords G a).support, dim i = n := by
  intro i e
  by_contra h'
  apply mem_support_iff.mp e
  clear e
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ ih ik => rw [map_add,add_apply,ih,ik,add_zero]
  | neg _ _ ih => rw [map_neg,neg_apply,ih,neg_zero]
  | mem _ t =>
    obtain ⟨l,g,_,rfl⟩ := t
    rw [coords_simplex,select]
    split
    · rename_i u
      exact single_eq_of_ne (show i ≠ ⟨l,u⟩ by
        rintro rfl
        apply h'
        change l.length-1=n
        omega)
    · exact zero_apply

def grading (G : Type) [Monoid G] : Grading (basis G) (shape G) where
  wt := dim
  gen i := (shape G).center (simplex_grade (label_size i))
  coord := coords_dim

end Tuples
end FiniteOrderTools.Wall
