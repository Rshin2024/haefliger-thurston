import TransportCore.WallRow

/-! The bar boundary expressed as a semifree matrix on slot lists. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {D : DGA A} {L : Shape D} {B : Basis I D} {n m k : ℕ}

namespace Grading
variable (J : Grading B L) {a : A} {v : Bar I A}


lemma sign_compose {A : Type} [AddCommGroup A] (a : A) (k n : ℕ) :
    sign A (k+n) a = sign A k (sign A n a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_add,sign_succ,sign_succ,ih]

lemma put_signed (B : Basis I D) (k : ℕ) (x : A) (v : Bar I A) :
    B.put (sign A k x) v = sign _ k (B.put x v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign_succ,map_neg,AddMonoidHom.neg_apply,ih,sign_succ]

lemma flip_basis (l : List I) :
    B.flip (single l 1) = sign _ (J.height l) (single l 1) := by
  induction l with
  | nil =>
    change B.flip (empty I 1) = _
    rw [B.flip_empty,map_one];rfl
  | cons i l ih =>
    rw [as_slot B i l 1,B.flip_gen,L.parity (J.gen i),ih,put_signed,sign_natural,
      height_cons,sign_compose _ (J.wt i+1),sign_succ]

lemma post_act (a : A) (v : Bar I A) : Basis.post a v = act a v := by
  apply column_eq
  intro l _
  rw [Basis.post_atom,act_single]

lemma run (v : Bar I A) : total D J.height (row B) v = B.diff v := by
  apply column_eq
  intro l _
  have t := B.diff_post (single l 1) (v l)
  rw [Basis.post_atom,one_mul,J.flip_basis,sign_natural,Basis.post_atom,one_mul,post_act] at t
  rw [total_single,t,add_comm]
  exact congrArg (act (v l) (row B l) + ·) (sign_natural _ (singleAddHom l) _)

def matrix : Matrix L J.height where
  row := row B
  small := J.row_small
  homogeneous := J.row_gr
  flat l := by rw [J.run]; exact B.differential_sq _

lemma matrix_d (v : Bar I A) : J.matrix.d v = B.diff v := J.run v

end Grading
end FiniteOrderTools.Wall
