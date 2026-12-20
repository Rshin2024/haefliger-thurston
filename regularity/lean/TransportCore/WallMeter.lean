import TransportCore.WallCharges

/-! Cost of a projection, a section and the vertical homotopy. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


open FiniteOrderTools.Refinement.Tuples (Terms)
variable {k j t p q : ℕ}

namespace Pool
variable {P : Price} {V : Pool P D} {U : Pool P C} {B : Labels h p}
    {φ : Map L M} {b : Split φ} {X : Matrix L h} {Y : Matrix M h} 

structure Cover (b : Split φ) (V : Pool P D) (U : Pool P C) : Prop where
  project : ∀ k a, V.atom k a → U.atom (k+1) (φ.f a)
  lift : ∀ k a, U.atom k a → V.atom (k+1) (b.lift a)
  cone : ∀ k a, V.atom k a → Terms (V.atom (k+1)) (P.w k) (b.H a)

namespace Cover
variable (c : Cover b V U)

include c

lemma send_safe (a : V.packet B k z) :
    U.packet B (k+1) (φ.send z) := by
  apply move a _ (le_refl _)
  intro i y hy b'
  rw [Map.send,diag_single]
  exact fix_label (B.weaken (Nat.le_succ _) hy)
    ((Terms.single (c.project _ _ b')).enlarge (P.one _))

lemma lift_safe {y : I →₀ R} (a : U.packet B k y) :
    V.packet B (k+1) (b.sectionOp y) := by
  apply move a _ (le_refl _)
  intro i y hy b'
  rw [Split.sectionOp,diag_single]
  exact fix_label (B.weaken (Nat.le_succ _) hy)
    ((Terms.single (c.lift _ _ b')).enlarge (P.one _))

lemma vertical_safe (a : V.packet B k z) :
    V.packet B (k+1) (b.vertical h z) := by
  apply move a _ (le_refl _)
  intro i y hy b'
  rw [Split.vertical,diag_single,AddMonoidHom.comp_apply]
  exact fix_label (B.weaken (Nat.le_succ _) hy) ((c.cone _ _ b').signed _)

lemma remain_safe (d : V.rows B g q) (a : V.packet B k z) :
    V.packet B (k+(q+5)) (b.remain h g z) := by
  rw [Split.remain_value,show k+(q+5)=k+1+q+3+1 by omega]
  exact packet_sub (widen (by omega) a) (total_safe d (c.vertical_safe a))

lemma send_rows (d : V.rows B X.row q) :
    U.rows B (X.change φ).row (q+1) :=
  fun _ _ a => c.send_safe (d _ _ a)

end Cover
end Pool
end FiniteOrderTools.Wall
