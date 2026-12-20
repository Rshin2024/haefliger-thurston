import TransportCore.WallPrice

/-! Width and label bounds for integer matrices and their scalar action. -/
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

lemma move (a : V.packet B k z) (f : (I →₀ A) →+ (I →₀ R)) (l : k ≤ j)
    (e : ∀ i x, B.ok k i → V.atom k x → Terms (U.cell B (j+1)) (P.w j) (f (single i x))) :
    U.packet B (j+1) (f z) := by
  apply Terms.enlarge _ ((Nat.mul_le_mul_right _ (P.mono l)).trans (P.times j))
  apply Terms.map a f
  rintro _ ⟨i,x,hv,hx,rfl⟩
  exact e _ _ hv hx

lemma fix_label {i : I} {x : A} {w : ℕ} (e : B.ok k i) (a : Terms (V.atom k) w x) :
    Terms (V.cell B k) w (single i x) :=
  a.change (singleAddHom i) (fun y h => ⟨i,y,e,h,rfl⟩)

lemma post {x : A} (a : V.packet B k z) (v : V.atom k x) :
    V.packet B (k+1) (act x z) := by
  apply move a _ (le_refl _)
  intro i y hy b'
  rw [act_single]
  exact fix_label (B.weaken (Nat.le_succ _) hy) (V.mul _ _ _ b' v)

lemma extend_safe (d : V.rows B g q) (a : V.packet B k z) :
    V.packet B (k+q+2) (extend g z) := by
  apply move a _ (show k ≤ k+q+1 by omega)
  intro i y hy b'
  rw [extend_single]
  exact Terms.relax (post (d _ _ hy) (V.weaken (by omega) b'))
    (fun _ => cell_raise (Nat.le_succ _))

lemma primary_safe (a : V.packet B k z) :
    V.packet B (k+1) (primary D h z) := by
  apply move a _ (le_refl _)
  intro i y hy b'
  rw [primary,diag_single,AddMonoidHom.comp_apply]
  exact fix_label (B.weaken (Nat.le_succ _) hy) ((V.d _ _ b').signed _)

theorem total_safe (d : V.rows B g q) (a : V.packet B k z) :
    V.packet B (k+q+3) (total D h g z) :=
  packet_add (widen (show k+1 ≤ k+q+2 by omega) (primary_safe a)) (extend_safe d a)

end Pool
end FiniteOrderTools.Wall
