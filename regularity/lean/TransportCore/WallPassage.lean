import TransportCore.WallChange

/-! Controlled formulas for transferring integral primitives up and
down through the projection of a graded-free module. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


namespace Split
open Matrix
variable {X : Matrix L h} {Y : Matrix M h} {φ : Map L M}
    (b : Split φ) (p : X.Port Y φ)

def seed (u : Filler Y) (n : ℕ) : (I →₀ A) →+ (I →₀ A) :=
  b.sectionOp.comp ((u.value n).comp φ.send)

lemma seed_value (u : Filler Y) (n : ℕ) (z : I →₀ A) :
    b.seed u n z = b.sectionOp (u.value n (φ.send z)) := rfl

lemma seed_grade (u : Filler Y) (a : z ∈ graded L h n) :
    b.seed u n z ∈ graded L h (n+1) :=
  b.section_graded (u.fits _ _ (φ.send_graded a))

def leftover (X : Matrix L h) (u : Filler Y) (n : ℕ) :=
  (AddMonoidHom.id _) - X.d.comp (b.seed u n)

lemma leftover_val (u : Filler Y) (n : ℕ) (z : I →₀ A) :
    b.leftover X u n z = z - X.d (b.seed u n z) := rfl

lemma leftover_grade (u : Filler Y) (a : z ∈ graded L h n) :
    b.leftover X u n z ∈ graded L h n := by
  rw [leftover_val]
  exact (graded L h _).sub_mem a (X.grade (b.seed_grade u a))

include p in
lemma leftover_kernel (u : Filler Y) (a : z ∈ graded L h n)
    (c : X.d z = 0) (e : Reduced D h z) : φ.send (b.leftover X u n z) = 0 := by
  have v : Y.d (φ.send z) = 0 := by rw [←X.passes _ _ p,c,map_zero]
  rw [leftover_val,map_sub,X.passes _ _ p,seed_value,section_send,
    u.fills n _ (φ.send_graded a) v ((Matrix.projected _ _).mpr e),sub_self]

lemma leftover_cycle (u : Filler Y) (n : ℕ) (c : X.d z = 0) :
    X.d (b.leftover X u n z) = 0 := by rw [leftover_val,map_sub,c,X.square,sub_zero]

def up (b : Split φ) (p : X.Port Y φ) (u : Filler Y) : Filler X where
  value n := b.seed u n + (b.solve h X.row (n+1)).comp (b.leftover X u n)
  fits n z a :=
    (graded L h (n+1)).add_mem (b.seed_grade u a)
      (b.solve_graded (b.leftover_grade (X:=X) u a) X.small X.homogeneous (n+1))
  fills n z a c e := by
    have k := b.solve_kernel X.small X.homogeneous (g':=Y.row)
      (fun i _ => p i) (X.flat_all _) (depth (b.leftover_grade (X:=X) u a))
      (b.leftover_kernel p u a c e) (b.leftover_cycle u n c)
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add]
    exact (congrArg (X.d (b.seed u n z) + ·) k).trans (add_sub_cancel _ _)

def down (b : Split φ) (p : X.Port Y φ) (u : Filler X) : Filler Y where
  value n := φ.send.comp ((u.value n).comp (b.repair h X.row (n+1)))
  fits n z a := φ.send_graded (u.fits _ _ (b.repair_grade X.small X.homogeneous a _))
  fills n z a c e := by
    have w := b.repair_grade X.small X.homogeneous a (n+1)
    have v := b.repair_cycle X.small X.homogeneous (u:=Y.row)
      (fun i _ => p i) (X.flat_all _) (depth a) c
    have r : Reduced D h (b.repair h X.row (n+1) z) := by
      rw [←Matrix.projected (h:=h) φ,b.projects]
      exact e
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←X.passes Y φ p,u.fills _ _ w v r,
      b.projects]

include b in
theorem equivalent (p : X.Port Y φ) : Nonempty (Filler X) ↔ Nonempty (Filler Y) :=
  ⟨Nonempty.map (b.down p),Nonempty.map (b.up p)⟩

end Split
end FiniteOrderTools.Wall
