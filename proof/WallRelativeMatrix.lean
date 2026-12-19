import WallRelativeStage

/-! The lifted based differential and its projection onto the
previous resolution. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)

variable {g : I × J → Col (I × J) G}

variable (Y : Matrix (shape B) h)

def matrix : Matrix (shape G) (ht h l) where
  row a := b.stepRows Y (ht h l a+1) a
  small a := (b.admissible Y _).dec a
  homogeneous a := (b.admissible Y _).wt a
  flat a := by
    have u := b.admissible Y (ht h l a+1)
    refine (total_same _ (h:=ht h l) (g':=b.stepRows Y (ht h l a+1)) ?_
      (low_mono (Nat.le_succ _) (u.dec a))).trans (u.flat a (Nat.lt_succ_self _))
    intro t p
    exact (b.step_fixed Y (Nat.lt_succ_self _) (Nat.succ_le_of_lt p)).symm

theorem lifted (r : ℕ) : b.Admissible Y (b.matrix Y).row r where
  dec := (b.matrix Y).small
  wt := (b.matrix Y).homogeneous
  prior i := (b.admissible Y _).prior i
  flat := (b.matrix Y).flat_all r
  projects i _ := (b.admissible Y _).projects i (Nat.lt_succ_self _)

lemma projected (x : Col (I × J) G) :
    b.drop ((b.matrix Y).d x) = Y.d (b.drop x) := by
  obtain ⟨r,a⟩ := finite_depth (ht h l) x
  exact (b.lifted Y r).projects.pass a

def mark (a : Mark Y) : Mark (b.matrix Y) where
  at0 := (a.at0,b.root.at0)
  unique t := by
    obtain ⟨i,j⟩ := t
    simp [ht,a.unique,b.root.unique]
  cycles t := by
    apply (b.reduced_iff _ _).mp
    rw [(b.lifted Y (ht h l t+1)).projects _ (Nat.lt_succ_self _)]
    exact a.reduced.mpr (a.eps_d _)

lemma eps (a : Mark Y) (x : Col (I × J) G) :
    (b.mark Y a).eps x = a.eps (b.drop x) := by
  rw [Mark.eps,weight_val,Mark.eps,weight_val,drop_value,φ.eps]
  rfl

end Relative
end HaefligerThurston.Wall.Tuples
