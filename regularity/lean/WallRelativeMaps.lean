import WallRelativeFront

/-! Projection and lift across the collection of relative columns. -/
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


def drop : Col (I × J) G →+ Col I B :=
  parallel (fun i => (singleAddHom i).comp (landing φ b.root.at0))

def place : Col I B →+ Col (I × J) G :=
  liftAddHom (fun i => (col i).comp b.lift)

lemma drop_col (i : I) (z : Col J G) :
    b.drop (col i z) = single i (landing φ b.root.at0 z) := by
  rw [drop,parallel_col];rfl

lemma place_single (i : I) (a : Normal B) : b.place (single i a) = col i (b.lift a) :=
  liftAddHom_apply_single _ _ _

lemma drop_place (y : Col I B) : b.drop (b.place y) = y := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add i v _ _ _ ih => rw [map_add,map_add,ih,place_single,drop_col,b.sec]

lemma drop_point (i : I) (a : Normal G) :
    b.drop (single (i,b.root.at0) a) = single i (φ.f a) := by
  rw [←col_single,drop_col,land_val,single_eq_same]

lemma drop_away (i : I) (e : j ≠ b.root.at0) (a : Normal G) :
    b.drop (single (i,j) a) = 0 := by
  rw [←col_single,drop_col,land_val,single_eq_of_ne e.symm,map_zero,single_zero]

lemma drop_value (x : Col (I × J) G) (i : I) :
    b.drop x i = φ.f (x (i,b.root.at0)) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a z _ _ _ ih =>
    rcases a with ⟨j,k⟩
    rw [map_add,add_apply,add_apply,map_add,ih]
    by_cases e : k=b.root.at0
    · subst k
      rw [drop_point]
      by_cases u : j=i
      · subst j;rw [single_eq_same,single_eq_same]
      · rw [single_eq_of_ne (Ne.symm u),single_eq_of_ne (show (i,b.root.at0) ≠ (j,b.root.at0)
          by simp [Ne.symm u]),map_zero]
    · rw [drop_away _ _ e,single_eq_of_ne (show (i,b.root.at0) ≠ (j,k)
        by simp [Ne.symm e]),map_zero,zero_apply]

lemma drop_right (x : Col (I × J) G) (a : Normal G) :
    b.drop (Wall.act a x) = Wall.act (φ.f a) (b.drop x) := by
  ext i
  rw [drop_value,act_coeff,act_coeff,drop_value,map_mul]

lemma reduced_iff (h : I → ℕ) (x : Col (I × J) G) :
    Matrix.Reduced (ringData B) h (b.drop x) ↔
      Matrix.Reduced (ringData G) (ht h l) x := by
  constructor
  · intro e a u
    rcases a with ⟨i,j⟩
    dsimp only [ht] at u
    have q := e i (by omega)
    rw [drop_value,φ.eps] at q
    rw [(b.root.unique j).mp (by omega)]
    exact q
  · intro e i v
    rw [drop_value,φ.eps]
    exact e _ (by simp [ht,v,b.root.low0])

end Relative
end HaefligerThurston.Wall.Tuples
