import WallRelativeRise

/-! Kernel identity on the associated columns. Subtracting the lifted
projection makes the proof valid before grouping equal old labels. -/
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


lemma cycle_col (h : I → ℕ) (i : I) (a : landing φ b.root.at0 z = 0) :
    d0 h X (b.rise h (col i z)) + b.rise h (d0 h X (col i z)) = col i z := by
  rw [rise_col,sign_natural,d0_col,d0_col,sign_natural _ (b.rise h),rise_col,sign_twice,sign_twice,
    ←map_add,b.contract _ a]

def clearOld (x : Col (I × J) G) := x - b.place (b.drop x)

lemma associated (h : I → ℕ) (a : b.drop x = 0) :
    d0 h X (b.rise h x) + b.rise h (d0 h X x) = x := by
  let f := (d0 h X).comp (b.rise h) + (b.rise h).comp (d0 h X)
  let g : Col (I × J) G →+ Col (I × J) G := AddMonoidHom.id _ - b.place.comp b.drop
  have t : (f.comp g) x = g x := by
    apply columnwise
    intro i z
    have e : g (col i z) = col i (z - b.lift (landing φ b.root.at0 z)) := by
      change col i z - b.place (b.drop (col i z)) = _
      rw [drop_col,place_single,map_sub]
    rw [AddMonoidHom.comp_apply,e]
    exact b.cycle_col h i (by rw [map_sub,b.sec,sub_self])
  have v : g x = x := by
    change x - b.place (b.drop x) = x
    rw [a,map_zero,sub_zero]
  rw [AddMonoidHom.comp_apply,v] at t
  exact t

lemma drop_front (h : I → ℕ) (a : I × J) : b.drop (front h X a) = 0 := by
  have e : landing φ b.root.at0 (X.row a.2) = 0 := by
    rw [←node_d X,b.chain,node,land_val]
    by_cases p : b.root.at0 = a.2
    · rw [p,single_eq_same,map_one]
      exact (ringData B).d_one
    · rw [single_eq_of_ne p,map_zero,map_zero]
  rw [front,sign_natural,drop_col,e,single_zero,map_zero]

end Relative
end HaefligerThurston.Wall.Tuples
