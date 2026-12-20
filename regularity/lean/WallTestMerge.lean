import WallTestProduct
import Mathlib.Data.Nat.Choose.Bounds

/-! Occurrence estimates for a tensor of homogeneous terms. The
estimate is exactly one when either coefficient has degree zero. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


lemma merge_count {i : I} {j : J} {a : Normal F} {b : Normal G}
    (hi : S.label k i) (hj : T.label k j) (ha : S.cloud.entry k n a)
    (hb : T.cloud.entry k m b) (e : h i+n+l j+m=q) :
    (S.joint T).list (ht h l) k q ((n+m).choose n)
      (merge l (single i a) (single j b)) := by
  rw [merge_atom _ _ _ (entry_degree ha)]
  obtain ⟨U,c,xs,f,x,rfl⟩ := ha
  obtain ⟨V,g,ys,z,y,rfl⟩ := hb
  apply Terms.signed
  apply on_one (m:=n+m) (show (S.joint T).label k (i,j) from ⟨hi,hj⟩) (by dsimp [ht];omega)
  exact (pair_count xs ys n m f z x y).relax fun _ u => ⟨_,⟨U,V,c,g,rfl⟩,u⟩

lemma merge_lone {j : J} (v : T.label k j) (l : J → ℕ) (a : S.list h k n m x) :
    (S.joint T).list (ht h l) k (n+l j) m (merge l x (node G j)) := by
  rw [←mul_one m]
  change Terms _ _ (against l (node G j) x)
  apply a.map
  rintro _ ⟨i,w,r,u,b,t,rfl⟩
  have e := merge_count u v b (unit T.cloud k) (h:=h) (l:=l) (q:=n+l j) (by omega)
  rw [Nat.add_zero,Nat.choose_self] at e
  exact e

lemma merge_rone {i : I} (u : S.label k i) (h : I → ℕ) (a : T.list l k n m y) :
    (S.joint T).list (ht h l) k (h i+n) m (merge l (node F i) y) := by
  rw [←mul_one m]
  apply a.map
  rintro _ ⟨j,w,r,v,b,t,rfl⟩
  have e := merge_count u v (unit S.cloud k) b (h:=h) (l:=l) (q:=h i+n) (by omega)
  rw [Nat.choose_zero_right] at e
  exact e

lemma merge_lists (a : S.list h k n u x) (b : T.list l k m v y) :
    (S.joint T).list (ht h l) k (n+m) (u*(v*2^(n+m))) (merge l x y) := by
  apply a.binary b
  rintro _ ⟨i,r,s,a,c,w,rfl⟩ _ ⟨j,z,t,b,g,d,rfl⟩
  exact (merge_count a b c g (h:=h) (l:=l) (q:=n+m) (by omega)).enlarge
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

end Test
end HaefligerThurston.Wall.Tuples
