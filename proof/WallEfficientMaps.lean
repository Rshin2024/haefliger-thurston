import WallEfficient

/-! Bounds for the columnwise operators. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Relative
open Test
variable {b : Relative φ X} {g : I × J → Col (I × J) G}
    {x : Col (I × J) G} {y : Col I B} {z : Col J G}
    {i : I} {j : J}

namespace Efficient
variable (e : b.Efficient S T M p d)


lemma col_occurrence (h : I → ℕ) (a : S.label k i) (v : T.item l k n z) :
    (joint S T).item (ht h l) k (h i+n) (col i z) := by
  obtain ⟨j,x,r,c,g,w,rfl⟩ := v
  exact ⟨(i,j),x,r,⟨a,c⟩,g,by dsimp [ht];omega,col_single _ _ _⟩

lemma insert (h : I → ℕ) (a : S.label k i) (v : T.batch l M k n t z) :
    (joint S T).batch (ht h l) M k (h i+n) t (col i z) :=
  Terms.change v (col i) (fun _ => col_occurrence h (S.weaken (Nat.le_add_right k t) a))

include e

lemma drop_one (u : (joint S T).item (ht h l) k n x) :
    S.batch h M k n 1 (b.drop x) := by
  obtain ⟨⟨i,j⟩,v,t,⟨c,g⟩,w,a,rfl⟩ := u
  dsimp only [ht] at a
  have v' : T.item l k (l j+t) (single j v) := ⟨_,_,_,g,w,rfl,rfl⟩
  rw [←col_single,drop_col]
  exact (on_one (h:=h) (n:=n) (S.weaken (Nat.le_succ _) c) (show h i+(l j+t)=n by omega) (e.drop v')).enlarge
    (Nat.one_le_pow _ _ (by omega))

lemma drop_many (u : (joint S T).batch (ht h l) M k n t x) :
    S.batch h M k n (t+1) (b.drop x) := through u _ (fun _ => e.drop_one)

lemma place_one (u : S.item h k n y) :
    (joint S T).batch (ht h l) M k n 1 (b.place y) := by
  obtain ⟨i,x,t,c,w,a,rfl⟩ := u
  rw [place_single,←a]
  exact (Terms.single (col_occurrence h (S.weaken (Nat.le_succ _) c) (e.place w))).enlarge
    (Nat.one_le_pow _ _ (by omega))

lemma place_many (u : S.batch h M k n t y) :
    (joint S T).batch (ht h l) M k n (t+1) (b.place y) := through u _ (fun _ => e.place_one)

lemma rise_one (a : n ≤ p) (u : (joint S T).item (ht h l) k n x) :
    (joint S T).batch (ht h l) M k (n+1) d (b.rise h x) := by
  obtain ⟨⟨i,j⟩,v,t,⟨c,g⟩,w,f,rfl⟩ := u
  dsimp only [ht] at f
  have v' : T.item l k (l j+t) (single j v) := ⟨_,_,_,g,w,rfl,rfl⟩
  rw [←col_single,rise_col,show n+1=h i+(l j+t+1) by omega]
  exact Terms.signed (insert h c (e.rise (by omega) v')) _

lemma rise_many (a : n ≤ p) (u : (joint S T).batch (ht h l) M k n t x) :
    (joint S T).batch (ht h l) M k (n+1) (t+d) (b.rise h x) :=
  through u _ (fun _ => e.rise_one a)

end Efficient
end Relative
end HaefligerThurston.Wall.Tuples
