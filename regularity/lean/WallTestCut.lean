import WallTestRetract

/-! A cut contributes at most the sum of the two child costs, up
to a single fixed shuffle factor. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


lemma eps_entry {C : Cluster F} {a : Normal F} (c : C.entry k n a) :
    (ringData F).e a = 0 ∨ (n = 0 ∧ (ringData F).e a = 1) := by
  cases n with
  | zero =>
    obtain ⟨_,_,l,e,_,rfl⟩ := c
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp e
    exact .inr ⟨rfl,eps_point u⟩
  | succ n => exact .inl ((shape F).positive (entry_degree c))

lemma eps_item (s : Mark X) (e : S.item h k n x) :
    s.eps x = 0 ∨ (n = 0 ∧ s.eps x = 1) := by
  obtain ⟨i,a,j,t,w,f,rfl⟩ := e
  rw [Mark.eps,weight_val]
  by_cases q : s.at0 = i
  · subst i
    rw [single_eq_same]
    rw [s.low0,zero_add] at f
    exact f ▸ eps_entry w
  · rw [single_eq_of_ne q,map_zero];exact .inl rfl

def splitCost (p u v : ℕ) := u * 2^(p+1) + v

lemma bridge_count (f : S.bounded A p r u) (b : T.bounded B p r v)
    (a : S.rooted s) (e : S.item h k n x) (j : T.item l k m y) (t' : n+m ≤ p) :
    (S.joint T).list (ht h l) (k+r) (n+m+1) (splitCost p u v) (bridge A B x y) := by
  rw [bridge_eq,splitCost]
  apply Terms.add
  · have c := merge_lists (f k n (by omega) x e) (Terms.single (item_raise (Nat.le_add_right k r) j))
    rw [one_mul,show n+1+m=n+m+1 by omega] at c
    exact c.enlarge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · rcases eps_item s e with z|⟨rfl,z⟩
    · rw [z,zero_smul];exact Terms.empty
    · rw [z,one_zsmul,zero_add]
      have c := merge_rone (a (k+r)) h (b k m (by omega) y j)
      rw [s.low0,zero_add] at c
      exact c

end Test
end HaefligerThurston.Wall.Tuples
