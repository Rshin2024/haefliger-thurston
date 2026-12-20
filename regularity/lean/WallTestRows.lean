import WallTestMerge

/-! Combining the component rows does not increase the width per
unit of generator degree. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


theorem rows_joint (a : S.rows X p d) (b : T.rows Y p d) :
    (S.joint T).rows (matrix X Y) p d := by
  rintro k ⟨i,j⟩ e ⟨u,w⟩
  change h i+l j ≤ p at e
  change Terms ((S.joint T).item (ht h l) (k+1) (h i+l j-1)) ((h i+l j)*d) (row X Y _)
  rw [Nat.add_mul]
  dsimp only [row]
  apply Terms.add
  · by_cases t : h i = 0
    · rw [zero_row X t,map_zero,AddMonoidHom.zero_apply];exact Terms.empty
    rw [show h i+l j-1=h i-1+l j by omega]
    exact merge_lone (T.weaken (Nat.le_succ k) w) l (a k i (by omega) u)
  · apply Terms.signed
    by_cases t : l j = 0
    · rw [zero_row Y t,map_zero];exact Terms.empty
    rw [show h i+l j-1=h i+(l j-1) by omega]
    exact merge_rone (S.weaken (Nat.le_succ k) u) h (b k j (by omega) w)

theorem rooted_joint (a : S.rooted s) (b : T.rooted t) :
    (S.joint T).rooted (mark s t) := fun k => ⟨a k,b k⟩

lemma entry_d {C : Cluster F} {a : Normal F} (u : C.entry k n a) :
    Terms (C.entry k (n-1)) (n+1) (HaefligerThurston.Refinement.Tuples.d F a) := by
  cases n with
  | zero => rw [d_bottom (entry_degree u)];exact Terms.empty
  | succ n =>
    obtain ⟨U,c,v⟩ := u
    exact (d_limited v).relax fun _ w => ⟨U,c,w⟩

lemma entry_mul {C : Cluster F} {a b : Normal F} (u : C.entry k n a) (v : C.entry k m b) :
    Terms (C.entry (k+1) (n+m)) (2^(n+m)) (a*b) := by
  obtain ⟨U,c,xs,e,r,rfl⟩ := u
  obtain ⟨V,g,ys,f,w,rfl⟩ := v
  obtain ⟨M,t,p⟩ := C.mult c g
  apply ((pair_count xs ys n m e f r w).enlarge (Nat.choose_le_two_pow _ _)).change
    (induced (fun z : F × F => z.1*z.2))
  rintro _ ⟨l,i,j,rfl⟩
  rw [induced_simplex]
  refine ⟨M,t,_,by rw [List.length_map,i],?_,rfl⟩
  intro y hy
  obtain ⟨z,b,rfl⟩ := List.mem_map.mp hy
  exact p _ (j _ b).1 _ (j _ b).2

end Test
end HaefligerThurston.Wall.Tuples
