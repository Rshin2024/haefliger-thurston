import WallTensorResolution

/-! Exact degrees and bare occurrence counts for iterated products.
In a product with many factors the row cost must stay independent
of how many coordinates are unused. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 


def Cluster.entry (C : Cluster G) (k n : ℕ) (x : Normal G) :=
  ∃ S, C.good k S ∧ atom S n x

structure Test (I G : Type) [Monoid G] where
  cloud : Cluster G
  label : ℕ → I → Prop
  weaken : ∀ {k j i}, k ≤ j → label k i → label j i

namespace Test
variable {C : Cluster G} {x : Normal G} {S : Test I G} {z : Col I G}

def item (S : Test I G) (h : I → ℕ) (k n : ℕ) (z : Col I G) :=
  ∃ i a j, S.label k i ∧ S.cloud.entry k j a ∧ h i + j = n ∧ z = single i a

abbrev list (S : Test I G) (h : I → ℕ) (k n m : ℕ) := Terms (S.item h k n) m

lemma unit (C : Cluster G) (k : ℕ) : C.entry k 0 1 := by
  obtain ⟨U,c,e⟩ := C.unit k
  exact ⟨U,c,[1],rfl,fun _ h => (List.mem_singleton.mp h).symm ▸ e,rfl⟩

lemma node_item (h : I → ℕ) {i : I} (v : S.label k i) :
    S.item h k (h i) (node G i) := ⟨i,1,0,v,unit _ _,rfl,rfl⟩

lemma entry_degree (a : C.entry k n x) : x ∈ level G n := by
  obtain ⟨_,_,l,b,_,rfl⟩ := a
  exact simplex_grade b

lemma item_degree (a : S.item h k n z) : z ∈ graded (shape G) h n := by
  obtain ⟨i,x,m,_,b,e,rfl⟩ := a
  exact single_degree _ _ e (entry_degree b)

lemma entry_raise (e : k ≤ r) (a : C.entry k n x) : C.entry r n x := by
  obtain ⟨_,c,w⟩ := a
  exact ⟨_,C.weaken e c,w⟩

lemma item_raise (e : k ≤ r) (a : S.item h k n z) : S.item h r n z := by
  obtain ⟨i,x,m,t,b,w,rfl⟩ := a
  exact ⟨_,_,_,S.weaken e t,entry_raise e b,w,rfl⟩

lemma raise (e : k ≤ r) (a : S.list h k n m z) : S.list h r n m z :=
  a.relax (fun _ => item_raise e)

lemma raise_cost (e : k ≤ r) (v : m ≤ u) (a : S.list h k n m z) : S.list h r n u z :=
  (raise e a).enlarge v

lemma list_grade (a : S.list h k n m z) : z ∈ graded (shape G) h n :=
  a.mem _ (fun _ b => item_degree b)

lemma on_one {i : I} (a : S.label k i) (t : h i+m=n)
    (b : Terms (S.cloud.entry k m) u x) : S.list h k n u (single i x) :=
  b.change (singleAddHom i) (fun y w => ⟨i,y,m,a,w,t,rfl⟩)

end Test
end HaefligerThurston.Wall.Tuples
