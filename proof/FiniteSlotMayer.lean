import SlitSystems

/-!
# Mayer--Vietoris with a common comparison subcomplex

If a subcomplex computes both sides and their actual intersection in
all degrees through p, then it computes the sum through p as well.
There is no assumption on groups above p.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly
open ThinArray.Slit (Included into)

variable {V : Type} [AddCommGroup V] {X : Complex V}
  {R S A B C : Domain X} {n p : ℕ} {z : V}

def merger (A B : Domain X) : Domain X where
  fit n := A.fit n ⊔ B.fit n
  small n := sup_le (A.small n) (B.small n)
  down := by
    intro n z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.down _ _ hx,_,B.down _ _ hy,(map_add ..).symm⟩

def emptyDomain (X : Complex V) : Domain X where
  fit _ := ⊥
  small _ := bot_le
  down _ _ h := AddSubgroup.mem_bot.mpr (by rw [AddSubgroup.mem_bot.mp h,map_zero])

structure Computes (R A : Domain X) (p : ℕ) : Prop where
  inside : Included R A
  compare : ∀ n ≤ p, Function.Bijective ((into inside).map n)

namespace Computes

lemma included_comp (h : Included R A) (k : Included A B) (n : ℕ) :
    ⇑((into (D:=R) (F:=B) (fun j => (h j).trans (k j))).map n) =
    ⇑((into k).map n) ∘ ⇑((into h).map n) := by
  funext x
  obtain ⟨v,rfl⟩ := R.C.cls_surj n x
  rfl

lemma refl (R : Domain X) (p : ℕ) : Computes R R p := by
  let h : Included R R := fun _ => le_rfl
  refine ⟨h,?_⟩
  intro n _
  have e : ⇑((into h).map n) = id := by
    funext x
    obtain ⟨v,rfl⟩ := R.C.cls_surj n x
    rfl
  rw [e]
  exact Function.bijective_id

lemma vanishes_iff : Computes (emptyDomain X) A p ↔ ∀ n ≤ p, Subsingleton (A.C.H n) := by
  have zero (n : ℕ) : Subsingleton ((emptyDomain X).C.H n) := by
    apply ((emptyDomain X).C.vanishes _).mpr
    intro z hz
    rw [AddSubgroup.mem_bot.mp (show z ∈ (⊥ : AddSubgroup V) from hz.1)]
    exact AddSubgroup.zero_mem _
  constructor
  · intro h n hn
    have : Subsingleton ((emptyDomain X).C.H n) := zero _
    exact Function.Surjective.subsingleton (h.compare n hn).2
  intro h
  refine ⟨fun _ => bot_le,?_⟩
  intro n hn
  exact ⟨fun _ _ _ => (zero n).elim _ _,fun _ => ⟨0,(h n hn).elim _ _⟩⟩

lemma onto (h : Computes R A p) (hn : n ≤ p) (hz : z ∈ A.C.cycles n) :
    ∃ x ∈ R.C.cycles n, x-z ∈ A.C.bounds n :=
  ((into h.inside).map_surjective_iff n).mp (h.compare n hn).2 _ hz

lemma inject (h : Computes R A p) (hn : n ≤ p) (hz : z ∈ R.C.cycles n)
    (hb : z ∈ A.C.bounds n) : z ∈ R.C.bounds n :=
  ((into h.inside).map_injective_iff n).mp (h.compare n hn).1 _ hz hb

lemma trans (h : Computes R A p) (k : Computes A B p) : Computes R B p := by
  refine ⟨fun n => (h.inside n).trans (k.inside n),fun n hn => ?_⟩
  rw [included_comp h.inside k.inside]
  exact (k.compare n hn).comp (h.compare n hn)

lemma inherited (h : Computes R A p) (k : Computes R B p) (e : Included A B) :
    Computes A B p := by
  refine ⟨e,?_⟩
  intro n hn
  let f := (into h.inside).map n
  let g := (into e).map n
  have hg : Function.Bijective (g ∘ f) := (included_comp h.inside e n) ▸ k.compare n hn
  constructor
  · intro x y hxy
    obtain ⟨u,rfl⟩ := (h.compare n hn).2 x
    obtain ⟨v,rfl⟩ := (h.compare n hn).2 y
    exact congrArg f (hg.1 hxy)
  intro y
  obtain ⟨u,hu⟩ := hg.2 y
  exact ⟨f u,hu⟩

lemma split_cycle (h : Computes C A p)
    (inter : ∀ j, A.fit j ⊓ B.fit j = C.fit j)
    (bottom : ∀ v ∈ X.chain 0, X.d v = 0) (hn : n ≤ p) (hz : z ∈ (merger A B).C.cycles n) :
    ∃ x ∈ A.C.cycles n, ∃ y ∈ B.C.cycles n, x + y = z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp
    (show z ∈ A.fit n ⊔ B.fit n from hz.1)
  have hd : X.d (x+y) = 0 := hz.2
  cases n with
  | zero =>
    exact ⟨x,⟨hx,bottom _ (A.small _ hx)⟩,y,⟨hy,bottom _ (B.small _ hy)⟩,rfl⟩
  | succ n =>
    rw [map_add] at hd
    have e : X.d x ∈ C.C.cycles n := by
      refine ⟨?_,X.sq _ _ (A.small _ hx)⟩
      change X.d x ∈ C.fit n
      rw [← inter]
      exact ⟨A.down _ _ hx,by rw [eq_neg_of_add_eq_zero_left hd]
                              exact (B.fit n).neg_mem (B.down _ _ hy)⟩
    obtain ⟨t,ht,he⟩ := h.inject (Nat.le_of_succ_le hn) e ⟨x,hx,rfl⟩
    change t ∈ C.fit (n+1) at ht
    change X.d t = X.d x at he
    rw [← inter] at ht
    refine ⟨x-t,⟨(A.fit _).sub_mem hx ht.1,?_⟩,t+y,⟨(B.fit _).add_mem ht.2 hy,?_⟩,by abel⟩
    · change X.d (x-t) = 0
      rw [map_sub,he,sub_self]
    change X.d (t+y) = 0
    rw [map_add,he,hd]

end Computes
end HaefligerThurston.FiniteSlot
