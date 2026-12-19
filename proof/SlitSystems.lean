import SlitFinite

/-!
# Directed systems of subcomplexes indexed by finite lists

No exactness result is assumed about filtered colimits. A witness for
a primitive and one for a cycle are combined by finite union.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Assembly

variable {V W J : Type} [AddCommGroup V] [AddCommGroup W]
  {X : Complex V} {Y : Complex W} {D F : Domain X} {n p : ℕ}

def Included (D F : Domain X) := ∀ n, D.fit n ≤ F.fit n

def into (h : Included D F) : ChainMap D.C F.C where
  f := AddMonoidHom.id V
  grade n _ hz := h n hz
  commute _ _ _ := rfl

def imageDomain (f : ChainMap Y X) : Domain X where
  fit n := (Y.chain n).map f.f
  small n := by
    rintro _ ⟨z,hz,rfl⟩
    exact f.grade n _ hz
  down n := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,Y.down n _ hz,(f.commute _ _ hz).symm⟩

lemma image_included (f : ChainMap Y D.C) : Included (imageDomain (D.incl.comp f)) D := by
  rintro n _ ⟨z,hz,rfl⟩
  exact f.grade n _ hz

lemma image_bijective (f : ChainMap Y D.C) (hi : Function.Injective f.f)
    (hf : Function.Bijective (f.map p)) :
    Function.Bijective ((into (image_included f)).map p) := by
  constructor
  · apply ((into (image_included f)).map_injective_iff p).mpr
    rintro _ ⟨⟨z,hz,rfl⟩,hd⟩ he
    have e : Y.d z = 0 := by
      apply hi
      rw [← f.commute p _ hz,map_zero]
      exact hd
    obtain ⟨v,hv,eq⟩ := (f.map_injective_iff p).mp hf.1 z ⟨hz,e⟩ he
    refine ⟨f.f v,⟨v,hv,rfl⟩,?_⟩
    change D.C.d (f.f v) = f.f z
    rw [f.commute _ _ hv,eq]
  apply ((into (image_included f)).map_surjective_iff p).mpr
  intro z hz
  obtain ⟨v,hv,e⟩ := (f.map_surjective_iff p).mp hf.2 z hz
  exact ⟨f.f v,⟨⟨v,hv.1,rfl⟩,(f.onCycles _ hv).2⟩,e⟩

structure System (J : Type) (X : Complex V) where
  stage : Finset J → Domain X
  mono : ∀ {s t}, s ⊆ t → Included (stage s) (stage t)

namespace System

variable (A B : System J X)

def union : Domain X where
  fit n := {
    carrier := {z | ∃ s, z ∈ (A.stage s).fit n}
    zero_mem' := ⟨∅,AddSubgroup.zero_mem _⟩
    add_mem' := by
      classical
      rintro x y ⟨s,hx⟩ ⟨t,hy⟩
      exact ⟨s ∪ t,AddSubgroup.add_mem _ (A.mono Finset.subset_union_left _ hx)
        (A.mono Finset.subset_union_right _ hy)⟩
    neg_mem' := by rintro _ ⟨s,h⟩;exact ⟨s,AddSubgroup.neg_mem _ h⟩ }
  small n := by rintro _ ⟨s,h⟩;exact (A.stage s).small n h
  down n := by rintro _ ⟨s,h⟩;exact ⟨s,(A.stage s).down n _ h⟩

lemma union_mem {z : V} : z ∈ A.union.fit n ↔ ∃ s, z ∈ (A.stage s).fit n := Iff.rfl

lemma include_stage (s : Finset J) : Included (A.stage s) A.union :=
  fun _ _ h => ⟨s,h⟩

lemma included (e : ∀ s, Included (A.stage s) (B.stage s)) : Included A.union B.union := by
  rintro n _ ⟨s,h⟩
  exact ⟨s,e s n h⟩

lemma vanishes (h : ∀ s, Subsingleton ((A.stage s).C.H p)) : Subsingleton (A.union.C.H p) := by
  apply (A.union.C.vanishes p).mpr
  rintro z ⟨⟨s,hs⟩,hd⟩
  obtain ⟨v,hv,e⟩ := (A.stage s).C.fill p (h s) hs hd
  exact ⟨v,⟨s,hv⟩,e⟩

theorem comparison (e : ∀ s, Included (A.stage s) (B.stage s))
    (h : ∀ s, Function.Bijective ((into (e s)).map p)) :
    Function.Bijective ((into (A.included B e)).map p) := by
  classical
  constructor
  · apply ((into (A.included B e)).map_injective_iff p).mpr
    rintro z ⟨⟨s,hs⟩,hd⟩ ⟨w,⟨t,ht⟩,he⟩
    let u := s ∪ t
    have hu : z ∈ (A.stage u).C.cycles p :=
      ⟨A.mono Finset.subset_union_left p hs,hd⟩
    have hv : (into (e u)).f z ∈ (B.stage u).C.bounds p :=
      ⟨w,B.mono Finset.subset_union_right _ ht,he⟩
    obtain ⟨v,hv',ev⟩ := ((into (e u)).map_injective_iff p).mp (h u).1 z hu hv
    exact ⟨v,⟨u,hv'⟩,ev⟩
  apply ((into (A.included B e)).map_surjective_iff p).mpr
  rintro z ⟨⟨s,hs⟩,hd⟩
  obtain ⟨v,hv,w,hw,he⟩ := ((into (e s)).map_surjective_iff p).mp
    (h s).2 z ⟨hs,hd⟩
  exact ⟨v,⟨⟨s,hv.1⟩,hv.2⟩,w,⟨s,hw⟩,he⟩

end System
end HaefligerThurston.ThinArray.Slit
