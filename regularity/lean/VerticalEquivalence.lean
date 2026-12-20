import VerticalRestriction

/-! Passing between the normalized and reduced ordinary signed models
in homology. The action on cycles is inclusion in one direction and
literal signed representatives in the other. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

open Model
variable {M N : Model} {x : M.obj n} {z : M.A} {r : ℕ}

open FiniteSlot
variable {I J : Type} {A : Action M} {Q : Equations A J} {H : J → AddSubgroup (FreeAbelianGroup I)}


def into (Q : Equations A J) : Assembly.ChainMap (normalized Q).C (domain Q).C where
  f := AddMonoidHom.id _
  grade _ _ e := e.1
  commute _ _ _ := rfl

lemma projected (e : z ∈ selected Q n) : project M z ∈ (normalized Q).fit n :=
  normalized_iff.mpr ⟨norm.selected e,idem _ _⟩

def out (Q : Equations A J) : Assembly.ChainMap (domain Q).C (normalized Q).C where
  f := project M
  grade _ _ := projected
  commute _ _ _ := Vertical.commute _ _

lemma into_out (Q : Equations A J) (x : (domain Q).C.H n) :
    (into Q).map n ((out Q).map n x) = x := by
  obtain ⟨z,rfl⟩ := (domain Q).C.cls_surj n x
  symm
  apply ((domain Q).C.cls_eq n z _).mpr
  exact ⟨_,hom.selected z.property.1,hom_eq M z.val z.property.2⟩

lemma out_into (Q : Equations A J) (x : (normalized Q).C.H n) :
    (out Q).map n ((into Q).map n x) = x := by
  obtain ⟨z,rfl⟩ := (normalized Q).C.cls_surj n x
  rw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls]
  exact congrArg ((normalized Q).C.cls n)
    (Subtype.ext (normalized_iff.mp (show z.val ∈ (normalized Q).fit n from z.property.1)).2)

def equivalence (Q : Equations A J) (n : ℕ) :
    (normalized Q).C.H n ≃+ (domain Q).C.H n where
  __ := (into Q).map n
  invFun := (out Q).map n
  left_inv := out_into Q
  right_inv := into_out Q

lemma compact_class (T : Test A) (x : T.source.C.cycles n) :
    ∃ y : T.source.C.cycles n, y.val=project M x.val ∧
      T.source.C.cls n y = T.source.C.cls n x := by
  have h : M.d x.val=0 := x.property.2
  have c : project M x.val ∈ T.source.C.cycles n :=
    ⟨norm.source T x.property.1,by
      change M.d (project M x.val) = 0
      rw [commute,h,map_zero]⟩
  refine ⟨⟨_,c⟩,rfl,Eq.symm ((T.source.C.cls_eq ..).mpr ?_)⟩
  exact ⟨_,hom.source T x.property.1,hom_eq M x.val h⟩

end HaefligerThurston.Vertical
