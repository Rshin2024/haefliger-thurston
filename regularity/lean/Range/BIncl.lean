import Range.MModel

/-! Enlargement of a support carrier leaves all component maps unchanged. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r k : ℕ} {M : Marks} {U V W : Set (E n)}

def XObj.incl (x : XObj n r U k) (h : U ⊆ V) : XObj n r V k := by
  refine ⟨x.val, ?_⟩
  obtain ⟨L, hc, hs, he⟩ := x.property
  exact ⟨L, hc, hs.trans h, he⟩

def YObj.incl (x : YObj n r M U k) (h : U ⊆ V) : YObj n r M V k where
  base := x.base.incl h
  entry i l := (x.entry i l).incl h
  disjoint := x.disjoint

def zIncl (n r : ℕ) (M : Marks) {U V : Set (E n)} (h : U ⊆ V) :
    Model.Map (Z n r M U) (Z n r M V) where
  f := Quotient.map (fun y => YObj.incl y h) (fun _ _ hs => hs)
  based _ := rfl
  pull x _ := by
    induction x using Quotient.inductionOn with
    | _ _ => rfl

theorem zIncl_cls (x : YObj n r M U k) (h : U ⊆ V) :
    (zIncl n r M h).f x.cls = (x.incl h).cls := rfl

end HTRange
