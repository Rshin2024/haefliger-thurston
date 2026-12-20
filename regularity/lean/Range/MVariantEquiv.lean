import Range.MVariant
import Range.MPairRows

/-! Recording the extra bases identifies the variant model with one more block. -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component Critical.Shift FiniteOrderTools.Placement.Linear

variable {n r a k : ℕ} {M : Marks} {U : Set (E n)}

namespace NObj

private theorem disjoint_extra (x : NObj n r M U (a+1) k) (i : M.B) :
    Disjoint ((x.row 0).active i)
      (moved (x.row 0).base (fun j : Fin a => (x.row j.succ).base)) := by
  apply Set.disjoint_left.mpr
  rintro v hv ⟨j,s,hne⟩
  exact hne ((x.same 0 j.succ).2 s (show v ∈ (x.row 0).allActive from ⟨i,hv⟩)).symm

/-- Retain row zero and store the bases of the remaining rows in the new block. -/
def selected (x : NObj n r M U (a+1) k) : YObj n r (M.plus a) U k where
  base := (x.row 0).base
  entry
    | none => fun j => (x.row j.succ).base
    | some i => (x.row 0).entry i
  disjoint := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j => exact (x.disjoint_extra j).symm
    | some i =>
      cases j with
      | none => exact x.disjoint_extra i
      | some j => exact (x.row 0).disjoint (fun e => h (congrArg some e))

end NObj

def select (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) :
    Model.Map (N n r M U (a+1)) (Y n r (M.plus a) U) where
  f := NObj.selected
  based _ := by
    refine YObj.ext rfl ?_
    intro i
    cases i <;> intro l <;> rfl
  pull _ _ := by
    refine YObj.ext rfl ?_
    intro i
    cases i <;> intro l <;> rfl

namespace YObj

private def replaceEntry (g b f : XObj n r U k) : XObj n r U k := by
  refine ⟨⟨fun s => g.val.val s * ((b.val.val s)⁻¹ * f.val.val s),
    g.val.regular.mul (b.val.regular.inv.mul f.val.regular), ?_⟩, ?_⟩
  · simp only [g.val.start,b.val.start,f.val.start,inv_one,one_mul]
  obtain ⟨K,hK,hKU,hg⟩ := g.property
  obtain ⟨L,hL,hLU,hb⟩ := b.property
  obtain ⟨P,hP,hPU,hf⟩ := f.property
  refine ⟨K ∪ (L ∪ P),hK.union (hL.union hP),
    Set.union_subset hKU (Set.union_subset hLU hPU),fun s => ?_⟩
  exact ((hg s).mono Set.subset_union_left).mul
    ((((hb s).inv.mono Set.subset_union_left).mul
      ((hf s).mono Set.subset_union_right)).mono Set.subset_union_right)

private theorem replace_sub (x : YObj n r M U k) (g : XObj n r U k) (i : M.B) :
    moved g (fun l => replaceEntry g x.base (x.entry i l)) ⊆ x.active i := by
  rintro v ⟨l,s,hne⟩
  refine (x.mem_active i v).mpr ⟨l,s,?_⟩
  intro he
  exact hne (congrArg (g.val.val s) he)

/-- Compose the retained relative motions on the left with a new base. -/
def variant (x : YObj n r M U k) (g : XObj n r U k) : YObj n r M U k where
  base := g
  entry i l := replaceEntry g x.base (x.entry i l)
  disjoint := fun i j h => (x.disjoint h).mono (x.replace_sub g i) (x.replace_sub g j)

theorem same_variant (x : YObj n r M U k) (g : XObj n r U k)
    (h : ∀ s, Set.EqOn (x.base.val.val s) (g.val.val s) x.allActive) :
    x.Same (x.variant g) := by
  refine ⟨?_,h⟩
  intro i l s
  change x.w i l s = (g.val.val s)⁻¹ * (g.val.val s * x.w i l s)
  rw [inv_mul_cancel_left]

def firstRow (x : YObj n r (M.plus a) U k) : YObj n r M U k where
  base := x.base
  entry i := x.entry (some i)
  disjoint := fun _ _ h => x.disjoint (fun e => h (Option.some.inj e))

private theorem other_same (x : YObj n r (M.plus a) U k) (j : Fin a) :
    x.firstRow.Same (x.firstRow.variant (x.entry none j)) := by
  apply same_variant
  rintro s v ⟨i,hi⟩
  by_contra h
  have hdis := x.disjoint (show (some i : (M.plus a).B) ≠ none from by simp)
  exact Set.disjoint_left.mp hdis hi ⟨j,s,Ne.symm h⟩

def variants (x : YObj n r (M.plus a) U k) : NObj n r M U (a+1) k where
  tip := x.firstRow.cls
  row := Fin.cons x.firstRow (fun j => x.firstRow.variant (x.entry none j))
  over := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact cls_eq.mpr (x.other_same j).symm

theorem selected_variants (x : YObj n r (M.plus a) U k) : x.variants.selected = x := by
  refine YObj.ext rfl ?_
  intro i
  cases i <;> intro l <;> rfl

end YObj

theorem NObj.variants_selected (x : NObj n r M U (a+1) k) : x.selected.variants = x := by
  have htip : x.selected.variants.tip = x.tip := x.over 0
  apply NObj.ext htip
  intro i
  have hs := YObj.cls_eq.mp (((x.selected.variants.over i).trans htip).trans (x.over i).symm)
  apply hs.eq_of_base_eq
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem NObj.selected_injective :
    Function.Injective (NObj.selected (n := n) (r := r) (M := M) (U := U) (a := a)
        (k := k)) :=
  Function.LeftInverse.injective (g := YObj.variants) NObj.variants_selected

def assemble (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) :
    Model.Map (Y n r (M.plus a) U) (N n r M U (a+1)) where
  f := YObj.variants
  based k := by
    apply NObj.selected_injective
    exact (YObj.selected_variants _).trans ((select n r M U a).based k).symm
  pull x u := by
    apply NObj.selected_injective
    exact (YObj.selected_variants _).trans
      (((select n r M U a).pull (YObj.variants x) u).trans
        (congrArg (fun y => (Y n r (M.plus a) U).pull y u) (YObj.selected_variants x))).symm

theorem select_assemble (y : YObj n r (M.plus a) U k) :
    (select n r M U a).f ((assemble n r M U a).f y) = y :=
  YObj.selected_variants y

theorem assemble_select (x : NObj n r M U (a+1) k) :
    (assemble n r M U a).f ((select n r M U a).f x) = x :=
  NObj.variants_selected x

end HTRange
