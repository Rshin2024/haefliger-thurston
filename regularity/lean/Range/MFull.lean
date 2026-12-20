import Range.MErase
import Mathlib.Data.Fintype.Card

/-! # Recovering all marked and ordinary fillings from active cycles -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools FiniteOrderTools.Placement.Linear
open scoped Classical

variable {n r k p : ℕ} {M : Marks} {U : Set (E n)}

namespace Full

/-- Drop a block without changing the lengths of the other blocks. -/
abbrev omitMark (M : Marks) (i : M.B) : Marks where
  B := {j : M.B // j ≠ i}
  fin := inferInstance
  len j := M.len j.val

theorem card_omit (i : M.B) :
    Fintype.card (omitMark M i).B < Fintype.card M.B :=
  Fintype.card_subtype_lt (p := fun j : M.B => j ≠ i) (x := i) (not_not.mpr rfl)

def restrictLabel (i : M.B) (x : YObj n r M U k) : YObj n r (omitMark M i) U k where
  base := x.base
  entry j := x.entry j.val
  disjoint := fun _ _ h => x.disjoint (fun e => h (Subtype.ext e))

/-- Insert the deleted block with all its entries equal to the base plot. -/
def restoreLabel (i : M.B) (x : YObj n r (omitMark M i) U k) : YObj n r M U k where
  base := x.base
  entry j l := if h : j = i then x.base else x.entry ⟨j,h⟩ l
  disjoint := by
    intro j t ne
    apply Set.disjoint_left.mpr
    rintro a ⟨l,s,hl⟩ ⟨m,u,hm⟩
    by_cases hj : j = i
    · exact hl (by simp [hj])
    by_cases ht : t = i
    · exact hm (by simp [ht])
    have ne' : (⟨j,hj⟩ : (omitMark M i).B) ≠ ⟨t,ht⟩ :=
      fun h => ne (congrArg Subtype.val h)
    exact Set.disjoint_left.mp (x.disjoint ne')
      ⟨l,s,by simpa only [dite_eq_right hj] using hl⟩
      ⟨m,u,by simpa only [dite_eq_right ht] using hm⟩

theorem restore_restrict (i : M.B) (x : YObj n r M U k) :
    restoreLabel i (restrictLabel i x) = x.erased i := by
  apply YObj.ext
  · rfl
  intro j l
  rw [YObj.erased_entry]
  by_cases h : j = i <;> simp [restoreLabel,restrictLabel,h]

abbrev oneMark : Marks where
  B := Unit
  fin := inferInstance
  len _ := 1

def oneLabel (x : XObj n r U k) : YObj n r oneMark U k where
  base := xBase n r U k
  entry _ _ := x
  disjoint := by
    intro i j h
    exact (h (Subsingleton.elim (α := Unit) i j)).elim

theorem erase_oneLabel (i : oneMark.B) (x : XObj n r U k) :
    (oneLabel x).erased i = yBase n r oneMark U k := by
  apply YObj.ext
  · rfl
  intro j l
  have h : j = i := Subsingleton.elim (α := Unit) _ _
  subst j
  exact YObj.erased_self _ _ _

theorem retract_bounds {A B : Model} (f : Model.Map A B) (g : Model.Map B A)
    (h : ∀ m (x : A.obj m), g.f (f.f x) = x) {z : A.A}
    (hz : f.linear z ∈ B.complex.bounds p) : z ∈ A.complex.bounds p := by
  have e : g.linear (f.linear z) = z := by
    apply Model.on_gen (f := g.linear.comp f.linear) (g := AddMonoidHom.id _)
    intro m x
    rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,h]
    rfl
  rw [← e]
  exact g.chain.onBounds p hz

def forgetMark (n r : ℕ) (M : Marks) (U : Set (E n)) (i : M.B) :
    Model.Map (Y n r M U) (Y n r (omitMark M i) U) where
  f x := restrictLabel i x
  based _ := rfl
  pull _ _ := rfl

def restoreMark (n r : ℕ) (M : Marks) (U : Set (E n)) (i : M.B) :
    Model.Map (Y n r (omitMark M i) U) (Y n r M U) where
  f x := restoreLabel i x
  based k := by
    change restoreLabel i (yBase n r (omitMark M i) U k) = yBase n r M U k
    apply YObj.ext
    · rfl
    intro j l
    simp [restoreLabel,yBase]
  pull := by
    intro k m x u
    change restoreLabel i (YObj.pull x u) = (restoreLabel i x).pull u
    apply YObj.ext
    · rfl
    intro j l
    by_cases h : j = i <;> simp [restoreLabel,YObj.pull,YObj.reparam,h]

def oneIn (n r : ℕ) (U : Set (E n)) :
    Model.Map (X n r U) (Y n r oneMark U) where
  f x := oneLabel x
  based _ := rfl
  pull := by
    intro k m x u
    change oneLabel (XObj.pull x u) = (oneLabel x).pull u
    exact YObj.ext (XObj.pull_base u).symm (fun _ _ => rfl)

def oneOut (n r : ℕ) (U : Set (E n)) :
    Model.Map (Y n r oneMark U) (X n r U) where
  f x := YObj.entry x () 0
  based _ := rfl
  pull _ _ := rfl

def readBase (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (Y n r M U) (X n r U) where
  f x := YObj.base x
  based _ := rfl
  pull _ _ := rfl

def repeatBase (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (X n r U) (Y n r M U) where
  f x := ⟨x,fun _ _ => x,by
    intro i j _
    apply Set.disjoint_left.mpr
    rintro a ⟨_,_,h⟩
    exact (h rfl).elim⟩
  based _ := rfl
  pull _ _ := rfl

theorem empty_fill (hempty : IsEmpty M.B) (hx : Fill (X n r U) p) :
    Fill (Y n r M U) p := by
  apply ((Y n r M U).complex.vanishes p).mpr
  intro z hz
  refine retract_bounds (readBase n r M U) (repeatBase n r M U) ?_ ?_
  · intro k x
    apply YObj.ext
    · rfl
    intro i
    exact (hempty.false i).elim
  exact ((X n r U).complex.vanishes p).mp hx ((readBase n r M U).chain.onCycles p hz)

theorem one_killed (i : oneMark.B)
    {z : (X n r U).A} (hz : z ∈ (X n r U).grade p) :
    (erase n r oneMark U i).linear ((oneIn n r U).linear z) = 0 := by
  apply Refinement.eq_of_span (f := (erase n r oneMark U i).linear.comp (oneIn n r U).linear)
    (g := 0) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,Model.Map.linear_red,Model.Map.linear_red]
  exact (congrArg (Model.red (M := Y n r oneMark U)) (erase_oneLabel i x)).trans
    (Model.red_base _ _)

theorem omitted_bounds (i : M.B)
    (h : Fill (Y n r (omitMark M i) U) p)
    {z : (Y n r M U).A} (hz : z ∈ (Y n r M U).complex.cycles p) :
    (erase n r M U i).linear z ∈ (Y n r M U).complex.bounds p := by
  have eq : (erase n r M U i).linear z =
      (restoreMark n r M U i).linear ((forgetMark n r M U i).linear z) := by
    apply Model.on_gen (f := (erase n r M U i).linear)
      (g := (restoreMark n r M U i).linear.comp (forgetMark n r M U i).linear)
    intro k x
    rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
    exact congrArg (Model.gen (M := Y n r M U)) (restore_restrict i x).symm
  rw [eq]
  exact (restoreMark n r M U i).chain.onBounds p
    (((Y n r (omitMark M i) U).complex.vanishes p).mp h
      ((forgetMark n r M U i).chain.onCycles p hz))

/-- Every subtraction in the projection subtracts a boundary from a cycle. -/
theorem fill_marked
    (h : ∀ z ∈ (Y n r M U).complex.cycles p, Active z →
      z ∈ (Y n r M U).complex.bounds p)
    (hd : ∀ i : M.B, Fill (Y n r (omitMark M i) U) p) :
    Fill (Y n r M U) p := by
  apply ((Y n r M U).complex.vanishes p).mpr
  intro z hz
  have back (L : List M.B) : P n r M U L z ∈ (Y n r M U).complex.bounds p →
      z ∈ (Y n r M U).complex.bounds p := by
    induction L with
    | nil => exact fun h0 => h0
    | cons i L ih =>
      intro hb
      rw [P_cons] at hb
      have hi := omitted_bounds i (hd i) (P_cycle L hz)
      apply ih
      simpa only [sub_add_cancel] using ((Y n r M U).complex.bounds p).add_mem hb hi
  exact back (allMarks M)
    (h _ (P_cycle _ hz) (P_active _ (mem_allMarks M) z))

end Full

/-- One mark recovers the ordinary result. For all marked models, induct on the
number of blocks, using the ordinary result on the empty shape. -/
theorem full_of_active {n r p : ℕ} {U : Set (E n)}
    (h : ∀ (M : Marks) [Nonempty M.B] (z : (Y n r M U).A),
      z ∈ (Y n r M U).complex.cycles p → Active z →
      z ∈ (Y n r M U).complex.bounds p) :
    Fill (X n r U) p ∧ ∀ M : Marks, Fill (Y n r M U) p := by
  have hx : Fill (X n r U) p := by
    apply ((X n r U).complex.vanishes p).mpr
    intro z hz
    have : Nonempty Full.oneMark.B := ⟨()⟩
    apply Full.retract_bounds (Full.oneIn n r U) (Full.oneOut n r U) (fun _ _ => rfl)
    exact h Full.oneMark _ ((Full.oneIn n r U).chain.onCycles p hz)
      (fun i => Full.one_killed i hz.1)
  refine ⟨hx,?_⟩
  intro M
  generalize ht : Fintype.card M.B = t
  induction t using Nat.strong_induction_on generalizing M with
  | h t ih =>
    rcases isEmpty_or_nonempty M.B with hempty | hne
    · exact Full.empty_fill hempty hx
    apply Full.fill_marked (h M)
    intro i
    exact ih _ ((Full.card_omit i).trans_eq ht) (Full.omitMark M i) rfl

end HTRange
