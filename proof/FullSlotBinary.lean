import FullSlotRestriction

/-!
# A binary splitting of compact arrays at any prescribed finite slot
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model Binary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)
open AffinePlot (Point corner)

variable {M : Model} {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} (D : Full I E B J A) (T : Test A) (i : I)

open scoped Classical in
def replace (x : (Interior.space (D.room i).total).obj n) (y : D.Entry n) : D.Entry n where
  germ := y.germ
  slot j := if j = i then x.val else y.slot j
  rep := D.congr y.rep (by
    filter_upwards [eventually_cofinite_ne i] with j hj
    exact (ite_eq_right hj).symm)
  allowed j := by
    split
    · subst j
      let F := Exterior.seams _ (D.seam i) (D.apart i)
      exact F.transfer ((Look.equiv _).symm (Inner.exterior x.property)) (F.base n)
    exact y.allowed _

lemma replace_here (x : (Interior.space (D.room i).total).obj n) (y : D.Entry n) :
    (D.replace i x y).slot i = x.val := by
  classical
  simp [replace]

lemma replace_there (x : (Interior.space (D.room i).total).obj n) (y : D.Entry n)
    {j : I} (e : j ≠ i) : (D.replace i x y).slot j = y.slot j := by
  classical
  simp only [replace,ite_eq_right e]

lemma replace_active (x : (Interior.space (D.room i).total).obj n) (y : D.Entry n)
    (hy : (D.restrict T).active.fits y) : (D.restrict T).active.fits (D.replace i x y) := by
  apply (D.active_iff T _).mpr
  refine ⟨hy.1,?_⟩
  intro j
  by_cases e : j = i
  · subst j;rw [D.replace_here];exact x.property
  rw [D.replace_there _ _ _ e]
  exact marked_base.mp (hy.2 _)

abbrev compactModel := (D.restrict T).active.model

def binary : Binary (Interior.space (D.room i).total) (D.compactModel T) (D.compactModel T) where
  mix := {
    pair x y := ⟨_,D.replace_active T i x y.val y.property⟩
    based _ := by
      apply Subtype.ext
      apply Entry.ext
      intro j
      by_cases e : j = i
      · subst j;exact D.replace_here _ _ _
      exact D.replace_there _ _ _ e
    natural x y v := by
      apply Subtype.ext
      apply Entry.ext
      intro j
      change ((D.replace _ x y.val).slot j).pull (corner ∘ v) = (D.replace _ _ _).slot j
      by_cases e : j = i
      · subst j;rw [D.replace_here,D.replace_here]
      rw [D.replace_there _ _ _ e,D.replace_there _ _ _ e]
      rfl }
  first := {
    f x := ⟨_,marked_base.mp (x.property.2 i)⟩
    based _ := rfl
    pull _ _ := rfl }
  second := {
    f x := ⟨_,D.clear_active {i} T x.property⟩
    based _ := Subtype.ext ((D.clear {i}).based _)
    pull x f := Subtype.ext ((D.clear {i}).pull x.val f) }
  reconstruct x := by
    apply Subtype.ext
    apply Entry.ext
    intro j
    by_cases e : j = i
    · subst j;exact D.replace_here _ _ _
    exact (D.replace_there _ _ _ e).trans (D.mask_out _ x.val (mt Finset.mem_singleton.mp e))

lemma left_value (x : (D.compactModel T).obj n) :
    ((D.binary T i).left.f x).val = (D.keep {i}).f x.val := by
  apply Entry.ext
  intro j
  by_cases e : j = i
  · subst j
    exact (D.replace_here _ _ _).trans (D.keep_in {i} x.val (Finset.mem_singleton_self i)).symm
  exact (D.replace_there _ _ _ e).trans (D.keep_out _ x.val (mt Finset.mem_singleton.mp e)).symm

lemma right_value (x : (D.compactModel T).obj n) :
    ((D.binary T i).right.f x).val = (D.clear {i}).f x.val := by
  apply Entry.ext
  intro j
  by_cases e : j = i
  · subst j
    exact (D.replace_here _ _ _).trans (D.mask_in {i} x.val (Finset.mem_singleton_self i)).symm
  exact D.replace_there _ _ _ e

end HaefligerThurston.FiniteSlot.Full
