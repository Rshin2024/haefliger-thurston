import FullSlotMap

/-!
# Clearing finitely many exceptional coordinates
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) {n : ℕ}

lemma respects : Preserves D.tests D.tail D.project :=
  ⟨fun h => h.1,fun _ {_ _ _} h => h.1⟩

open scoped Classical in
def masked (F : Finset I) (x : D.Entry n) : D.Entry n where
  germ := x.germ
  slot i := if i ∈ F then Plot.base else x.slot i
  rep := D.congr x.rep (by
    filter_upwards [F.finite_toSet.compl_mem_cofinite] with i hi
    exact (ite_eq_right (show i ∉ F from hi)).symm)
  allowed i := by
    split
    · exact (periodic (D.seam i)).base _
    exact x.allowed i

lemma mask_in (F : Finset I) (x : D.Entry n) {i} (h : i ∈ F) :
    (D.masked F x).slot i = Plot.base := by
  classical
  simp only [masked,ite_eq_left h]

lemma mask_out (F : Finset I) (x : D.Entry n) {i} (h : i ∉ F) :
    (D.masked F x).slot i = x.slot i := by
  classical
  simp only [masked,ite_eq_right h]

def clear (F : Finset I) : Map D.model D.model where
  f := D.masked F
  based n := Entry.ext fun i => by
    by_cases h : i ∈ F
    · exact D.mask_in _ _ h
    exact D.mask_out _ _ h
  pull x v := Entry.ext fun i => by
    change (D.masked F (x.pull (AffinePlot.corner ∘ v))).slot i =
      ((D.masked F x).slot i).pull (AffinePlot.corner ∘ v)
    by_cases h : i ∈ F
    · rw [D.mask_in _ _ h,D.mask_in _ _ h,Plot.pull_base]
    rw [D.mask_out _ _ h,D.mask_out _ _ h]
    rfl

lemma keeps (F : Finset I) : Preserves D.tests D.tests (D.clear F) := by
  constructor
  · intro n x y h
    refine ⟨h.1,?_⟩
    intro i
    change Marked _ ((D.masked F x).slot i) ((D.masked F y).slot i)
    by_cases he : i ∈ F
    · rw [D.mask_in _ _ he,D.mask_in _ _ he]
      exact (Marked.equiv _).refl _
    rw [D.mask_out _ _ he,D.mask_out _ _ he]
    exact h.2 i
  intro j n x y h
  refine ⟨h.1,?_⟩
  intro i
  change Look _ ((D.masked F x).slot i) ((D.masked F y).slot i)
  by_cases he : i ∈ F
  · rw [D.mask_in _ _ he,D.mask_in _ _ he]
    exact (Look.equiv _).refl _
  rw [D.mask_out _ _ he,D.mask_out _ _ he]
  exact h.2 i

lemma clear_empty (z : D.model.A) : (D.clear ∅).linear z = z := by
  apply on_gen (g:=AddMonoidHom.id _)
  intro k x
  rw [Map.linear_gen,AddMonoidHom.id_apply]
  exact congrArg (gen (M:=D.model)) (Entry.ext fun i => D.mask_out _ _ (Finset.notMem_empty _))

lemma project_clear (F : Finset I) (z : D.model.A) :
    D.project.linear ((D.clear F).linear z) = D.project.linear z := by
  apply on_gen (f:=D.project.linear.comp (D.clear F).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  rfl

lemma clear_union [DecidableEq I] (F G : Finset I) (z : D.model.A) :
    (D.clear F).linear ((D.clear G).linear z) = (D.clear (F ∪ G)).linear z := by
  apply on_gen (f:=(D.clear F).linear.comp (D.clear G).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  apply congrArg (gen (M:=D.model))
  apply Entry.ext
  intro i
  change (D.masked F (D.masked G x)).slot i = (D.masked (F ∪ G) x).slot i
  by_cases h : i ∈ F
  · rw [D.mask_in _ _ h,D.mask_in _ _ (Finset.mem_union_left _ h)]
  rw [D.mask_out _ _ h]
  by_cases e : i ∈ G
  · rw [D.mask_in _ _ e,D.mask_in _ _ (Finset.mem_union_right _ e)]
  rw [D.mask_out _ _ e,D.mask_out _ _ (mt Finset.mem_union.mp (not_or.mpr ⟨h,e⟩))]

end HaefligerThurston.FiniteSlot.Full
