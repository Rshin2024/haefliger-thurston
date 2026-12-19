import FullSlotFiniteCompare

/-!
# Lifting compact plots, chains, cycles and arbitrary marked chains

On an initial lift of a compact cycle the boundary is zero as a germ.
Clear the finite set detected by that boundary. The result is an
actual compact cycle with the prescribed projection.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (D : Full I E B J A)

lemma active_rep (x : M.obj n) (h : D.tail.compact.active.fits x) :
    ∃ y, D.tests.compact.active.fits y ∧ D.project.f y = x := by
  obtain ⟨s,hs⟩ := outside_finset (D.compact (D.rep x).rep (D.base n) h)
  refine ⟨D.masked s (D.rep x),⟨h,?_⟩,rfl⟩
  intro i
  by_cases hi : i ∈ s
  · rw [D.mask_in _ _ hi]
    exact (Marked.equiv _).refl _
  rw [D.mask_out _ _ hi]
  exact hs _ hi

lemma source_lift {z : Col W M} (hz : z ∈ (tensor W D.tail.compact.source).fit n) :
    ∃ v ∈ (tensor W D.tests.compact.source).fit n, D.project.linear.comp v = z :=
  Test.columns_lift _ D.active_rep hz

def sourceProject (W : Type) :
    ChainMap (tensor W D.tests.compact.source).C (tensor W D.tail.compact.source).C where
  f := applyTo D.project.linear
  grade _ _ h w := D.tests.compact.map_source _ _ (fun _ e => e.1) (h w)
  commute _ z _ := D.project_d z

def targetProject (W : Type) :
    ChainMap (tensor W D.tests.compact.target).C (tensor W D.tail.compact.target).C where
  f := applyTo D.project.linear
  grade _ _ h w := Test.maps (fun _ _ e => e.1) (h w) (F:=D.project) (S:=D.tail.compact)
    (T:=D.tests.compact)
  commute _ z _ := D.project_d z

lemma source_lift_cycle [Finite W] {z : Col W M}
    (hz : z ∈ (tensor W D.tail.compact.source).C.cycles n) :
    ∃ v ∈ (tensor W D.tests.compact.source).C.cycles n, D.project.linear.comp v = z := by
  obtain ⟨y,hy,rfl⟩ := D.source_lift hz.1
  cases n with
  | zero =>
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    change (tensor W D.tests.compact.source).C.d y = 0
    rw [columns_zero _ _ y ((tensor W D.tests.compact.source).small _ hy),map_zero]
  | succ n =>
    have he : D.project.linear.comp (D.model.d.comp y) = 0 := by
      rw [← D.project_d]
      exact hz.2
    have hg : ∀ w, (D.model.d.comp y) w ∈ D.model.grade n :=
      fun w => d_grade (hy w).1
    obtain ⟨s,hs⟩ := D.kernel hg he
    refine ⟨_,⟨clear_source s hy,?_⟩,D.project_comp_clear s y⟩
    exact (D.clear_comp_d s y).trans hs

lemma target_lift [Finite W] [Finite J] {z : Col W M}
    (hz : z ∈ (tensor W D.tail.compact.target).fit n) :
    ∃ v ∈ (tensor W D.tests.compact.target).fit n, D.project.linear.comp v = z := by
  rw [← zero_rows D.tail] at hz
  obtain ⟨v,hv,e⟩ := D.lift (H:=zeroRows J W) hz
  exact ⟨v,target_fit.mpr hv,e⟩

end HaefligerThurston.FiniteSlot.Full
