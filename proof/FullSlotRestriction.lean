import FullSlotCells

/-!
# Changing the compact test on the tail while keeping every finite slot

At individual coordinates both systems allow all compact plots in
the reserved open cells. Only the chosen tail observation changes.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)
open AffinePlot (Point corner)

variable {M : Model} {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {T S : Test A}

lemma Test.source_image (T : Test A) {z : M.A} :
    z ∈ T.source.fit n ↔ ∃ v ∈ T.active.model.grade n, T.active.inclusion.linear v = z := by
  constructor
  · intro h
    exact lift_on_span T.active.inclusion h.1 h.2 (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  rintro ⟨v,hv,rfl⟩
  apply map_of_span _ hv
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_red]
  exact T.source_red x.property

lemma Test.mono (e : ∀ {k}, ∀ x : M.obj k, T.active.fits x → S.active.fits x) :
    Included T.source S.source :=
  fun _ _ h => ⟨h.1,span_mono e h.2⟩

namespace Full

variable (D : Full I E B J A)

def restrict (T : Test A) : Test D.action where
  same x y := T.same x.germ y.germ ∧ ∀ i, Marked (D.room i).total (x.slot i) (y.slot i)
  equiv _ := ⟨fun _ => ⟨(T.equiv _).refl _,fun _ => (Marked.equiv _).refl _⟩,
    fun e => ⟨(T.equiv _).symm e.1,fun i => (Marked.equiv _).symm (e.2 i)⟩,
    fun e h => ⟨(T.equiv _).trans e.1 h.1,fun i => (Marked.equiv _).trans (e.2 i) (h.2 i)⟩⟩
  sample := by
    rintro m k x y ⟨e,h⟩ v
    refine ⟨T.sample e v,?_⟩
    intro i
    obtain ⟨K,hk,k,p⟩ := h i
    exact ⟨K,hk,k,p.pull v⟩

lemma restrict_compact : D.restrict D.tail.compact = D.tests.compact := rfl

lemma active_iff (T : Test A) (x : D.Entry n) : (D.restrict T).active.fits x ↔
    T.active.fits x.germ ∧ ∀ i, Inner (D.room i).total (x.slot i) :=
  ⟨fun h => ⟨h.1,fun i => marked_base.mp (h.2 i)⟩,
    fun h => ⟨h.1,fun i => marked_base.mpr (h.2 i)⟩⟩

lemma restrict_mono (e : ∀ {k}, ∀ x : M.obj k, T.active.fits x → S.active.fits x) :
    Included (D.restrict T).source (D.restrict S).source :=
  Test.mono (fun _ h => ⟨e _ h.1,h.2⟩)

open scoped Classical in
def keepEntry (s : Finset I) (x : D.Entry n) : D.Entry n where
  germ := M.base n
  slot i := if i ∈ s then x.slot i else Plot.base
  rep := D.congr (D.base _) (by
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
    exact (ite_eq_right (show i ∉ s from hi)).symm)
  allowed i := by
    split
    · exact x.allowed i
    exact (periodic (D.seam i)).base _

lemma keep_in (s : Finset I) (x : D.Entry n) {i} (h : i ∈ s) :
    (D.keepEntry s x).slot i = x.slot i := by
  classical
  simp only [keepEntry,ite_eq_left h]

lemma keep_out (s : Finset I) (x : D.Entry n) {i} (h : i ∉ s) :
    (D.keepEntry s x).slot i = Plot.base := by
  classical
  simp only [keepEntry,ite_eq_right h]

def keep (s : Finset I) : Map D.model D.model where
  f := D.keepEntry s
  based _ := Entry.ext fun i => by
    by_cases h : i ∈ s
    · exact D.keep_in _ _ h
    exact D.keep_out _ _ h
  pull x v := Entry.ext fun i => by
    change (D.keepEntry s (x.pull (corner ∘ v))).slot i = ((D.keepEntry s x).slot i).pull (corner ∘ v)
    by_cases h : i ∈ s
    · rw [D.keep_in _ _ h,D.keep_in _ _ h];rfl
    rw [D.keep_out _ _ h,D.keep_out _ _ h,Plot.pull_base]

lemma keep_active (s : Finset I) (T S : Test A) {x : D.Entry n}
    (h : (D.restrict T).active.fits x) : (D.restrict S).active.fits ((D.keep s).f x) := by
  refine ⟨(S.equiv _).refl _,?_⟩
  intro i
  change Marked _ ((D.keepEntry s x).slot i) Plot.base
  by_cases hi : i ∈ s
  · rw [D.keep_in _ _ hi];exact h.2 i
  rw [D.keep_out _ _ hi]
  exact (Marked.equiv _).refl _

lemma clear_active (s : Finset I) (T : Test A) {x : D.Entry n}
    (h : (D.restrict T).active.fits x) : (D.restrict T).active.fits ((D.clear s).f x) := by
  refine ⟨h.1,?_⟩
  intro i
  change Marked _ ((D.masked s x).slot i) Plot.base
  by_cases hi : i ∈ s
  · rw [D.mask_in _ _ hi];exact (Marked.equiv _).refl _
  rw [D.mask_out _ _ hi]
  exact h.2 i

end Full
end HaefligerThurston.FiniteSlot
