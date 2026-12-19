import FullSlotComparison
import FourierSlotVanishing

/-!
# The exact physical cofinite support tests satisfy the compact comparison
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly
open ThinArray ThinArray.Slit

variable {M : Model} {n m p : ℕ}

lemma domain_equal {P Q : Domain M.complex} (h : ∀ n, ∀ z, z ∈ P.fit n ↔ z ∈ Q.fit n) :
    P = Q := by
  cases P
  cases Q
  exact Domain.mk.injEq _ _ _ _ _ _ |>.mpr (funext (fun n => AddSubgroup.ext (h n)))

lemma domain_zero (P : Domain M.complex) : Subsingleton (P.C.H 0) := by
  apply (P.C.vanishes _).mpr
  intro x hx
  have e : x ∈ M.grade 0 := P.small 0 hx.1
  rw [grade_zero,AddSubgroup.mem_bot] at e
  rw [e]
  exact AddSubgroup.zero_mem _

namespace Layers

variable {I E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} (T : Slit.Layers a E H) (X : Medium a E)

lemma source_eq (e : T.Within X) :
    (Fourier.Slot.Rect.compact T X).source = (T.source X e).union := by
  apply domain_equal
  intro k z
  rw [Test.source_span]
  constructor
  · intro hz
    apply (AddSubgroup.closure_le _).mpr _ hz
    rintro _ ⟨x,⟨s,hx⟩,rfl⟩
    exact (T.source_iff X e).mpr ⟨s,AddSubgroup.subset_closure ⟨x,hx,rfl⟩⟩
  intro hz
  obtain ⟨s,hs⟩ := (T.source_iff X e).mp hz
  apply (AddSubgroup.closure_le _).mpr _ hs
  rintro _ ⟨x,hx,rfl⟩
  exact AddSubgroup.subset_closure ⟨x,⟨s,hx⟩,rfl⟩

lemma target_eq : (Fourier.Slot.Rect.compact T X).target = (T.relative X).union :=
  domain_equal (fun _ _ => Fourier.Slot.Rect.compact_iff)

theorem computes (e : T.Within X) (h : T.Resolves p) (hp : 0 < p) :
    Computes (Fourier.Slot.Rect.compact T X).source (Fourier.Slot.Rect.compact T X).target p := by
  rw [source_eq T X e,target_eq]
  refine ⟨(T.source X e).included _ (T.stage_inc X e),?_⟩
  rintro (_|i) hi
  · exact ⟨fun _ _ _ => (domain_zero _).elim _ _,fun _ => ⟨0,(domain_zero _).elim _ _⟩⟩
  exact T.comparison X e h hp hi

end Layers
end HaefligerThurston.FiniteSlot
