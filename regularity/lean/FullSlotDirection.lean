import FullSlotPalette

/-!
# Independence of the distinguished direction in the full compact mark

A finite list with one mandatory strip may be transferred to another
by adjoining the previous distinguished direction to its finite list.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open ThinArray ThinArray.Slit FreeAbelianGroup Assembly
open ThinArray.Sheet (E)
open Fourier.Slot.Rect (action equations compact across)
open scoped Classical

variable {M : Model} {A : Action M}

lemma Test.same_eq {T S : Test A}
    (h : ∀ n, ∀ x y : M.obj n, T.same x y ↔ S.same x y) : T = S := by
  have e : @T.same = @S.same := funext (fun n => funext (fun x => funext (fun y =>
    propext (h n x y))))
  cases T
  cases S
  exact Test.mk.injEq _ _ _ _ _ _ |>.mpr e

namespace Layers

variable {I D J P K Q H O : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {n : ℕ} {R : Cells I K J}
  {B : H → Coordinates I (E D J P) (ℝ × Q)}
  {a : Weight I} {L : I → J → ℝ} {f : O → J}

omit [DecidableEq J] in
lemma add_direction (h : R.Centered B) (j k : H) (s : Finset H) (a : Weight I) :
    ((R.layers B j a).patch s).Smaller ((R.layers B k a).patch (insert j s)) := by
  intro w r hr i z hz
  obtain ⟨c,hc,hx,he⟩ := (R.zone_iff B j h s w r hr i z).mp hz
  refine (R.zone_iff B k h _ w r hr i z).mpr ⟨c,hc,hx,Or.inr ?_⟩
  rcases he with he|⟨l,hl,he⟩
  · exact ⟨j,Finset.mem_insert_self ..,he⟩
  exact ⟨l,Finset.mem_insert_of_mem hl,he⟩

omit [DecidableEq J] in
lemma observations_same (h : R.Centered B) (j k : H) (X : Medium a (E D J P)) :
    compact (R.layers B j a) X = compact (R.layers B k a) X := by
  apply Test.same_eq
  intro n x y
  constructor
  · rintro ⟨s,e⟩
    exact ⟨_,across (add_direction h j k s a) e⟩
  rintro ⟨s,e⟩
  exact ⟨_,across (add_direction h k j s a) e⟩

lemma equations_same (h : R.Centered B) (j k : H) (a : Weight I)
    (L : I → J → ℝ) (f : O → J) :
    equations R B j a L f = equations R B k a L f := by
  unfold equations
  rw [observations_same h j k]

end Layers
end HaefligerThurston.FiniteSlot
