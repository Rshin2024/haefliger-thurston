import FiniteSlotRestrict

/-!
# The exact three-factor equations for a geometric gap
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Exterior
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup
open ThinArray.Slit (pairs pairs_iff)

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {U S : Set E} (D : Exterior U) (hu : IsOpen U)

include hu in
lemma compact_eq (Q : Test A) {z : (both D.gapped.model M).A} :
    z ∈ ((D.gapped.limit (see Uᶜ)).product Q).ker n ↔
    z ∈ (D.product hu M).ker (Test.blind (innerRegion U).action)
      ((Test.exactly D.outer.action).product Q) n := by
  let F := D.product hu M
  let T := (D.gapped.limit (see Uᶜ)).product Q
  let R := (Test.exactly D.outer.action).product Q
  have he (x y : (both D.gapped.model M).obj n) :
      T.same x y ↔ F.same (Test.blind (innerRegion U).action) R x y := by
    have k : T.same (F.mix.pair (F.first.f x) (F.second.f x))
        (F.mix.pair (F.first.f y) (F.second.f y)) ↔
        R.same (F.second.f x) (F.second.f y) := D.glue_mark Q _ _ _ _
    rw [F.reconstruct,F.reconstruct] at k
    exact k.trans ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  constructor
  · exact fun h => pair_mono (R:=T.same) (S:=F.same (Test.blind (innerRegion U).action) R)
      (fun x y => (he x y).mp) h
  exact fun h => pair_mono (S:=T.same) (R:=F.same (Test.blind (innerRegion U).action) R)
    (fun x y => (he x y).mpr) h

include hu in
lemma sheet_eq (e : U ⊆ S) (Q : Test A) {z : (both D.gapped.model M).A} :
    z ∈ ((D.gapped.limit (see S)).product Q).ker n ↔
    z ∈ (D.product hu M).ker (Test.exactly (innerRegion U).action)
      ((D.outer.limit (see S)).product Q) n := by
  let F := D.product hu M
  let T := (D.gapped.limit (see S)).product Q
  let R := (D.outer.limit (see S)).product Q
  have he (x y : (both D.gapped.model M).obj n) :
      T.same x y ↔ F.same (Test.exactly (innerRegion U).action) R x y := by
    have k : T.same (F.mix.pair (F.first.f x) (F.second.f x))
        (F.mix.pair (F.first.f y) (F.second.f y)) ↔
        F.first.f x = F.first.f y ∧ R.same (F.second.f x) (F.second.f y) :=
      D.glue_sheet hu e Q _ _ _ _
    rw [F.reconstruct,F.reconstruct] at k
    exact k
  constructor
  · exact fun h => pair_mono (R:=T.same) (S:=F.same (Test.exactly (innerRegion U).action) R)
      (fun x y => (he x y).mp) h
  exact fun h => pair_mono (S:=T.same) (R:=F.same (Test.exactly (innerRegion U).action) R)
    (fun x y => (he x y).mpr) h

include hu in
lemma drop_eq (A : Action M) {z : (both D.gapped.model M).A} :
    z ∈ ((D.gapped.limit (Test.blind (slotAction E))).product (Test.exactly A)).ker n ↔
    z ∈ (both D.gapped.model M).grade n ∧
      (factor D.outer.model M).second.linear ((D.product hu M).second.linear z) = 0 := by
  let f := (factor D.outer.model M).second.comp (D.product hu M).second
  rw [← Map.comp_linear]
  exact pairs_iff f (fun _ _ => ⟨fun e => e.2,fun e => ⟨True.intro,e⟩⟩)

end HaefligerThurston.FiniteSlot.Exterior
