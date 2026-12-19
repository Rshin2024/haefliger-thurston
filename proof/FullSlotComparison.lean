import FullSlotSourceLift

/-!
# Compact-to-relative comparison on the full array

The actual inclusion of compact plots induces the isomorphism. Tail
representatives are lifted and corrected by finite differences, for
both surjectivity and injectivity.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite B] [Finite J] {D : Full I E B J A} {n p : ℕ}
  {z : Col W D.model}

section
variable [Finite W]

lemma compare_onto (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (hc : Computes D.tail.compact.source D.tail.compact.target p) (hn : n ≤ p)
    (hz : z ∈ (tensor W D.tests.compact.target).C.cycles n) :
    ∃ x ∈ (tensor W D.tests.compact.source).C.cycles n,
      x-z ∈ (tensor W D.tests.compact.target).C.bounds n := by
  let X := (tensor W D.tests.compact.source).C
  let Y := (tensor W D.tests.compact.target).C
  have e := tensor_included W D.tests.compact.included
  obtain ⟨a,ha,b,hb,eb⟩ := (hc.columns W).onto hn ((D.targetProject W).onCycles _ hz)
  obtain ⟨x,hx,rfl⟩ := D.source_lift_cycle ha
  obtain ⟨v,hv,rfl⟩ := D.target_lift hb
  change M.d.comp (D.project.linear.comp v) = D.project.linear.comp x - D.project.linear.comp z at eb
  have hvb : D.model.d.comp v ∈ Y.bounds n := ⟨_,hv,rfl⟩
  have hr : x-z-D.model.d.comp v ∈ Y.cycles n := (Y.cycles n).sub_mem
    ((Y.cycles n).sub_mem ((into e).onCycles _ hx) hz) (Y.bounds_le _ hvb)
  have er : D.project.linear.comp (x-z-D.model.d.comp v) = 0 := by
    rw [AddMonoidHom.comp_sub,AddMonoidHom.comp_sub,← D.project_d,eb,sub_self]
  obtain ⟨u,hu,eu⟩ := finite_onto low tail hn hr er
  refine ⟨x-u,(X.cycles n).sub_mem hx hu,?_⟩
  rw [show x-u-z = D.model.d.comp v - (u-(x-z-D.model.d.comp v)) by abel]
  exact (Y.bounds n).sub_mem hvb eu

lemma compare_injective (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (hc : Computes D.tail.compact.source D.tail.compact.target p) (hn : n ≤ p)
    (hz : z ∈ (tensor W D.tests.compact.source).C.cycles n)
    (hb : z ∈ (tensor W D.tests.compact.target).C.bounds n) :
    z ∈ (tensor W D.tests.compact.source).C.bounds n := by
  let X := (tensor W D.tests.compact.source).C
  let Y := (tensor W D.tests.compact.target).C
  have e := tensor_included W D.tests.compact.included
  obtain ⟨a,ha,ea⟩ := (hc.columns W).inject hn ((D.sourceProject W).onCycles _ hz)
    ((D.targetProject W).onBounds _ hb)
  obtain ⟨x,hx,rfl⟩ := D.source_lift ha
  change M.d.comp (D.project.linear.comp x) = D.project.linear.comp z at ea
  have hxb : D.model.d.comp x ∈ X.bounds n := ⟨_,hx,rfl⟩
  have hr := (X.cycles n).sub_mem hz (X.bounds_le _ hxb)
  have ha : z-D.model.d.comp x ∈ Y.bounds n := (Y.bounds n).sub_mem hb ((into e).onBounds _ hxb)
  have er : D.project.linear.comp (z-D.model.d.comp x) = 0 := by
    rw [AddMonoidHom.comp_sub,← D.project_d,ea,sub_self]
  have k := finite_injective low tail hn hr ha er
  exact (sub_add_cancel z _).symm ▸ (X.bounds n).add_mem k hxb

theorem comparison_columns (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (hc : Computes D.tail.compact.source D.tail.compact.target p) :
    Computes (tensor W D.tests.compact.source) (tensor W D.tests.compact.target) p := by
  let e := tensor_included W D.tests.compact.included
  exact ⟨e,fun n hn =>
    ⟨((into e).map_injective_iff n).mpr (fun _ hz hb => compare_injective low tail hc hn hz hb),
      ((into e).map_surjective_iff n).mpr (fun _ hz => compare_onto low tail hc hn hz)⟩⟩

end

theorem comparison (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (hc : Computes D.tail.compact.source D.tail.compact.target p) :
    Computes D.tests.compact.source D.tests.compact.target p :=
  (comparison_columns (W:=Unit) low tail hc).scalar D.tests.compact.included

theorem inclusion (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (hc : Computes D.tail.compact.source D.tail.compact.target p) (hn : n ≤ p) :
    Function.Bijective ((into D.tests.compact.included).map n) :=
  (comparison low tail hc).compare _ hn

end HaefligerThurston.FiniteSlot.Full
