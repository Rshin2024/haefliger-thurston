import FullSlotSingle

/-!
# Comparison on all finite differences

Clearing a slot acts on each complex, on cycles and on boundaries.
Telescoping therefore works on the intersection of compact cycles
with the ambient boundaries as well.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n p : ℕ}
  {D : Full I E B J A} {z : Col W D.model}

lemma clear_source_cycle (s : Finset I) (hz : z ∈ (tensor W D.tests.compact.source).C.cycles n) :
    (D.clear s).linear.comp z ∈ (tensor W D.tests.compact.source).C.cycles n := by
  refine ⟨clear_source s hz.1,?_⟩
  change D.model.d.comp _ = 0
  rw [D.clear_comp_d,show D.model.d.comp z = 0 from hz.2,AddMonoidHom.comp_zero]

lemma clear_target_cycle (s : Finset I) (hz : z ∈ (tensor W D.tests.compact.target).C.cycles n) :
    (D.clear s).linear.comp z ∈ (tensor W D.tests.compact.target).C.cycles n := by
  refine ⟨clear_target s hz.1,?_⟩
  change D.model.d.comp _ = 0
  rw [D.clear_comp_d,show D.model.d.comp z = 0 from hz.2,AddMonoidHom.comp_zero]

lemma clear_target_bound (s : Finset I) (hz : z ∈ (tensor W D.tests.compact.target).C.bounds n) :
    (D.clear s).linear.comp z ∈ (tensor W D.tests.compact.target).C.bounds n := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨_,clear_target s hv,D.clear_comp_d s v⟩

variable [FiniteDimensional ℝ E] [Finite W] [Finite B] [Finite J]

theorem finite_onto (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ k, 0 < k → k < p → D.tail.Fills k)
    (hn : n ≤ p) (hz : z ∈ (tensor W D.tests.compact.target).C.cycles n)
    (he : D.project.linear.comp z = 0) :
    ∃ x ∈ (tensor W D.tests.compact.source).C.cycles n,
      x-z ∈ (tensor W D.tests.compact.target).C.bounds n := by
  let X := (tensor W D.tests.compact.source).C
  let Y := (tensor W D.tests.compact.target).C
  obtain ⟨s,hs⟩ := D.kernel (fun w => D.tests.compact.ker_grade (hz.1 w)) he
  have v : z ∈ X.cycles n ⊔ Y.bounds n := by
    apply telescope (S:=Y.cycles n) (fun t _ => clear_target_cycle t) _ hz hs
    intro i x hx e
    obtain ⟨u,hu,hb⟩ := single_onto low tail hn hx i e
    exact AddSubgroup.mem_sup.mpr ⟨u,hu,-(u-x),(Y.bounds _).neg_mem hb,by abel⟩
  obtain ⟨u,hu,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp v
  exact ⟨u,hu,by rw [sub_add_cancel_left];exact (Y.bounds _).neg_mem hy⟩

theorem finite_injective (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ k, 0 < k → k < p → D.tail.Fills k)
    (hn : n ≤ p) (hz : z ∈ (tensor W D.tests.compact.source).C.cycles n)
    (hb : z ∈ (tensor W D.tests.compact.target).C.bounds n)
    (he : D.project.linear.comp z = 0) : z ∈ (tensor W D.tests.compact.source).C.bounds n := by
  let X := (tensor W D.tests.compact.source).C
  let Y := (tensor W D.tests.compact.target).C
  obtain ⟨s,hs⟩ := D.kernel (fun w => (hz.1 w).1) he
  apply telescope (S:=X.cycles n ⊓ Y.bounds n) _ _ ⟨hz,hb⟩ hs
  · exact fun t _ h => ⟨clear_source_cycle t h.1,clear_target_bound t h.2⟩
  exact fun i _ h e => single_injective low tail hn h.1 h.2 i e

end HaefligerThurston.FiniteSlot.Full
