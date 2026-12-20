import FullSlotCompactLift

/-!
# Enlarging a compact support system on the full array

If individual compact slots are unrestricted in both systems,
the compact comparison on tails lifts by subtracting a finite sum
of singleton compact classes. Each singleton projection carries
the larger support system into the smaller one.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite B] {n p : ℕ} {D : Full I E B J A}
  {T S : Test A} {z : D.model.A}

lemma finite_active (low : Basis.AcyclicBelow (ordinary E).complex n)
    (hz : z ∈ (D.restrict S).source.C.cycles n) (e : D.project.linear z = 0) :
    ∃ u ∈ (D.restrict T).source.C.cycles n, z-u ∈ (D.restrict S).source.C.bounds n := by
  obtain ⟨s,hs⟩ := D.kernel_scalar hz.1.1 e
  have k := D.finite_partition S low hz s
  rw [hs,sub_zero] at k
  exact ⟨_,AddSubgroup.sum_mem _ (fun i _ => (D.keepCompact S T {i}).onCycles _ hz),k⟩

lemma finite_active_bound (low : Basis.AcyclicBelow (ordinary E).complex n)
    (hz : z ∈ (D.restrict T).source.C.cycles n) (e : D.project.linear z = 0)
    (h : z ∈ (D.restrict S).source.C.bounds n) :
    z ∈ (D.restrict T).source.C.bounds n := by
  obtain ⟨s,hs⟩ := D.kernel_scalar hz.1.1 e
  have k := D.finite_partition T low hz s
  rw [hs,sub_zero] at k
  have g : (∑ i ∈ s, (D.keep {i}).linear z) ∈ (D.restrict T).source.C.bounds n :=
    AddSubgroup.sum_mem _ (fun i _ => (D.keepCompact S T {i}).onBounds _ h)
  exact (sub_add_cancel z _).symm ▸ AddSubgroup.add_mem _ k g

lemma enlargement_onto (low : Basis.AcyclicBelow (ordinary E).complex p)
    (e : Subtest T S) (g : Subtest S D.tail.compact) (hc : Computes T.source S.source p)
    (hn : n ≤ p) (hz : z ∈ (D.restrict S).source.C.cycles n) :
    ∃ x ∈ (D.restrict T).source.C.cycles n, x-z ∈ (D.restrict S).source.C.bounds n := by
  let X := (D.restrict T).source.C
  let Y := (D.restrict S).source.C
  have f := D.restrict_mono e
  obtain ⟨a,ha,b,hb,eb⟩ := hc.onto hn ((D.compactProject S).onCycles n hz)
  have et : Subtest T D.tail.compact := fun x h => g x (e x h)
  obtain ⟨x,hx,rfl⟩ := D.compact_cycle_lift et ha
  obtain ⟨v,hv,rfl⟩ := D.compact_lift g hb
  change M.d (D.project.linear v) = D.project.linear x - D.project.linear z at eb
  have hy : D.model.d v ∈ Y.bounds n := ⟨_,hv,rfl⟩
  have hr : x-z-D.model.d v ∈ Y.cycles n :=
    (Y.cycles n).sub_mem ((Y.cycles n).sub_mem ((into f).onCycles _ hx) hz) (Y.bounds_le _ hy)
  have er : D.project.linear (x-z-D.model.d v) = 0 := by
    rw [map_sub,map_sub,← D.project.commute,eb,sub_self]
  obtain ⟨u,hu,eu⟩ := finite_active (T:=T) (fun i a b => low i a (b.trans_le hn)) hr er
  refine ⟨x-u,(X.cycles n).sub_mem hx hu,?_⟩
  rw [show x-u-z = x-z-D.model.d v-u+D.model.d v by abel]
  exact (Y.bounds n).add_mem eu hy

lemma enlargement_injective (low : Basis.AcyclicBelow (ordinary E).complex p)
    (e : Subtest T S) (g : Subtest S D.tail.compact) (hc : Computes T.source S.source p)
    (hn : n ≤ p) (hz : z ∈ (D.restrict T).source.C.cycles n)
    (hb : z ∈ (D.restrict S).source.C.bounds n) :
    z ∈ (D.restrict T).source.C.bounds n := by
  let X := (D.restrict T).source.C
  let Y := (D.restrict S).source.C
  obtain ⟨a,ha,ea⟩ := hc.inject hn ((D.compactProject T).onCycles _ hz)
    ((D.compactProject S).onBounds _ hb)
  have et : Subtest T D.tail.compact := fun x h => g x (e x h)
  obtain ⟨x,hx,rfl⟩ := D.compact_lift et ha
  change M.d (D.project.linear x) = D.project.linear z at ea
  have hxb : D.model.d x ∈ X.bounds n := ⟨_,hx,rfl⟩
  have hr := (X.cycles n).sub_mem hz (X.bounds_le _ hxb)
  have ha : z-D.model.d x ∈ Y.bounds n :=
    (Y.bounds n).sub_mem hb ((into (D.restrict_mono e)).onBounds _ hxb)
  have er : D.project.linear (z-D.model.d x) = 0 := by rw [map_sub,← D.project.commute,ea,sub_self]
  have k := finite_active_bound (fun i a b => low i a (b.trans_le hn)) hr er ha
  exact (sub_add_cancel z _).symm ▸ (X.bounds n).add_mem k hxb

theorem enlargement (low : Basis.AcyclicBelow (ordinary E).complex p)
    (e : Subtest T S) (g : Subtest S D.tail.compact) (hc : Computes T.source S.source p) :
    Computes (D.restrict T).source (D.restrict S).source p := by
  let f := D.restrict_mono e
  exact ⟨f,fun n hn =>
    ⟨((into f).map_injective_iff n).mpr (fun _ hz hb => enlargement_injective low e g hc hn hz hb),
      ((into f).map_surjective_iff n).mpr (fun _ hz => enlargement_onto low e g hc hn hz)⟩⟩

end HaefligerThurston.FiniteSlot.Full
