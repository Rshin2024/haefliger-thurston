import PathsIncoming

/-! Re-indexing the locally finite boundary. Every nonzero arriving
event starts at exactly one occupied key in the permitted window. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def copies : (B.Station → Bundle ι) →+ (B.Event → Bundle ι) where
  toFun f e := f (B.src e)
  map_zero' := rfl
  map_add' _ _ := rfl

def eventMap := (B.leg.gather Set.univ).comp B.copies

lemma eventMap_apply (f : B.Station → Bundle ι) (d : B.Station) :
    B.eventMap f d = ∑ e ∈ B.incoming d, B.fire e (f (B.src e)) := rfl

lemma from_used (i : I) (u : ↥(B.run i).carrier) (r : ℕ) (q : (B.run i).Key)
    (h : q ∈ (B.run i).lift.used r) :
    (∑ e ∈ B.incoming ⟨i,u⟩, if B.name (B.src e)=⟨i,q⟩ then
      B.fire e (B.value (B.src e)) else 0) =
    (B.run i).transition q u.val ((B.run i).lift.value r q) := by
  refine (B.from_key i ⟨q,((B.run i).active_of_mem h).inside⟩ u B.value).trans ?_
  change (B.run i).transition q u.val ((B.run i).value q) = _
  rw [Run.value,(B.run i).layer_stage (q:=q) (i:=r) h]

lemma count_key (i : I) (u : ↥(B.run i).carrier) (q : ↥(B.run i).carrier)
    (hv : (B.run i).value q.val ≠ 0)
    (a : Near Q.d ((B.run i).level q.val) ((B.run i).level u.val)) (z : Bundle ι) :
    (∑ r ∈ Pos.window (Run.reach Q.d) ((B.run i).level u.val),
      ∑ w ∈ (B.run i).lift.used r, if B.name ⟨i,q⟩=⟨i,w⟩ then z else 0) = z := by
  rw [Finset.sum_eq_single_of_mem ((B.run i).level q.val)
    (Pos.in_window.mpr (a.symm.widen (by unfold Run.reach;omega)))]
  · rw [Finset.sum_eq_single_of_mem q.val (((B.run i).lift.used_iff _ _).mpr hv)]
    · exact ite_eq_left rfl
    intro w _ h
    apply ite_eq_right
    intro e
    exact h (eq_of_heq (Sigma.mk.inj e).2).symm
  intro r _ ne
  apply Finset.sum_eq_zero
  intro w h
  apply ite_eq_right
  intro e
  have v : q.val=w := eq_of_heq (Sigma.mk.inj e).2
  exact ne (by rw [v];exact ((B.run i).layer_stage (i:=r) (q:=w) h).symm)

lemma count_event (i : I) (u : ↥(B.run i).carrier) (e : B.Event)
    (h : e ∈ B.incoming ⟨i,u⟩) :
    (∑ r ∈ Pos.window (Run.reach Q.d) ((B.run i).level u.val),
      ∑ w ∈ (B.run i).lift.used r, if B.name (B.src e)=⟨i,w⟩ then
        B.fire e (B.value (B.src e)) else 0) =
      B.fire e (B.value (B.src e)) := by
  by_cases v : B.value (B.src e)=0
  · simp [v]
  have a := B.near e
  have d := B.mem_incoming.mp h
  rw [d] at a
  obtain ⟨⟨j,q⟩,c⟩ := e
  have p : j=i := congrArg Sigma.fst d
  subst j
  exact B.count_key i u q v a _

theorem incoming_transition (i : I) (u : ↥(B.run i).carrier) :
    B.eventMap B.value ⟨i,u⟩ =
      ∑ r ∈ Pos.window (Run.reach Q.d) ((B.run i).level u.val),
        ∑ q ∈ (B.run i).lift.used r, (B.run i).transition q u.val ((B.run i).lift.value r q) := by
  rw [B.eventMap_apply]
  symm
  have e := B.count_event i u
  refine Eq.trans ?_ (Finset.sum_congr rfl e)
  rw [Finset.sum_comm (s:=(B.incoming ⟨i,u⟩))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm (s:=(B.incoming ⟨i,u⟩))]
  exact Finset.sum_congr rfl (fun q h => (B.from_used i u r q h).symm)

end HaefligerThurston.Paths.Batch
