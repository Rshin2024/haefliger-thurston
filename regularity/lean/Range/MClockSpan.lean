import Range.MClockAW
import Range.MStair

/-!
# A bound on the number of independently moving blocks

Each shuffle preserves the condition of at most one change among the
processed clocks at each edge. Once every clock has been treated, the
projector annihilates the resulting chain if there are too many blocks.
-/

noncomputable section
namespace HTRange.Clocks
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteOrderTools.Refinement Model

variable {B : Type} {L : Model} {p : ℕ} (R : Clocks L B)

/-- Span of the retimings with the edge condition on the clocks in S. -/
def processed (S : Finset B) (p : ℕ) : AddSubgroup L.A :=
  AddSubgroup.closure {z | ∃ (x : L.obj p) (a : Fin (p+1) → Fin (p+1))
    (b : B → Fin (p+1) → Fin (p+1)), OneClock S b ∧ z = red (R.act x a b)}

lemma start : L.grade p ≤ R.processed ∅ p := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  refine AddSubgroup.subset_closure ⟨x,id,(fun _ => id),OneClock.empty _,?_⟩
  rw [R.diag,L.identity]

lemma extend_step [DecidableEq B] {S : Finset B} (i : B) {z : L.A}
    (hz : z ∈ R.processed S p) : R.D i z ∈ R.processed (insert i S) p := by
  apply map_of_span _ hz
  rintro _ ⟨x,a,b,hb,rfl⟩
  rw [R.D_red,paired]
  apply divide_span
  intro v hv
  refine AddSubgroup.subset_closure ⟨x, a ∘ (fun t => (v t).2), _, hb.step i hv, ?_⟩
  rw [split, R.comp]
  rfl

/-- Retiming every block in S produces a homologous cycle in the span. -/
theorem process (S : Finset B) {z : L.A} (hz : z ∈ L.complex.cycles p) :
    ∃ w ∈ L.complex.cycles p, w ∈ R.processed S p ∧ z - w ∈ L.complex.bounds p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨z,hz,R.start hz.1,by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
  | @insert i S _ ih =>
    obtain ⟨w,hw,hS,he⟩ := ih
    refine ⟨R.D i w, R.step_cycle i hw, R.extend_step i hS, ?_⟩
    have h := (L.complex.bounds p).add_mem he (R.step_bounds i hw)
    rwa [sub_add_sub_cancel] at h

/-- On a large set of processed clocks, each generator has an idle block. -/
theorem annihilate (S : Finset B) (hc : p < S.card) (P : L.A →+ L.A)
    (kill : ∀ (x : L.obj p) (a : Fin (p+1) → Fin (p+1))
      (b : B → Fin (p+1) → Fin (p+1)) (i : B),
      (∀ t, b i t = b i 0) → P (red (R.act x a b)) = 0)
    {w : L.A} (hw : w ∈ R.processed S p) : P w = 0 := by
  rw [← AddSubgroup.mem_bot]
  apply map_of_span _ hw
  rintro _ ⟨x,a,b,hb,rfl⟩
  obtain ⟨i,_,c,hi⟩ := hb.constant hc
  rw [AddSubgroup.mem_bot]
  exact kill x a b i (fun t => by rw [hi])

end HTRange.Clocks
