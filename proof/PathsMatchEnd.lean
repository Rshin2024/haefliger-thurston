import PathsBalance

/-! The source clipping used in the last horizontal reduction.
Balance of all visible contributions follows from finite additivity.
A marked subfamily can be discarded in the value group. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)
open Assembly

lemma pattern_height (d : B.Station) : (B.pattern d).height.val=B.height d := rfl

lemma pattern_flags (d : B.Station) : (B.pattern d).flags={k | k∈B.flags d} := rfl

lemma flags_empty (d : B.Station) : (B.pattern d).flags=∅ ↔ B.flags d=[] := by
  rw [B.pattern_flags]
  constructor
  · intro h
    by_contra e
    exact (show (B.flags d).head e∈(∅:Set ι) by rw [←h];exact List.head_mem e).elim
  intro e;rw [e];ext;simp

variable (j : Color ι Q.d m)
lemma source_pattern (u : B.Lane j) : B.pattern (B.fromLane j u)=j.2.2.1 :=
  congrArg Prod.fst (B.uniform j u)
lemma target_pattern (u : B.Lane j) : B.pattern (B.toLane j u)=j.2.2.2.1 :=
  congrArg (fun v : Descriptor ι Q.d => v.2.1) (B.uniform j u)
lemma source_height (u : B.Lane j) : B.height (B.fromLane j u)=j.2.2.1.height.val :=
  (B.startScreen j).height u |>.symm
lemma target_height (u : B.Lane j) : B.height (B.toLane j u)=j.2.2.2.1.height.val :=
  (B.finishScreen j).height u |>.symm

def heightSet (h : ℕ) := {d : B.Station | B.height d=h}

def markedEdges := {d : B.Station | B.height d=1 ∧ B.flags d≠[]}

theorem full_cancellation [Fintype (Color ι Q.d m)] {G : Type} [AddCommGroup G]
    (M : AdditiveFamily B.Station G) (z : ∀ S ⊆ B.markedEdges, M.value S=0) :
    (∑ j, signed j • M.value (B.heightSet 1 ∩ Set.range (B.fromLane j)))=0 := by
  refine Eq.trans ?_ (B.matching_cancellation M (S:=B.clearEdges) Set.Subset.rfl)
  apply Finset.sum_congr rfl
  intro j _
  let u := Set.range (B.fromLane j)
  have d : Disjoint (B.clearEdges ∩ u) (B.markedEdges ∩ u) :=
    Set.disjoint_left.mpr (fun _ h g => g.1.2 h.1.2)
  have eq : B.heightSet 1 ∩ u = (B.clearEdges ∩ u) ∪ (B.markedEdges ∩ u) := by
    ext d
    simp only [heightSet,clearEdges,markedEdges,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [eq,M.add _ _ d,z _ Set.inter_subset_left,add_zero]

end HaefligerThurston.Paths.Batch
