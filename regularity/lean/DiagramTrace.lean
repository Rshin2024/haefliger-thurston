import DiagramDataCost
import DiagramRun
import FourierTraceRecords

/-! Finite tests on the actual retained terms of each tower stage.
The restrictions are simultaneous in arbitrary translation sets. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Fourier Fourier.Tower Fourier.Tower.Round
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Bridge Wall.Tuples.Tensor Smooth
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
    {t : Bootstrap.Parameters} {Q : Plan ι t} {seed : Bootstrap.Seed t (Frame ι)}
    {u v : Bootstrap.Stage (Frame ι)}

variable {q : Row J} {R : Trace Q J} {C : Wall.Tuples.Cluster (Actual ι)}
    {M : ℕ} {L : Set (Space ι)}


def labels (f : Frame ι) (L : Set (Space ι)) :=
  {i | i ∈ f.kept ∧ Center.Supports L (f.axes i)}

def Accept (R : Trace Q J) (q : Row J) (L : Set (Space ι))
    (C : Wall.Tuples.Cluster (Actual ι)) :=
  ∀ W, (∀ x ∈ W, ∀ y ∈ W, R.Good q x y) → (∀ x ∈ W, x ∈ Scope.group L) →
    ∃ V, C.good 0 V ∧ W ⊆ V

lemma row_seen (a : Accept R q L C) {i : (R.frame q).index}
    (hi : i ∈ labels (R.frame q) L) :
    Occurs C (labels (R.frame q) L) ((R.frame q).X.row i) := by
  intro t ht
  have c := (R.path q.1).live q.2
  have h := full_mem (c.symmetry L i hi.2) ht
  obtain ⟨V,e,p⟩ := a {x | x ∈ t.2.val} ((R.valid_row hi.1) t ht) h.2
  exact ⟨⟨c.data.closed _ hi.1 t ht,h.1⟩,V,e,fun _ u => p u⟩

lemma measured (a : Accept R q L C) (e : (R.frame q).localWidth ≤ M) :
    Measured C (labels (R.frame q) L) Q.p M (R.frame q).X where
  bounded i hi := ((R.path q.1).live q.2).data.low i hi.1 |>.le
  tagged _ hi := row_seen a hi
  width i hi := (((R.path q.1).live q.2).data.width i hi.1).enlarge e

omit [DecidableEq ι] [Nonempty ι] in
lemma labels_empty (f : Frame ι) : labels f ∅ = ↑f.kept := by
  ext i
  exact ⟨fun t => t.1,fun e => ⟨e,Center.Supports.empty _⟩⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma scope_empty (x : Actual ι) : x ∈ Scope.group (∅ : Set (Space ι)) := by
  have h : ∃ y, (torus ι).ρ y = x := by
    obtain ⟨y,e⟩ := x.property
    exact ⟨y,Subtype.ext e⟩
  obtain ⟨y,e⟩ := h
  exact ⟨y,e,fun _ h => False.elim h⟩

end HaefligerThurston.Diagram
