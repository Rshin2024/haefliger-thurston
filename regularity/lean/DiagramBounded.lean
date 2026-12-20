import DiagramPackets

/-! Bounded diagram on a pair of adjacent retained levels. -/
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

def bound (R : Trace Q J) (q : Row J) :=
  max (R.frame q).width (R.frame (succ q)).width

lemma local_bound (R : Trace Q J) (q : Row J) :
    (R.frame q).localWidth ≤ bound R q ∧ (R.frame (succ q)).localWidth ≤ bound R q :=
  ⟨((R.path q.1).live q.2).taller.trans (le_max_left _ _),
    ((R.path q.1).live (q.2+1)).taller.trans (le_max_right _ _)⟩

section
variable (c : Control (Torus.style ι) C)
    (a : Accept R q L C) (b : Accept R (succ q) L C)
    (x : Accept R q ∅ C) (y : Accept R (succ q) ∅ C)

include a in
theorem controlled_row {i : (R.frame q).index} (hi : i ∈ labels (R.frame q) L) :
    c.result (labels (R.frame q) L) (bound R q) Q.p
      ((liftModule (Torus.style ι) (R.frame q).X).row i) :=
  c.result_row (measured a (local_bound R q).1) _ hi

include a b in
theorem controlled_arrow {i : (R.frame (succ q)).index} (hi : i ∈ labels (R.frame (succ q)) L) :
    c.result (labels (R.frame q) L) (bound R q) Q.p
      ((liftMap (Torus.style ι) (next (R.path q.1) q.2).F).row i) :=
  c.result_arrow (measured b (local_bound R q).2) (measured a (local_bound R q).1)
    (arrow_seen a (local_bound R q).2) _ hi

include x in
theorem controlled_cycle :
    c.result (labels (R.frame q) ∅) (bound R q) Q.p
      (liftZ (Torus.style ι) (R.frame q).X Q.d (R.frame q).chain) :=
  c.result_cycle (measured x (local_bound R q).1) Q.below.le (cycle_data x (le_max_left _ _))

include x y in
theorem controlled_link :
    c.result (labels (R.frame q) ∅) (bound R q) Q.p
      (liftB (Torus.style ι) (next (R.path q.1) q.2).F Q.d (R.frame (succ q)).chain
        (R.frame q).chain (next (R.path q.1) q.2).b) :=
  c.result_link (measured y (local_bound R q).2) (measured x (local_bound R q).1)
    Q.below.le (arrow_seen x (local_bound R q).2) (cycle_data y (le_max_right _ _))
    (cycle_data x (le_max_left _ _)) (link_data x (le_max_right _ _))

end
end HaefligerThurston.Diagram
