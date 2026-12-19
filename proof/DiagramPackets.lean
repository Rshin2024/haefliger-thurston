import DiagramRetention

/-! All degree and count tests for the exact chain and link in the run. -/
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

variable {d : ℕ}

lemma Accept.pack_data {x : Col I (Actual ι)} {S : Set I} {h : I → ℕ}
    (a : Accept R q ∅ C) (b : R.Valid q x)
    (u : Terms (Plain S h d n) m x) (e : m ≤ M) : Data C S h M n x := by
  refine ⟨?_,?_,u.mem _ (fun _ t => Literal.deg t)⟩
  · intro t ht
    exact ⟨(term_at (literal_pure _ _ _ _ _) u ht).read.1, a.read b t ht
      (fun _ _ => scope_empty _)⟩
  · exact (u.relax (literal_pure _ _ _ _ _)).enlarge e

lemma cycle_data (a : Accept R q ∅ C) (e : (R.frame q).width ≤ M) :
    Data C (labels (R.frame q) ∅) (R.frame q).h M Q.d (R.frame q).chain := by
  rw [labels_empty]
  exact a.pack_data (R.valid_chain q) ((R.path q.1).live q.2).terms e

lemma Step.link_b (d : Step Q seed m u v) : d.link.b = d.output.link := by
  obtain ⟨a,b,c,rfl⟩ := d
  rfl

lemma Step.link_width (d : Step Q seed m u v) : d.input.length ≤ v.payload.width := by
  obtain ⟨a,b,c,rfl⟩ := d
  exact c.finished.length

lemma link_data (a : Accept R q ∅ C) (e : (R.frame (succ q)).width ≤ M) :
    Data C (labels (R.frame q) ∅) (R.frame q).h M (Q.d+1) (next (R.path q.1) q.2).b := by
  rw [labels_empty,next,Step.link_b]
  exact a.pack_data (R.valid_bridge q) ((R.path q.1).step q.2).finished.pair.link.shape
    ((step _ _).link_width.trans e)

end HaefligerThurston.Diagram
