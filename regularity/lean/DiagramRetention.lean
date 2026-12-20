import DiagramTrace

/-! Retention and symmetry of the specific comparison used in the
lift. The time orientation is the reversed one in TupleLink.rev. -/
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


def CanSee (C : Wall.Tuples.Cluster (Actual ι)) (L : Set (Space ι)) (x : Col I (Actual ι)) :=
  ∀ t ∈ (pack x).support, (∀ g ∈ t.2.val, g ∈ Scope.group L) →
    ∃ V, C.good 0 V ∧ ∀ g ∈ t.2.val, g ∈ V

lemma Accept.read {x : Col I (Actual ι)} (a : Accept R q L C)
    (b : R.Valid q x) : CanSee C L x := by
  intro t ht u
  obtain ⟨V,v,w⟩ := a {g | g ∈ t.2.val} (b t ht) u
  exact ⟨V,v,fun _ e => w e⟩

lemma Step.seen (d : Step Q seed m u v) (e : Q.live seed m u)
    (h : ∀ i ∈ d.output.kept, CanSee C L ((Q.rows d.ok).compare (node (Actual ι) i)))
    (w : v.payload.localWidth ≤ M) :
    Seen C (labels v.payload L) (labels u.payload L) M d.link.F := by
  obtain ⟨ok,p,y,rfl⟩ := d
  have f := y.finished.compared
  have g (i) (hi : i ∈ labels y.stage.payload L) :
      (comparison (Q.rows ok)).row i = (Q.rows ok).compare (node (Actual ι) i) := by
    have _ := hi
    rfl
  change Seen C (labels y.stage.payload L) (labels u.payload L) M (comparison (Q.rows ok))
  constructor
  · intro i hi
    rw [g i hi]
    have k := Scope.inherit_rows (Age.active Q.n ok Q.budget.radius) (e.symmetry L) i
      ((Scope.supports_union _ _ _ _ _).mp hi.2)
    have u : CanSee C L ((Q.rows ok).compare (node (Actual ι) i)) := h i hi.1
    intro r hr
    have b := full_mem k.1 hr
    exact ⟨⟨f.labels i hi.1 _ hr,b.1⟩,u r hr b.2⟩
  · intro i hi
    rw [g i hi]
    exact (f.width i hi.1).enlarge w

lemma arrow_seen (a : Accept R q L C) (w : (R.frame (succ q)).localWidth ≤ M) :
    Seen C (labels (R.frame (succ q)) L) (labels (R.frame q) L) M (next (R.path q.1) q.2).F :=
  (step _ _).seen ((R.path _).live _) (fun _ hi => a.read (R.valid_comparison q _ hi)) w

end HaefligerThurston.Diagram
