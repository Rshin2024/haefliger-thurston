import DiagramSource
import DiagramBounded

/-! The augmentation survives the change to plots, including the
degree-zero generator of the actual adjacent-time comparison. -/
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

lemma Step.zero_basis (d : Step Q seed m u v) :
    d.link.F.row v.payload.mark.at0 = u.payload.mark.base := by
  obtain ⟨ok,p,y,rfl⟩ := d
  exact compare_zero (Mix.contraction (Age.active Q.n ok Q.budget.radius)) _ u.payload.mark.low0

def root (f : Frame ι) := liftMark (Torus.style ι) f.mark

lemma fixes_zero (R : Trace Q J) (q : Row J) :
    (liftMap (Torus.style ι) (next (R.path q.1) q.2).F).row (root (R.frame (succ q))).at0 =
      (root (R.frame q)).base :=
  base_map _ _ _ _ (step _ _).zero_basis

lemma frequency_rank (R : Trace Q J) (q : Row J) (i : (R.frame q).index) :
    ((R.frame q).axes i).card ≤ (R.frame q).h i :=
  ((R.path _).live _).rank _

lemma retained_zero (R : Trace Q J) (q : Row J) (L : Set (Space ι)) :
    (root (R.frame q)).at0 ∈ labels (R.frame q) L := by
  refine ⟨((R.path q.1).live q.2).root,?_⟩
  have e := frequency_rank R q (root (R.frame q)).at0
  rw [show (R.frame q).h (root (R.frame q)).at0 = 0 from (root _).low0] at e
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)]
  exact fun _ a => False.elim (Finset.notMem_empty _ a)

end HaefligerThurston.Diagram
