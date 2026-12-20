import FourierTraceEdges
/-!
# Uniform tests on every actual comparison row and on its link
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {a : Bootstrap.Seed t (Round.Frame ι)} {i j r : ℕ} {g : Lifts ι}

namespace Trace
variable {Q : Round.Plan ι t} {q : Row J} (u : Trace Q J)


def previous (q : Row J)
    (i : Q.index (u.seed q.1) q.2 ((u.path q.1).stage q.2)) :=
  let R := u.path q.1
  (Q.rows (((u.seed q.1).sameAt R.stage R.start q.2).ready (R.ready q.2))).compare
    (node (Actual ι) i)

lemma valid_bridge (q : Row J) : u.Valid q (u.bridge q) :=
  u.valid ((u.path q.1).step q.2).finished.pair.link.bounds.lifts
    (fun _ h => u.letter (u.link q (Or.inl h))) (fun _ h => u.link q (Or.inr h))

theorem valid_comparison (q : Row J)
    (i : Q.index (u.seed q.1) q.2 ((u.path q.1).stage q.2))
    (hi : i∈((u.path q.1).step q.2).kept) : u.Valid q (u.previous q i) := by
  let R := u.path q.1
  let y := R.step q.2
  have h := y.finished.compared.measured i hi
  have g := y.finished.compared.paid i hi
  have c := R.live q.2
  have e := y.finished.retained.data.low i hi
  have he : ∀ j, y.next.grades.val i j ≤ Q.p := fun j => (y.next.grades.le i j).trans e.le
  have a := Age.covers (u.previous q i) g he (Round.Plan.Product.next_prior c y)
    (Mix.threshold_pos _ _) (Round.threshold _ _) (u.start _).budget
  have ht : y.next.history = (u.frame (succ q)).history :=
    congrArg (fun z => z.payload.history) (R.step_eq q.2)
  apply u.valid h.lifts
  · intro f hf
    obtain ⟨w,hw,rfl⟩ := a _ hf
    refine ⟨w,⟨hw.limit,?_⟩,rfl⟩
    intro z hz
    have hh : z.2∈y.next.history z.1 := hw.source z hz
    rw [ht] at hh
    exact u.born_next hh
  · intro f hf
    exact ⟨h.low _ hf,fun r hr =>
      (h.high _ hf _ hr).trans_eq (((u.seed q.1).sameAt R.stage R.start q.2).upper r).symm⟩

end Trace

end HaefligerThurston.Fourier.Tower
