import FourierTraceFamily
/-!
# Absolute and ratio estimates for the comparison and the comparison link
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


def bridge (q : Row J) :=
  ((u.path q.1).step q.2).link

lemma link (q : Row J) : Age.entries (u.bridge q) ∪ Age.ratios (u.bridge q) ⊆ u.limits q := by
  let v := u.path q.1
  have h := (v.step q.2).finished.pair.link
  intro g hg
  exact ⟨hg.elim (h.low g) (h.bounds.low g),fun r hr =>
    (h.high g hg r hr).trans_eq (((u.seed q.1).sameAt v.stage v.start q.2).upper r).symm⟩

lemma differential {a : (u.frame q).index} (ha : a∈(u.frame q).kept) :
    (∀ g∈Age.entries ((u.frame q).X.row a), u.Born q g) ∧
    Age.ratios ((u.frame q).X.row a) ⊆ u.limits q :=
  ⟨fun _ h => u.actor ⟨a,ha,h⟩,fun _ h => u.small_ok _ (Or.inl ⟨a,ha,h⟩)⟩

lemma chain (q : Row J) :
    Age.entries (u.frame q).chain ∪ Age.ratios (u.frame q).chain ⊆ u.limits q :=
  fun _ h => u.small_ok _ (Or.inr h)

lemma born_history (h : g∈(u.frame q).history j) : g∈u.limits (q.1,j) :=
  u.fresh_ok _ ((u.path _).history h)

lemma born_next (h : g∈(u.frame (succ q)).history j) : g∈u.limits (q.1,j) :=
  u.born_history (q:=succ q) h

end Trace

end HaefligerThurston.Fourier.Tower
