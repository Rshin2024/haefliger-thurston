import PathsEventsShape

/-!
# A Wall matrix over the original actor DGA

The labels are a nonempty position tuple and the entire actor path,
so the same matrix can be used with different left actions. On live
labels its differential agrees on the nose with the local formula.
-/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop) {q u : Index I K}

lemma regular_act (L : Shape D) (z : A) (v : I →₀ A) :
    (regular L).attach v z = Wall.act z v := by
  ext i;rw [Left.attach_apply,act_coeff];rfl

lemma regular_operator {x : Finite I K A} (e : x ∈ held A (live keep)) :
    total D (height E) (row E keep) x = localD E (regular L) keep x := by
  apply each_eq
  intro q h
  rw [total_single,local_live E _ keep (e _ h),← regular_act L,row_action E _ keep (e _ h),add_comm]
  rfl

lemma flat (q : Index I K) : total D (height E) (row E keep) (row E keep q) = 0 := by
  by_cases e : live keep q
  · have a : row E keep q ∈ held A (live keep) := fun _ h => (row_reaches E keep h).2.1
    rw [regular_operator E keep a,row_eq E keep e,column_eq E keep e]
    exact local_square _ _ _ (held_single (i:=q) (P:=live keep) e _)
  rw [show row E keep q=0 from ite_eq_right e,map_zero]

def matrix : Matrix L (height (I:=I) E) where
  row := row E keep
  small := decreases E keep
  homogeneous := weights E keep
  flat := flat E keep

lemma run_one (e : live keep q) (z : M) :
    W.run (matrix E keep) (single q z) = horizontal E W keep q z +
      single q (sign _ (height E q) (W.d z)) := by
  rw [W.run_single]
  change _ + W.attach (row E keep q) z = _
  rw [row_action E W keep e,add_comm]

lemma run_eq {x : Finite I K M} (e : x ∈ held M (live keep)) :
    W.run (matrix E keep) x = localD E W keep x := by
  apply each_eq
  intro q h
  rw [run_one E W keep (e _ h),local_live E W keep (e _ h)]

lemma keeps {x : Finite I K M} (e : x ∈ held M (live keep)) :
    W.run (matrix E keep) x ∈ held M (live keep) := by
  apply each_mem
  intro q h
  rw [W.run_single]
  refine AddSubgroup.add_mem _ (held_single (e _ h) _) ?_
  intro u hu
  have a : u ∈ (row E keep q).support := by
    apply Finsupp.mem_support_iff.mpr
    intro g
    apply Finsupp.mem_support_iff.mp hu
    change W.attach (row E keep q) _ _ = 0
    rw [W.attach_apply,g,map_zero,AddMonoidHom.zero_apply]
  exact (row_reaches E keep a).2.1

end HaefligerThurston.Paths.Events
