import GridDegree

/-! Degrees of the substitution on every summand, independent of
the existence of an unused collar above the tested degree. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}

variable {B : Type} [Fintype B] [Nonempty B]
namespace Selectors
variable (s : Selectors Ω B) (E : Evaluation Ω G) (e : Function.Injective π)


lemma all_pieces (i : B) {l : List X} (h : l.length=n+1) :
    Built word (valid s.weights (n+1)) (width B n) ((s.chunk i).op X (word l)) := by
  have t : Built word (valid s.weights (n+1)) (width B n) (s.pieceAt i l.length) := by
    rw [h]
    exact (part_built s.choose i (s.typed_grid (cuts B)
      (show (whole (n+1)).length = n+1 from List.length_ofFn))).enlarge (fun _ v => v.1.2)
  change Built _ _ _ (arity _ X _)
  rw [arity_word]
  exact t.reindex_word _ (fun _ u => valid_map u _)

lemma chunk_degree (i : B) {z : Orbit (model G)} (u : z ∈ Orbit.grade (model G) n) :
    (s.chunk i).operate E z ∈ Orbit.grade (model G) n := by
  apply on_grade u
  intro X F l h
  rw [Rule.on_trace]
  exact trace_raw _ ((raw_width h).substitute _ (fun _ v => s.all_pieces (n:=n) i v))
    (fun _ v => v.1)

lemma hom_degree {z : Orbit (model G)} (u : z ∈ Orbit.grade (model G) n) :
    (straight s.weights).operate E z ∈ Orbit.grade (model G) (n+1) := by
  apply on_grade u
  intro X F l h
  rw [Rule.on_trace]
  exact trace_raw _ (s.controlled_prism h) (fun _ v => v.1)

theorem summed (x : Orbit (model G)) :
    ∑ i, (s.chunk i).operate E x = (top s.weights).operate E x := by
  obtain ⟨y,rfl⟩ := onto _ x
  induction y using Diagram.induction with
  | zero => simp only [map_zero,Finset.sum_const_zero]
  | neg _ ih => simp only [map_neg,Finset.sum_neg_distrib,ih]
  | add _ _ ih ik => simp only [map_add,Finset.sum_add_distrib,ih,ik]
  | init n F => exact s.collection E F _

def push (i : B) : Orbit π →+ Orbit π :=
  (inclusion π).pass.comp (((s.chunk i).operate E).comp (retrieve e))

def track : Orbit π →+ Orbit π :=
  (inclusion π).pass.comp (((straight s.weights).operate E).comp (retrieve e))

lemma push_degree (i : B) {z : Orbit π} (u : z ∈ Orbit.grade π n) :
    s.push E e i z ∈ Orbit.grade π n :=
  (inclusion π).pass_grade (s.chunk_degree E i (retrieve_grade e u))

lemma path_degree {z : Orbit π} (u : z ∈ Orbit.grade π n) :
    s.track E e z ∈ Orbit.grade π (n+1) :=
  (inclusion π).pass_grade (s.hom_degree E (retrieve_grade e u))

end Selectors
end HaefligerThurston.Diagram.Grid
