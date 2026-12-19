import GridRetraction

/-! Degrees of the section into genuine parameters and of the
normalized substitution operations. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}


lemma of_occurrences {P : List X → Prop} {Y : Type} [AddCommGroup Y] {z : Raw X}
    (e : Built word P n z) (f : Raw X →+ Y) (R : AddSubgroup Y)
    (h : ∀ l, P l → f (word l) ∈ R) : f z ∈ R :=
  (counted e f (R:=fun x => x ∈ R) h).mem R (fun _ a => a)

lemma trace_grade (F : Family π X) {l : List X} (e : l.length=n+1) :
    Diagram.trace F (simplex l) ∈ Orbit.grade π n :=
  ⟨_,draw_grade F (simplex_grade e),rfl⟩

lemma trace_raw {P : List X → Prop} {z : Raw X} (F : Family π X)
    (e : Built word P m z) (h : ∀ l, P l → l.length=n+1) :
    Diagram.trace F (q X z) ∈ Orbit.grade π n :=
  of_occurrences e ((Diagram.trace F).comp (q X)) _ (fun l a => trace_grade F (h l a))

lemma on_grade {Y : Type} [AddCommGroup Y] {z : Orbit π} (u : z ∈ Orbit.grade π n)
    (f : Orbit π →+ Y) (R : AddSubgroup Y)
    (h : ∀ {X : Type} (F : Family π X) (l : List X), l.length = n+1 →
      f (Diagram.trace F (simplex l)) ∈ R) : f z ∈ R := by
  obtain ⟨z,g,rfl⟩ := u
  apply map_of_span (f:=f.comp (orbit π)) _ g
  rintro _ ⟨X,F,l,e,rfl⟩
  exact h _ _ e

lemma take_grade (F : Family π (Fin m)) (h : m=n+1) :
    take F ∈ Orbit.grade (model G) n := by
  unfold take
  split
  · exact trace_grade _ (List.length_ofFn.trans h)
  · exact AddSubgroup.zero_mem _

lemma retrieve_grade (e : Function.Injective π) {z : Orbit π} (u : z ∈ Orbit.grade π n) :
    retrieve e z ∈ Orbit.grade (model G) n := by
  apply on_grade u
  intro X F l h
  change (read π).map (draw F (simplex l)) ∈ Orbit.grade (model G) n
  rw [read_draw]
  exact of_occurrences (raw_width h) (select F) _ (fun _ t => by
    rw [select_word]
    exact take_grade _ t)

end HaefligerThurston.Diagram.Grid
