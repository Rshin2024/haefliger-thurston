import TransportCore.WallShape

/-! Coordinate graphs of a section of sets give the exact DGA
projection data, with a linear correction in each bounded degree. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y : Type}

theorem prism_size (f g : X → Y) {S : Set Y} (l : List X)
    (h : ∀ x ∈ l, f x ∈ S ∧ g x ∈ S) :
    Terms (fun z => ∃ t, (t:List Y).length = l.length+1 ∧ (∀ x ∈ t, x ∈ S) ∧ z = word t)
      l.length (prismWords f g l) := by
  induction l with
  | nil => exact Terms.empty
  | cons x xs ih =>
    have b := h _ (List.mem_cons_self ..)
    have c := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have d : ∀ y ∈ (x::xs).map g, y ∈ S := by
      intro y hy
      obtain ⟨v,k,rfl⟩ := List.mem_map.mp hy
      exact (h _ k).2
    rw [prismWords,List.length_cons,add_comm xs.length 1]
    apply Terms.change (f:=prepend (f x))
      ((Terms.single ⟨(x::xs).map g,List.length_map g,d,rfl⟩).sub c)
    rintro _ ⟨t,e,u,rfl⟩
    refine ⟨f x::t,by rw [List.length_cons,e];omega,?_,(prepend_word ..)⟩
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ b.1) (u _)

lemma prism_degree (f g : X → Y) {n : ℕ} {z : Normal X} (h : z ∈ level X n) :
    prism f g z ∈ level Y (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨l,e,k,rfl⟩
  rw [simplex,prism_q,prism_word]
  have d := prism_size f g (S:=Set.univ) l (fun _ _ => ⟨trivial,trivial⟩)
  apply (d.change (q Y) (Q:=atom Set.univ (n+1)) ?_).mem _ (fun _ h => AddSubgroup.subset_closure h)
  rintro _ ⟨t,a,b,rfl⟩
  exact ⟨t,by omega,b,rfl⟩

end FiniteOrderTools.Refinement.Tuples

namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {G U : Type} [Monoid G] [Monoid U]

def sectionData (p : G →* U) (s : U → G) (e : ∀ y, p (s y) = y) :
    Split (push p) where
  lift := induced s
  section_eq y := by
    change induced p (induced s y) = _
    rw [induced_comp,show p ∘ s = id from funext e,induced_id]
  deg := induced_level _
  H := prism (s ∘ p) id
  rise := prism_degree _ _
  projected a := prism_projects_zero (p:=p) (f:=s ∘ p) (g:=id) (fun x => e (p x)) a
  filler a h := by
    change induced p a = 0 at h
    have t := prism_homotopy (s ∘ p) id a
    rw [induced_id,←induced_comp,h,map_zero,sub_zero] at t
    exact t

end FiniteOrderTools.Wall.Tuples
