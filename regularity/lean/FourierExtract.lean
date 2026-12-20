import FourierWall
/-!
# Coherent extraction from actual vertex sets

Although individual pairs can initially use different witnesses, the
projected logarithm assigns one representative simultaneously to all
pairs. On the active chart the actual lifts are also unique.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Wall.Tuples

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (π : Projection ι G)

namespace Projection

open Classical in
def selected (g : G) : Lifts ι := if h : π.HasSmall g then h.choose else 1

omit [DecidableEq ι] in
lemma selected_eq {g : G} {f : Lifts ι} (a : SmallLift f) (e : π.ρ f = g) :
    π.selected g = f := by
  have h : π.HasSmall g := ⟨f,a,e⟩
  rw [selected,dite_eq_left h]
  exact π.small_injective (h.choose_spec.2.trans e.symm) h.choose_spec.1 a

end Projection

namespace Schedule
variable (s : Schedule ι H n)

structure Principal (k : ℕ) (g : G) : Prop where
  projects : π.ρ (π.selected g) = g
  small : SmallLift (π.selected g)
  symmetry : commutes s.sym (action (π.selected g))
  formal : supported s.sym (π.sectionAt H n s.t g)
  linked : s.Link k (π.sectionAt H n s.t g) (π.selected g)

structure Coherent (k : ℕ) (g j : G) : Prop where
  left : s.Principal π k g
  right : s.Principal π k j
  pair : s.Pair k (π.sectionAt H n s.t g) (π.sectionAt H n s.t j)

lemma principal {g : G} (e : s.Live k) (a : s.Attached π k (s.viaLog π g)) :
    s.Principal π k g := by
  obtain ⟨f,hf,hs,hl⟩ := a
  have h := hl e
  have he := s.link_small e h
  have hx := π.selected_eq (g:=g) he hf
  rw [←hx] at hf hs h he
  exact ⟨hf,he,hs,π.section_support H n s.pos s.unit hf hs,h⟩

lemma coherent {g j : G} (e : s.Live (k+1)) (u : s.ActualPair π k g j) :
    s.Coherent π (k+1) g j := by
  have h := s.log_pair π u
  exact ⟨s.principal π e h.left,s.principal π e h.right,h.formal.pair e⟩

lemma coherent_good {S : Set G} (e : s.Live (k+1)) (u : (s.actual π).good k S) :
    allPairs (s.Coherent π) (k+1) S :=
  fun _ hg _ hj => s.coherent π e (u _ hg _ hj)

lemma enter {g j : G} {f v : Lifts ι} {x y : F ι H n}
    (hf : π.ρ f = g) (hv : π.ρ v = j)
    (afs : commutes s.sym (action f)) (avs : commutes s.sym (action v))
    (xs : supported s.sym x) (ys : supported s.sym y)
    (a : s.Link k x f) (b : s.Link k y v) (c : s.Pair k x y) :
    s.ActualPair π k g j :=
  ⟨x,y,⟨xs,ys,fun _ => c⟩,⟨f,hf,afs,fun _ => a⟩,⟨v,hv,avs,fun _ => b⟩⟩

lemma coherent_actual {g j : G} (u : s.Coherent π k g j) : s.ActualPair π k g j :=
  s.enter π u.left.projects u.right.projects u.left.symmetry u.right.symmetry
    u.left.formal u.right.formal u.left.linked u.right.linked u.pair

end Schedule
end HaefligerThurston.Fourier
