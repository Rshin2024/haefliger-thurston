import DiagramPool

/-! The section and prism have the same label controls. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

open Wall Wall.Tuples
variable {s : Style π} {C : Cluster G} {W : Price} {Q : Menu W} {r p : ℕ}

namespace Control
variable (c : Control s C) (Q : Menu W) {a b : Chains π}


lemma interpolation {x : Normal G} (t : C.point Q k x) :
    c.atom Q (k+1) (s.lift x) := by
  obtain ⟨U,n,d,w,v,e,g,rfl⟩ := t
  refine ⟨Fin v.length,s.simplexFamily.pull v.get,simplex (whole v.length),n,
    c.section_ok _ d (fun j => g _ (List.get_mem ..)),w.trans (Q.mono (Nat.le_succ _)),
    ⟨_,List.length_ofFn.trans e,fun _ _ => trivial,rfl⟩,?_⟩
  rw [Style.lift,draw_pull,induced_simplex,label_whole]

lemma prism_count (u : c.atom Q k a) : Terms (c.atom Q (k+1)) (W.w k) (s.H a) := by
  obtain ⟨U,F,x,n,p,r,⟨l,e,g,rfl⟩,rfl⟩ := u
  rw [Style.H_draw]
  have w := pair_count [false,true] l 1 n rfl e (S:=Set.univ) (fun _ _ => trivial) g
  rw [Set.univ_prod_univ,Nat.choose_one_right,add_comm 1] at w
  exact (w.enlarge ((Nat.succ_le_succ r).trans (Q.faces _))).change _
    (fun y t => ⟨_,_,y,n+1,c.path p,(Nat.succ_le_succ r).trans (Q.plus _),t,rfl⟩)

theorem cover : Pool.Cover s.split (c.pool Q) (C.pool Q) where
  project _ _ := c.evaluation Q
  lift _ _ := c.interpolation Q
  cone _ _ := c.prism_count Q

end Control
end HaefligerThurston.Diagram
