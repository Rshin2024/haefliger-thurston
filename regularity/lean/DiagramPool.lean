import DiagramControl

/-! Lifted operations on actual lists, including degeneracies. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

open Wall Wall.Tuples
variable {s : Style π} {C : Cluster G} {W : Price} {Q : Menu W} {r p : ℕ}

namespace Control
variable (c : Control s C) (Q : Menu W) {a b : Chains π}


lemma faces (u : c.atom Q k a) : Terms (c.atom Q (k+1)) (W.w k) (D π a) := by
  obtain ⟨U,F,x,n,p,r,g,rfl⟩ := u
  rw [d_draw]
  cases n with
  | zero =>
    obtain ⟨l,e,_,rfl⟩ := g
    rw [d_bottom (simplex_grade e),map_zero];exact Terms.empty
  | succ n =>
    have d := (d_limited g).enlarge ((Nat.succ_le_succ r).trans (Q.faces k))
    exact d.change (draw F) (fun y t => ⟨U,F,y,n,c.weak (Nat.le_succ _) p,
      (Nat.le_of_succ_le r).trans (Q.mono (Nat.le_succ _)),t,rfl⟩)

lemma product (u : c.atom Q k a) (v : c.atom Q k b) :
    Terms (c.atom Q (k+1)) (W.w k) (a*b) := by
  obtain ⟨U,F,x,n,p,r,⟨l,e,g,rfl⟩,rfl⟩ := u
  obtain ⟨V,H,y,m,t,d,⟨l',f,b,rfl⟩,rfl⟩ := v
  rw [times]
  have w := (pair_count l l' n m e f g b).enlarge (Q.shuffles k n m r d)
  rw [Set.univ_prod_univ] at w
  exact w.change _ (fun y s => ⟨_,_,y,_,c.join p t,
    (Nat.add_le_add r d).trans (Q.times _),s,rfl⟩)

def pool : Pool W (ring π) where
  atom := c.atom Q
  weaken := c.increase Q
  unit := c.point Q
  d _ _ := c.faces Q
  mul _ _ _ := c.product Q

lemma evaluation (u : c.atom Q k a) : C.point Q (k+1) (P π a) := by
  obtain ⟨U,F,x,n,p,r,⟨l,e,g,rfl⟩,rfl⟩ := u
  obtain ⟨V,d,t⟩ := c.project p
  rw [vertex_draw,induced_simplex]
  refine ⟨V,n,d,r.trans (Q.mono (Nat.le_succ _)),_,by rw [List.length_map,e],?_,rfl⟩
  intro z hz
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
  exact t _

end Control
end HaefligerThurston.Diagram
