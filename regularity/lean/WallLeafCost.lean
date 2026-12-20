import WallLeafTest

/-! Single-coordinate costs uniform in the initial radius level. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {C : Cluster G} {L : List (Label G)} {i : Label G}
    {x : Bar (Label G) (Normal G)} {a : Normal G}


lemma restore {P : Price} {Q : Menu P}
    (u : Terms ((shifted k C).loose Q r) m x)
    (g : x ∈ graded (shape G) (grading G).height n) :
    (singleTest C).list (grading G).height (k+r) n m x := by
  rw [←slicer_id g,←Nat.mul_one m]
  apply u.map
  rintro _ ⟨l,_,b,⟨U,j,c,_,z,e,w,rfl⟩,rfl⟩
  rw [slicer,diag_single,slice_simplex]
  split
  · apply Terms.single
    refine ⟨l,_,j,?_,⟨U,c,z,e,w,rfl⟩,by omega,rfl⟩
    intro i hi
    obtain ⟨V,t,a,_,s,_,v,y⟩ := b i hi
    rw [raw_label y]
    exact ⟨V,a,v⟩
  · rw [single_zero];exact Terms.empty

def rowFactor (p : ℕ) := allowance 0 (p+(2+p*2))

theorem rows_leaf (C : Cluster G) (p : ℕ) :
    (singleTest C).rows (bar G) p (rowFactor p) := by
  intro k l e b
  by_cases a : (grading G).height l = 0
  · rw [zero_row _ a];exact Terms.empty
  have v := restore (Cluster.diff_simple (leaf_ok b e)) ((grading G).row_gr l)
  have l' := (Cluster.slots_size l).trans e
  have d : (leafPrice p).w (0+2+l.length*2) ≤ rowFactor p :=
    (pricing 0).mono (show p+(0+2+l.length*2) ≤ p+(2+p*2) by omega)
  exact v.enlarge (d.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero a)))

theorem rooted_leaf (C : Cluster G) : (singleTest C).rooted (barMark G) := by
  intro k i h
  change i ∈ ([]:List (Label G)) at h
  contradiction

theorem bounded_leaf (C : Cluster G) (p : ℕ) :
    (singleTest C).bounded (barContract G) p 0 1 := by
  rintro k n e _ ⟨l,a,j,u,⟨U,v,c⟩,f,rfl⟩
  have g := leaf_ok u (p:=p) (by omega)
  have b : (shifted k C).point (leafMenu p) 0 a :=
    ⟨U,j,v,(show j ≤ p by omega).trans Nat.lt_two_pow_self.le,c⟩
  have q : single l a ∈ graded (shape G) (grading G).height n :=
    single_degree _ _ f (entry_degree (C:=C) ⟨U,v,c⟩)
  exact restore (Cluster.append_simple g b) ((grading G).append_gr q)

end Test
end HaefligerThurston.Wall.Tuples
