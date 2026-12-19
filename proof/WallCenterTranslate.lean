import WallCentralControl

/-! The two translations in the local homotopy cost one term each.
Only the centered tuple is submitted to the central contraction. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable {C : Coords Z B G} {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

variable {S : Test I G} {D : Cluster B} {T : Test I Z} {w f : ℕ}

variable {U : Set G} {a : B} {i : I} {u : Normal Z}


lemma pushed_atom {Y V : Type} {E : Set Y} {L : Set V} {f : Y → V} {b : Normal Y}
    (d : ∀ x ∈ E, f x ∈ L) (e : atom E n b) : atom L n (induced f b) := by
  obtain ⟨t,g,j,rfl⟩ := e
  rw [induced_simplex]
  refine ⟨_,by rw [List.length_map,g],?_,rfl⟩
  intro y hy
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp hy
  exact d v (j v h)

lemma stack_anchor (C : Coords Z B G) (s : Mark X) (a : B) (y : Normal B) :
    C.stack (C.anchor s a) y = single s.at0 (induced (C.sectionPoint a) y) := by
  rw [anchor,Mark.base,shift,act_single,one_mul,stack_one,single_pair,induced_comp]
  rfl

namespace AtVertex
variable (d : C.AtVertex S k U a r T)
include d

lemma center_entry (v : atom (C.axes U) n u) :
    T.cloud.entry 0 n (u * simplex [C.anti a]) := by
  obtain ⟨W,g,q⟩ := d.center
  refine ⟨W,g,?_⟩
  rw [show u * simplex [C.anti a] = induced (fun z => z*C.anti a) u from product_right ..]
  exact pushed_atom q v

lemma center_one (hi : S.label k i) (v : atom (C.axes U) n u) (h : I → ℕ) :
    T.item h 0 (h i+n) (shift (C.anti a) (single i u)) := by
  rw [shift,act_single]
  exact ⟨_,_,_,d.labels i hi,d.center_entry v,rfl,rfl⟩

lemma restore_one (v : T.item h r n x) (b : atom (C.lower '' U) m y) :
    S.list h (k+1) (n+m) (2^(n+m)) (C.stack (shift (C.ref a) x) y) := by
  obtain ⟨j,u,l,e,⟨W,c,xs,g,t,rfl⟩,o,rfl⟩ := v
  obtain ⟨L,p,q⟩ := d.restore W c
  obtain ⟨ys,z,w,rfl⟩ := b
  rw [shift,act_single,stack_one,
    show simplex xs * simplex [C.ref a] = induced (fun z => z*C.ref a) (simplex xs) from
      product_right ..,induced_simplex]
  have f : ∀ u ∈ xs.map (fun z => z*C.ref a), u ∈ (fun z => z*C.ref a) '' W := by
    intro u h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨a,t a ha,rfl⟩
  have v := pair_count _ ys l m (by rw [List.length_map,g]) z f w
  apply Test.on_one (m:=l+m) (d.returns j e) (by omega)
  apply Terms.enlarge _ ((Nat.choose_le_two_pow (l+m) l).trans (Nat.pow_le_pow_right (by decide)
    (show l+m ≤ n+m by omega)))
  apply v.change
  intro x hx
  refine ⟨L,p,pushed_atom ?_ hx⟩
  rintro ⟨z,b⟩ ⟨⟨t,u,g⟩,r⟩
  change t*C.ref a = z at g
  subst z
  exact q t u b r

end AtVertex
end Coords
end HaefligerThurston.Wall.Tuples
