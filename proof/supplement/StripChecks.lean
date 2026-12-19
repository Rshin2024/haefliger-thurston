import Strip
import StripPairing

/-! Interfaces consumed by the strip argument and their axiom dependencies. -/
noncomputable section
namespace HaefligerThurston.Strip

example {X : Obj} {α : Type} (P : α → Part X) (S : Finset α)
    (h : X.Reduced) {N : ℕ}
    (single : ∀ i ∈ S, Acyclic (P i).obj N)
    (multi : ∀ T ⊆ S, 2 ≤ T.card → Acyclic (Part.all P T).obj (N-1)) :
    (Part.any P S).AcyclicOn N := Part.mayer P S h single multi

example {α : Type} [Finite α] {N : ℕ} (F : α → Obj)
    (r : ∀ i, (F i).Reduced) (h : ∀ i, Acyclic (F i) N) :
    Acyclic (Obj.pi F) N := Acyclic.pi F r h

example {X : Obj} {N : ℕ} (b : X.simplex 0)
    (h : ∀ p, p+1 ≤ N → ∀ s : Finset (X.simplex (p+1)),
      ∃ f : Map (X.prod (Obj.tuples Bool)) X, ∀ x ∈ s,
        f.app (x,fun _ => false) = x ∧ f.app (x,fun _ => true) = X.base b (p+1)) :
    Acyclic X N := Acyclic.squeeze b h

example {X : Obj} {α : Type} (P : α → Part X) (h : X.Reduced) {N : ℕ}
    (single : ∀ i, Acyclic (P i).obj N)
    (multi : ∀ T : Finset α, 2 ≤ T.card → Acyclic (Part.all P T).obj (N-1))
    (split : ∀ p : ℕ, p+1 ≤ N → ∀ z : X.Ch (p+1), X.d p z = 0 →
      ∃ w : X.Ch (p+2), ∀ x ∈ (z + X.d (p+1) w).support, ∃ i, (P i).mem x) :
    Acyclic X N := Acyclic.fragment P h single multi split

#print axioms Obj.pull_comp
#print axioms Obj.Reduced
#print axioms Obj.prod
#print axioms Obj.pi
#print axioms Obj.d_gen
#print axioms Obj.d_sq
#print axioms Obj.simplicial
#print axioms Obj.compare_d
#print axioms Obj.exact_iff
#print axioms Obj.acyclic_iff
#print axioms Map.push_gen
#print axioms Map.d_push
#print axioms Map.push_comp
#print axioms Acyclic.retract
#print axioms Part.support_iff
#print axioms Part.Support.split
#print axioms Part.acyclic_iff
#print axioms Obj.Reduced.d_one
#print axioms Part.AcyclicOn.union
#print axioms Part.mayer
#print axioms Part.finite_labels
#print axioms Acyclic.fragment
#print axioms Acyclic.fragment_in
#print axioms Movie.ofMap
#print axioms Movie.endpoint_ofMap
#print axioms Movie.band_boundary
#print axioms Movie.prism
#print axioms Movie.boundary
#print axioms Movie.cycle
#print axioms Map.constant_cycle
#print axioms Movie.to_map
#print axioms Acyclic.squeeze
#print axioms Acyclic.of_homotopy
#print axioms Acyclic.tuples
#print axioms Product.Step.start
#print axioms Product.Step.natural_defect
#print axioms Product.Step.next
#print axioms Product.extend_natural
#print axioms Product.Step.advance
#print axioms Product.steps
#print axioms Product.move
#print axioms Acyclic.prod
#print axioms Acyclic.pi
#print axioms Acyclic.pieces
#print axioms Acyclic.descend
#print axioms Affine.divide_d
#print axioms Affine.track_d
#print axioms Affine.divide_support
#print axioms Affine.subdivide
#print axioms Cocycle.boundary
#print axioms Acyclic.cocycle_sum
#print axioms Movie.cocycle_sum

end HaefligerThurston.Strip
