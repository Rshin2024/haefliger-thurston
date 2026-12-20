import FiniteDirect.StripPi
import FiniteDirect.StripFragment
import FiniteDirect.StripMesh

/-!
# The strip induction on positive integral chains

A cycle may choose a different gap for each simplex. A single-gap
subobject fills through N. Intersections with two or more gaps only
need to fill through N-1. The finite products occurring on intersections
can be handled by restriction and gluing with a one-sided inverse.
-/
noncomputable section
namespace FiniteOrderTools.Strip

variable {X : Obj} {α : Type} {N : ℕ}

theorem Acyclic.pieces [Finite α] (F : α → Obj)
    (r : ∀ i, (F i).Reduced) (h : ∀ i, Acyclic (F i) N)
    (cut : Map X (Obj.pi F)) (glue : Map (Obj.pi F) X)
    (e : ∀ k (x : X.simplex k), glue.app (cut.app x) = x) : Acyclic X N :=
  (Acyclic.pi F r h).retract cut glue e

/-- Variant keeping the label type fixed and imposing an admissible set U. -/
theorem Acyclic.fragment_in (P : α → Part X) (U : Set α) (h : X.Reduced)
    (single : ∀ i ∈ U, Acyclic (P i).obj N)
    (multi : ∀ T : Finset α, ↑T ⊆ U → 2 ≤ T.card → Acyclic (Part.all P T).obj (N-1))
    (split : ∀ p : ℕ, p+1 ≤ N → ∀ z : X.Ch (p+1), X.d p z = 0 →
      ∃ w : X.Ch (p+2), ∀ x ∈ (z + X.d (p+1) w).support, ∃ i ∈ U, (P i).mem x) :
    Acyclic X N := by
  classical
  intro p hp z hz
  obtain ⟨w,hw⟩ := split p hp z hz
  let y := z + X.d (p+1) w
  choose f hf using fun x : y.support => hw x.val x.property
  let S := Finset.univ.image f
  have hs : ↑S ⊆ U := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact (hf x).1
  have g : (Part.any P S).Support y := by
    intro x hx
    exact ⟨f ⟨x,hx⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),(hf ⟨x,hx⟩).2⟩
  have a := Part.mayer P S h (fun i hi => single i (hs hi))
    (fun T ht => multi T (fun _ hi => hs (ht hi)))
  obtain ⟨v,_,e⟩ := a p hp _ g (by rw [show y = z + X.d (p+1) w from rfl,
    map_add,hz,X.d_sq,add_zero])
  exact ⟨v-w,by rw [map_sub,e]; exact add_sub_cancel_right _ _⟩

/-- Carry the induction across an arbitrary family of objects at each level.
At level k the required range is exactly 2n-k. -/
theorem Acyclic.descend {n : ℕ} {R : ℕ → Type} (F : ∀ k, R k → Obj)
    (base : ∀ x, Acyclic (F n x) n)
    (step : ∀ k, k < n → (∀ x, Acyclic (F (k+1) x) (2*n-(k+1))) →
      ∀ x, Acyclic (F k x) (2*n-k)) :
    ∀ k, k ≤ n → ∀ x, Acyclic (F k x) (2*n-k) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => simpa only [show 2*n-n=n by omega] using base
  | of_succ k h ih => exact step k h ih

end FiniteOrderTools.Strip
