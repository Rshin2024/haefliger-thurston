import DiagramOccurs

/-! A finite description in a fixed degree range, retaining only
the labels used in the actual computation. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Pool Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {I J G A : Type} [Group G] [Monoid A] {π : G →* A}
    {s : Style π} {C : Cluster G} {h : I → ℕ} {l : J → ℕ}
    {p M k m n r : ℕ} {S : Set I} {T : Set J} {x : Tensor.Col I G}
    {u : Matrix (Wall.Tuples.shape G) h} {v : Matrix (Wall.Tuples.shape G) l}


structure Measured (C : Cluster G) (S : Set I) (p M : ℕ)
    (u : Matrix (Wall.Tuples.shape G) h) : Prop where
  bounded : ∀ i ∈ S, h i ≤ p
  tagged : ∀ i ∈ S, Occurs C S (u.row i)
  width : ∀ i ∈ S, Terms entry M (u.row i)

structure Seen (C : Cluster G) (S : Set I) (T : Set J) (M : ℕ)
    (f : Arrow u v) : Prop where
  tagged : ∀ i ∈ S, Occurs C T (f.row i)
  width : ∀ i ∈ S, Terms entry M (f.row i)

namespace Measured
variable (a : Measured C S p M u) (b : Measured C T p M v)

def labels (a : Measured C S p M u) := retain S a.bounded

theorem rows : (C.pool (poly M)).rows a.labels u.row (p+1) :=
  fun _ i c => fits_input a.bounded (u.homogeneous i) (by have := a.bounded i c;omega)
    (a.width i c) le_rfl (a.tagged i c) _

theorem arrows {f : Arrow u v} (c : Seen C S T M f) :
    (C.pool (poly M)).sends a.labels b.labels f.row (p+1) :=
  fun _ i e => fits_input b.bounded (f.deg i) ((a.bounded i e).trans (Nat.le_succ _))
    (c.width i e) le_rfl (c.tagged i e) _

end Measured
end HaefligerThurston.Diagram
