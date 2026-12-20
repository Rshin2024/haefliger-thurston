import WallBatchPrice

/-! Combine a test on the old generators and one on the new generators
with the new coefficient test. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Relative
open Test
variable {b : Relative φ X} {g : I × J → Col (I × J) G}
    {x : Col (I × J) G} {y : Col I B} {z : Col J G}
    {i : I} {j : J}


def joint (S : Test I B) (T : Test J G) : Test (I × J) G where
  cloud := T.cloud
  label k a := S.label k a.1 ∧ T.label k a.2
  weaken e a := ⟨S.weaken e a.1,T.weaken e a.2⟩

structure Efficient (b : Relative φ X) (S : Test I B) (T : Test J G) (M p d : ℕ) : Prop where
  root : T.rooted b.root
  limited : T.limited l X.row M (p+1) d
  drop : ∀ {k n z}, T.item l k n z → Terms (S.cloud.entry (k+1) n) 1 (landing φ b.root.at0 z)
  place : ∀ {k n y}, S.cloud.entry k n y → T.item l (k+1) n (b.lift y)
  rise : ∀ {k n z}, n ≤ p → T.item l k n z → T.batch l M k (n+1) d (b.H z)

def central (p f v : ℕ) := 1+(p+1)*f+6*(p+1)+centralExp p f v

theorem efficient {Z : Type} [Monoid Z] {U : Matrix (shape Z) l} {s : Mark U} {A : Contraction s}
    {C : Coords Z B G} {f : ℕ} (e : C.Control A T S.cloud p r w f) (u : small M v w) :
    Efficient (C.relative A) S T M p (central p f v) where
  root := e.root
  limited := limited_more (rows_limited M e.rows) (by unfold central;omega)
  drop := fun a => e.projection_cost a
  place := fun a => e.section_cost a
  rise := by
    intro k n z h a
    have q := e.cost h (Terms.single a)
    rw [one_mul] at q
    have t := (central_cost p f u).bigger (show centralExp p f v ≤ central p f v by
      unfold central;omega)
    exact raise_cost (by unfold central;omega) t q

end Relative
end HaefligerThurston.Wall.Tuples
