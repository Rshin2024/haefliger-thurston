import BridgeWord

/-! One centered resolution with uniform widths at each level.
Basic operations work through a prescribed input degree. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}


structure Tags (I : Type) where
  ok : ℕ → I → Prop
  mono : ∀ {j k i}, j ≤ k → ok j i → ok k i

def slot (R : Scale G) (T : Tags I) (h : I → ℕ) (role : I → Bool)
    (k : ℕ) (o : Bool) (n : ℕ) (x : Col I G) :=
  ∃ i a j, T.ok k i ∧ R.word k (role i) o j a ∧ h i+j=n ∧ x = single i a

abbrev centered (R : Scale G) (T : Tags I) (h : I → ℕ) (k n : ℕ) :=
  R.slot T h (fun _ => true) k true n

structure Local {Y : Matrix (shape G) l} {a : Mark Y}
    (A : Contraction a) (R : Scale G) (T : Tags J) (p : ℕ) : Prop where
  root : ∀ k, T.ok k a.at0
  rows : ∀ k j, l j ≤ p → T.ok k j →
    Terms (R.centered T l (k+1) (l j-1)) (R.price.w k) (Y.row j)
  contract : ∀ k n, n ≤ p → ∀ x, R.centered T l k n x →
    Terms (R.centered T l (k+1) (n+1)) (R.price.w k) (A.H x)

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
