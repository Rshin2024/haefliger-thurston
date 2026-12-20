import BridgeReadCost

/-! Uniform polynomial bounds for the right comparison on local terms. -/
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

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

variable {Y : Matrix (shape G) l} {b' : Mark Y} {A : Contraction b'}
    (L' : R.Local A V p) (room : R.Room p)


namespace Local
include L'

lemma row_one (q : l j ≤ p) (a : V.ok k j) :
    R.batch V l (fun _ => true) (k+1) true (l j-1) (Y.row j) :=
  (L'.rows _ _ q a).enlarge (R.price.mono (Nat.le_succ k))

lemma H_one (q : n ≤ p) (a : R.centered V l k n y') :
    R.batch V l (fun _ => true) (k+1) true (n+1) (A.H y') :=
  (L'.contract _ _ q _ a).enlarge (R.price.mono (Nat.le_succ k))

include room

lemma computes (r : ℕ) : R.Reads V l p (3*r) (approx Y r) := by
  induction r with
  | zero =>
    intro k i _ _
    exact Terms.empty
  | succ r ih =>
    intro k i e a
    simp only [approx]
    split
    · rename_i w
      rw [w]
      exact (Terms.single (R.point _ _ _)).enlarge (R.price.one _)
    · rename_i u
      have w := (ih.compute room ((Nat.sub_le (l i) 1).trans e) (L'.row_one e a)).cone
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr u),
        show k+1+3*r+2=k+3*(r+1) by omega] at w
      exact w

lemma entries : R.Reads V l p (3*(p+1)) (entry Y) := by
  intro k i e a
  have v := L'.computes room (p+1) k i e a
  rw [stable Y (l i+1) (i:=i) (Nat.lt_succ_self _) (Nat.succ_le_succ e)] at v
  exact v

lemma apply_compare (e : n ≤ p) (a : R.batch V l η k true n y') :
    R.small (k+3*(p+1)+2) n (ψ Y y') :=
  (L'.entries room).compute room e a

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
