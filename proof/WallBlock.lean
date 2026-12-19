import WallLeafCost
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! A family of labelled resolutions, with disjoint coordinates
and tests varying independently in every coordinate. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}


namespace Test
def heightLoss (p n : ℕ) := 2*(p+1)*n
def leafWidth (p n : ℕ) := multiplier p (rowFactor (p+1)) ^ n

lemma width_pos (p n : ℕ) : 1 ≤ leafWidth p n :=
  Nat.one_le_pow _ _ (by unfold multiplier;omega)

lemma width_step (p n : ℕ) :
    jointRate p (rowFactor (p+1)) (leafWidth p n) (leafWidth p n) ≤ leafWidth p (n+1) := by
  unfold leafWidth
  rw [pow_succ']
  exact joint_growth _ _ _ (width_pos p n)

lemma loss_step (p n : ℕ) : heightLoss p (n+1) = 2*(p+1) + heightLoss p n := by
  rw [heightLoss,heightLoss,Nat.mul_succ,add_comm]

end Test

abbrev Probes {ι : Type} (Z : ι → Type) [∀ i, Monoid (Z i)] := ∀ i, Cluster (Z i)

structure Block {ι : Type} (Z : ι → Type) [∀ i, Monoid (Z i)] where
  space : Type
  [mon : Monoid space]
  index : Type
  size : index → ℕ
  mat : Matrix (shape space) size
  base : Mark mat
  con : Contraction base
  coord : ∀ i, space →* Z i
  bij : Function.Bijective (fun x i => coord i x)
  axes : index → Finset ι
  rank : ∀ j, (axes j).card ≤ size j
  test : Probes Z → Test index space

attribute [instance] Block.mon

namespace Block
variable (b : Block Z)

def projected (C : Probes Z) (k : ℕ) (U : Set b.space) :=
  ∀ i, ∃ V, (C i).good k V ∧ ∀ x ∈ U, b.coord i x ∈ V

structure Valid (b : Block Z) (n : ℕ) : Prop where
  read : ∀ C k U, (b.test C).cloud.good k U → b.projected C k U
  write : ∀ C k U, b.projected C k U → ∃ W, (b.test C).cloud.good k W ∧ U ⊆ W
  uses : ∀ C k j, (b.test C).label k j → ∀ i ∈ b.axes j,
    ∃ V, (C i).good k V ∧ ∃ x ∈ V, x ≠ 1
  rename : ∀ C D k r j, (b.test C).label k j →
    (∀ i ∈ b.axes j, ∀ V, (C i).good k V → ∃ W, (D i).good r W ∧ V ⊆ W) →
      (b.test D).label r j
  rooted : ∀ C, (b.test C).rooted b.base
  rows : ∀ C p, (b.test C).rows b.mat p (Test.rowFactor p)
  bounded : ∀ C p, (b.test C).bounded b.con p (Test.heightLoss p n) (Test.leafWidth p n)

end Block
end HaefligerThurston.Wall.Tuples
