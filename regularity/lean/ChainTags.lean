import ChainData

/-! The stagewise accounting includes both competing levels and
the single comparison-identity entry. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}


def priceAt (τ : Trace Q J) (ν : J) (n : ℕ) :=
  1+Gauge.cost τ (ν,n)+Gauge.cost τ (ν,n+1)

def totalPrice (τ : Trace Q J) (ν : J) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), priceAt τ ν k

lemma price_mono (τ : Trace Q J) (ν : J) : Monotone (totalPrice τ ν) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [totalPrice,totalPrice,Finset.sum_range_succ _ (k+1)]
  exact Nat.le_add_right _ _

lemma paid (τ : Trace Q J) (ν : J) (n : ℕ) : priceAt τ ν n ≤ totalPrice τ ν n :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))

def tags (τ : Trace Q J) (ν : J) : (Diagram.ladder (τ.path ν)).Index → Label ι Q.d
  | .level n i => plain _ (τ.frame (ν,n)) i
  | .shift n i => plain _ (τ.frame (ν,n+1)) i

lemma tag_budget (τ : Trace Q J) (ν : J) (i : (Diagram.ladder (τ.path ν)).Index) :
    (tags τ ν i).budget ((Diagram.ladder (τ.path ν)).degree i) := by
  cases i with
  | level n i =>
    change ((τ.frame (ν,n)).axes i).card + (∅ : Finset ι).card ≤ (τ.frame (ν,n)).h i
    rw [Finset.card_empty,add_zero]
    exact Diagram.frequency_rank _ _ _
  | shift n i =>
    change ((τ.frame (ν,n+1)).axes i).card + (∅ : Finset ι).card ≤ (τ.frame (ν,n+1)).h i+1
    rw [Finset.card_empty,add_zero]
    exact Nat.le_succ_of_le (Diagram.frequency_rank _ _ _)

namespace Certificate
variable (c : Certificate τ ν D)
def rowAt (τ : Trace Q J) (ν : J) (D : Gate ι Q.d t)
    (i : (Diagram.ladder (τ.path ν)).Index) :=
  let S := Diagram.ladder (τ.path ν)
  Cut.entry S.degree (portion D (tags τ ν) S.time i) (S.degree i-1)

include c in
lemma at_level {i : (τ.frame (ν,n)).index} (h : i∈(τ.frame (ν,n)).kept) :
    Terms (rowAt τ ν D (.level n i)) (Gauge.cost τ (ν,n))
      ((Diagram.ladder (τ.path ν)).row (.level n i)) := by
  apply (c.row (c.ok n) h).change ((Diagram.ladder (τ.path ν)).includeAt n)
  rintro _ ⟨j,m,z,d,⟨u,e,g⟩,rfl⟩
  refine ⟨.level n j,m,z,d,⟨u,e,Paths.Near.self ..,g⟩,?_⟩
  exact place_one (Ladder.Index.level (S:=Diagram.ladder (τ.path ν)) n) j z

end Certificate
end HaefligerThurston.Localize
