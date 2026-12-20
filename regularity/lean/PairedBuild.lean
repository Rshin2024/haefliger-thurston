import PairedCompatible

/-! The full right-equivariant homotopy on normalized terms.
Each call of one degree lower uses the next finite graph. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}

namespace Net
variable (X : Matrix (shape G) h) (A : Contraction α) (B : Finset (G × G)) (U : Net G)


def build : ℕ → Net G → Link I J G
  | 0, U => Paired.next X A 0 0 U.choose
  | n+1, U => Paired.next X A (n+1) (build n (U.next B)) U.choose

def preceding : ℕ → Net G → Link I J G
  | 0, _ => 0
  | n+1, U => build X A B n (U.next B)

lemma build_rule (n : ℕ) : build X A B n U =
    Paired.next X A n (preceding X A B n U) U.choose := by cases n <;> rfl

theorem valid (n : ℕ) : Ready X A (preceding X A B n U) n := by
  induction n generalizing U with
  | zero => exact ready_zero _ _
  | succ n ih =>
    rw [preceding,build_rule]
    exact (ih _).advance _

theorem holds (n : ℕ) : Ready X A (build X A B n U) (n+1) := by
  rw [build_rule]
  exact (valid X A B U n).advance _

theorem paired {T : Set I} (e : Contains X T B) (n : ℕ) :
    Matched h l (build X A B n U) (n+1) (U.paint T) := by
  induction n generalizing U with
  | zero =>
    rw [build_rule,preceding,show U.choose = (U.paint T).P.f from rfl]
    exact advance_match (U.compatible B e) (ready_zero X A) (matched_zero h l ((U.next B).paint T))
  | succ n ih =>
    rw [build_rule,preceding,show U.choose = (U.paint T).P.f from rfl]
    exact advance_match (U.compatible B e) (holds X A B (U.next B) n) (ih (U.next B))

theorem equation (a : x ∈ graded (shape G) h n) :
    (bulk X A).d (build X A B n U x) + preceding X A B n U (X.d x) = prior J x := by
  rw [build_rule,(valid X A B U n).next_eq _ a,aim_val,sub_add_cancel]

end Net
end HaefligerThurston.Wall.Tuples.Paired
