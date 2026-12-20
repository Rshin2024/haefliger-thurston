import BridgeSuspension

/-! The relative cone of the comparison to A. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable {w : Col (Option I) G} {v : Normal G}

variable (X : Matrix (shape G) h)

def boundary : Option I → Col (Option I) G
  | none => 0
  | some i => ground I (entry X i) - suspend (X.row i)

def differential := total (ringData G) (rank h) (boundary X)

lemma cone_weights : Weights (shape G) (rank h) (boundary X) := by
  intro j
  cases j with
  | none => exact AddSubgroup.zero_mem _
  | some i =>
    rw [boundary,rank,Nat.add_sub_cancel]
    apply AddSubgroup.sub_mem
    · exact ground_grade _ (entry_gr X i)
    by_cases e : h i = 0
    · rw [zero_row X e,map_zero];exact AddSubgroup.zero_mem _
    have u := suspend_grade (X.homogeneous i)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at u

lemma cone_small : Decreases (rank h) (boundary X) := by
  intro j
  cases j with
  | none => exact AddSubgroup.zero_mem _
  | some i => exact depth (cone_weights X (some i))

lemma differential_ground (a : Normal G) :
    differential X (ground I a) = ground I (d G a) := by
  rw [differential,ground_val,total_single,boundary,rank,map_zero,add_zero,Refinement.sign_zero]
  rfl

lemma differential_up (x : Col I G) :
    differential X (suspend x) = ground I (ψ X x) - suspend (X.d x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (ψ X),map_add (ground I),map_add X.d,map_add suspend,
      ←sub_add_sub_comm]
    congr 1
    rw [suspend_val,differential,total_single,rank,sign_succ,boundary,map_sub,act_suspend,
      act_ground,ψ,read_single,Matrix.d,total_single,map_add,suspend_val,single_neg]
    abel

variable {X} (a : Mark X)

def coneMatrix (a : Mark X) : Matrix (shape G) (rank h) where
  row := boundary X
  small := cone_small X
  homogeneous := cone_weights X
  flat j := by
    change differential X (boundary X j) = 0
    cases j with
    | none => rw [boundary,map_zero]
    | some i =>
      rw [boundary,map_sub,differential_ground,differential_up,entry_chain a,
        show X.d (X.row i) = 0 from X.flat i,map_zero,sub_zero,sub_self]

lemma ground_d (y : Normal G) :
    (coneMatrix a).d (ground I y) = ground I (d G y) := differential_ground X _

lemma suspend_d (x : Col I G) :
    (coneMatrix a).d (suspend x) = ground I (ψ X x) - suspend (X.d x) := differential_up X _

end HaefligerThurston.Wall.Tuples.Bridge
