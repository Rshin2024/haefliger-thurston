import PairedFormula

/-! Homotopy and filtration identities on arbitrary chains through
the current degree. No restrictions on the rounding functions. -/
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

namespace Ready
variable (u' : Ready X A F n) (P : G → G)
include u'


lemma next_atom (c : Clear v) (e : h i+v.length=n+1) :
    (bulk X A).d (next X A n F P (atList i v)) = aim X J F (atList i v) := by
  have s : h i+(normal v).length=n+1 := by rw [normal_length,e]
  rw [next,extend_val,recipe,ite_eq_left ((clear_norm _).mpr c),Acyclic.shift_all,
    u'.formula_eq P s,←aim_shift X u'.right,move_last]

theorem next_eq (a : x ∈ graded (shape G) h n) :
    (bulk X A).d (next X A n F P x) = aim X J F x := by
  apply pin_eq (f:=(bulk X A).d.comp (next X A n F P))
  intro t p
  exact u'.next_atom P t.2.property (input_size a p)

lemma next_grade (a : x ∈ graded (shape G) h n) :
    next X A n F P x ∈ graded (shape G) (totalHeight h l) (n+1) := by
  apply pin_mem
  intro t p
  have e := input_size a p
  change extendPlan _ (atList t.1 t.2.val) ∈ _
  rw [extend_val,recipe,ite_eq_left ((clear_norm _).mpr t.2.property)]
  exact shift_grade _ (u'.formula_gr P (by rw [normal_length,e]))

lemma next_old (a : x ∈ graded (shape G) h n) (b : x ∈ low (Normal G) h k) :
    next X A n F P x ∈ low (Normal G) (old h) k := by
  apply pin_mem
  intro t p
  have e := input_size a p
  have k' := pin_low b p
  have c : t.1 ∈ (atomOf t).support := by
    apply mem_support_iff.mpr
    rw [atomOf,single_eq_same]
    intro h
    have v := pack_atom t
    rw [atomOf,h,single_zero,map_zero] at v
    have q := congrArg (fun x => x t) v.symm
    simp at q
  change extendPlan _ (atList t.1 t.2.val) ∈ _
  rw [extend_val,recipe,ite_eq_left ((clear_norm _).mpr t.2.property)]
  exact act_low _ (u'.formula_old P (by rw [normal_length,e]) (low_iff.mp k' _ c))

theorem advance : Ready X A (next X A n F P) (n+1) where
  right := next_right _ _ _ _ _
  degree := by rintro x m g t;obtain rfl := Nat.succ.inj g;exact u'.next_grade P t
  filtered := by rintro x k m g a b;obtain rfl := Nat.succ.inj g;exact u'.next_old P a b
  exact_on := by
    intro x m g a b
    obtain rfl := Nat.succ.inj g
    rw [u'.next_eq P a,aim_val,b,map_zero,sub_zero]

end Ready
end HaefligerThurston.Wall.Tuples.Paired
