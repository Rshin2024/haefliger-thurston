import FiniteCritical.HurValue
import FiniteCritical.HurAdjacent

/-! Recovering all boundary signs from the adjacent degeneracies. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

variable [NeZero n] [NeZero k]

lemma value_next (a : Marked k n x) (i : Fin (k+1)) :
    value (single i.succ a) = - value (single i.castSucc a) := by
  obtain ⟨g,hg⟩ := adjacent i a.property
  let b : Faces k n x := fun j =>
    if j = i.castSucc ∨ j = i.succ then a else still k n x
  have hb : value b = 0 := by
    apply value_extends (Nat.pos_of_ne_zero (NeZero.ne _)) b g
    intro j
    rw [hg]
    unfold b
    split <;> rfl
  have he : value b = value (single i.succ a) + value (single i.castSucc a) := by
    apply value_add
    intro j
    by_cases h : j = i.succ
    · subst j
      simp [b,single,(show i.succ ≠ i.castSucc from fun h => Nat.succ_ne_self i.val (congrArg Fin.val h))]
    simp [b,single,h]
  exact eq_neg_of_add_eq_zero_left (he.symm.trans hb)

lemma value_position (a : Marked k n x) (i : Fin (k+2)) :
    value (single i a) = (-1 : ℤ)^i.val • cls a := by
  induction i using Fin.induction with
  | zero => simp [value_first]
  | succ i ih => rw [value_next,ih,Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg_one,neg_smul]

lemma zero_boundary (a : Faces k n x) (g : C(S (k+1),Loops n x))
    (he : ∀ i, face i g = (a i).val) :
    ∑ i : Fin (k+2), (-1 : ℤ)^i.val • cls (a i) = 0 := by
  have h := value_extends (Nat.pos_of_ne_zero (NeZero.ne _)) a g he
  simpa only [value_sum a,value_position] using h

end FiniteOrderTools.Hur
