import FiniteDirect.Order
import FiniteDirect.FastColors

/-! Recovering all color masses from a map into the coordinate plane. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast.Grid.Partition
open Set

variable {i n : ℕ} {X J : Type} [TopologicalSpace X]
    {V : J → Set X} (P : Partition i V) (hi : i < n)

def mass (c : Fin (i+1)) (x : X) : ℝ :=
  ∑ b, if c = P.color b then P.p b x else 0

omit [FiniteDirect.Regularity] in
lemma mass_continuous (c : Fin (i+1)) : Continuous (P.mass c) := by
  unfold mass
  apply continuous_finsetSum
  intro b _
  by_cases h : c = P.color b
  · simp only [ite_eq_left h]
    exact (P.p b).continuous
  simp only [ite_eq_right h]
  exact continuous_const

omit [FiniteDirect.Regularity] in
lemma mass_total (x : X) : ∑ c, P.mass c x = 1 := by
  unfold mass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [finsum_eq_sum_of_fintype] using P.p.sum_eq_one (mem_univ x)

omit [FiniteDirect.Regularity] in
lemma mass_zero (c : Fin (i+1)) (x : X) (h : ∀ b, P.color b = c → x ∉ P.U b) :
    P.mass c x = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  split
  · rename_i he
    by_contra hn
    exact h b he.symm (P.sub b (subset_tsupport _ (show x ∈ Function.support (P.p b) from hn)))
  rfl

def location : C(X,Model n) :=
  ⟨fun x => WithLp.toLp 2 (fun j : Fin n =>
    if h : j.val < i then P.mass ⟨j.val,Nat.lt_succ_of_lt h⟩ x else 0), by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    by_cases h : j.val < i
    · simp only [dite_eq_left h]
      exact P.mass_continuous _
    simp only [dite_eq_right h]
    exact continuous_const⟩

omit [FiniteDirect.Regularity] in
lemma located (x : X) : P.location x ∈ plane n i := by
  intro j hj
  change (if h : j.val < i then P.mass ⟨j.val,Nat.lt_succ_of_lt h⟩ x else 0) = 0
  exact dite_eq_right (Nat.not_lt_of_le hj)

omit [FiniteDirect.Regularity] in
lemma location_first (j : Fin i) (x : X) :
    coordinate hi j.castSucc (P.location x) = P.mass j.castSucc x := by
  rw [coord_first]
  change (if h : j.val < i then P.mass ⟨j.val,Nat.lt_succ_of_lt h⟩ x else 0) = _
  rw [dite_eq_left j.isLt]
  rfl

omit [FiniteDirect.Regularity] in
lemma location_coord (c : Fin (i+1)) (x : X) :
    coordinate hi c (P.location x) = P.mass c x := by
  cases c using Fin.lastCases with
  | last =>
    have a := coord_sum hi (P.location x)
    have b := P.mass_total x
    rw [Fin.sum_univ_castSucc] at a b
    simp only [P.location_first] at a
    exact add_left_cancel (a.trans b.symm)
  | cast j => exact P.location_first hi j x

end FiniteOrderTools.FiniteGerms.Fast.Grid.Partition
