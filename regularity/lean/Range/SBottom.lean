import Range.SBottomPoints
import Range.SBottomCoeff
import Range.SCubeSupport
import Range.TCell
import Range.TNorm

/-! The sole full-color bottom word, its coefficient, and its normalized cell. -/
noncomputable section
namespace HTRange.S

variable {p B : ℕ}

private theorem bool_at {v : Fin (p+1) → Addr p}
    (h : coeff (List.ofFn v) (Q B p) ≠ 0) (j : Fin (p+1)) :
    (v j).1 = 0 ∧ ∀ i, (v j).2 i ≤ 1 :=
  Q_bool _ h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

/-- A nonzero lower-cube word other than the staircase omits a corner. -/
theorem Q_stair_or_skips (v : Fin (p+1) → Addr p)
    (h : coeff (List.ofFn v) (Q B p) ≠ 0) :
    v = stair p ∨ ∃ c, ∀ i, leading (v i).2 ≠ c := by
  induction p with
  | zero =>
    left
    funext i
    exact Prod.ext (bool_at h i).1 (funext fun j => Fin.elim0 j)
  | succ p ih =>
    obtain ⟨hz, k, e, w, he, hw, hv⟩ := coeff_Q_succ h
    have head : leading (v 0).2 = 0 := by
      rw [hz]
      exact leading_zero _
    have dig (j : Fin (p+1)) : (v j.succ).2 k = e := by
      rw [hv]
      simp only [ins, Fin.insertNth_apply_same, (bool_at hw j).1, pow_zero, mul_one]
    by_cases he0 : e = 0
    · right
      refine ⟨Fin.last (p+1), fun i => leading_ne_last_of_zero _ k ?_⟩
      cases i using Fin.cases with
      | zero => rw [hz]; rfl
      | succ j => exact (dig j).trans he0
    have he1 : e = 1 := by omega
    by_cases hk : k = 0
    · subst k
      rcases ih w hw with hst | ⟨c,hc⟩
      · left
        subst w
        funext i
        cases i using Fin.cases with
        | zero => exact hz.trans (stair_zero _).symm
        | succ j => rw [hv, he1, ins_stair]
      · right
        refine ⟨c.succ, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero => rw [head]; exact (Fin.succ_ne_zero _).symm
        | succ j =>
          rw [hv, he1]
          simp only [ins, (bool_at hw j).1, pow_zero, one_mul, Fin.insertNth_zero',
            leading_cons]
          exact (Fin.succ_injective _).ne (hc j)
    · right
      refine ⟨k.castSucc, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [head]
        exact fun h' => hk (Fin.ext (congrArg (@Fin.val (p+2)) h'.symm))
      | succ j => exact leading_ne_castSucc_of_one _ k ((dig j).trans he1)

/-- Dichotomy used before restricting the initial input to the bottom. -/
theorem coeff_Q_cases (v : Fin (p+1) → Addr p)
    (h : coeff (List.ofFn v) (Q B p) ≠ 0) :
    (v = stair p ∧ coeff (List.ofFn v) (Q B p) = 1) ∨
      ∃ c, ∀ i, (point B (v i)).val c = 0 := by
  rcases Q_stair_or_skips v h with rfl | ⟨c,hc⟩
  · exact Or.inl ⟨rfl, coeff_Q_stair _ _⟩
  · right
    refine ⟨c, ?_⟩
    intro i
    rw [point_corner_addr _ (bool_at h i)]
    exact Pi.single_eq_of_ne (hc i).symm _

/-- The normalized bottom uses the staircase itself, based at the zero address. -/
def stair_shape (p B : ℕ) (hB : 2 ≤ B) : Cell p B p :=
  Cell.mk (stair p) (Nat.le_succ _)
    (anchor_eq_zero_of_eq_zero (by omega) _ (v := 0) (stair_zero p))
    (fun i => by rw [stair_time]; exact zero_le_one)
    (fun i j => (stair_bool i j).trans (by omega))

@[simp] theorem stair_shape_V (p B : ℕ) (hB : 2 ≤ B) :
    (stair_shape p B hB).V = stair p := rfl

theorem stair_mem (p B : ℕ) (hB : 2 ≤ B) :
    (0 : Addr p) ∈ (stair_shape p B hB).val.slots := by
  refine ⟨fun _ => Nat.zero_le _, ?_⟩
  change ∀ v, Legal B (join B 0 (stair p v))
  intro v j
  rw [zero_join, stair_time, pow_zero]
  exact stair_bool _ _

end HTRange.S

