import Peak.LData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The dyadic scales and the exact telescoping identity for all real inputs. -/

namespace Peak.Layer

theorem level_pos (j : ℕ) : 0 < level j :=
  pow_pos (by norm_num : (0:ℝ) < 1/2) _

theorem level_le (j : ℕ) : level j ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem level_antitone : Antitone level :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

theorem level_succ (j : ℕ) : 2 * level (j+1) = level j := by
  unfold level
  rw [pow_succ]
  ring

theorem hat_zero (x : ℝ) : hat 0 x = rise 0 x := by simp [hat]

theorem hat_succ (j : ℕ) (x : ℝ) : hat (j+1) x = rise (j+1) x - rise j x := by
  simp [hat]

theorem hat_telescope (q : ℕ) (x : ℝ) :
    (∑ j : Fin (q+1), hat j.val x) = rise q x := by
  induction q with
  | zero => simp [hat_zero]
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, hat_succ, add_sub_cancel]

end Peak.Layer
