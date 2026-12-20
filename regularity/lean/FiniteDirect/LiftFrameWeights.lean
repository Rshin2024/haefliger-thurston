import FiniteDirect.Order
import FiniteDirect.FrameData
import FiniteCritical.HurFaces

/-! Barycentric coordinates for appending one final vertex in a fat nerve. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval
open Hur
variable {m : ℕ}

def weights (t : S m) (u : I) : S (m+1) :=
  ⟨Fin.snoc (α := fun _ => ℝ) (fun i : IX m => (1-u.val)*t.val i) u.val,by
      intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact u.property.1
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact mul_nonneg (sub_nonneg.mpr u.property.2) (t.property.1 j),
    by
      rw [Fin.sum_univ_castSucc,Fin.snoc_last]
      simp only [Fin.snoc_castSucc,← Finset.mul_sum,t.property.2,mul_one,sub_add_cancel]⟩

omit [FiniteDirect.Regularity] in
@[simp] lemma weights_first (t : S m) (u : I) (i : IX m) :
    (weights t u).val i.castSucc = (1-u.val)*t.val i := by simp only [weights,Fin.snoc_castSucc]

omit [FiniteDirect.Regularity] in
@[simp] lemma weights_last (t : S m) (u : I) :
    (weights t u).val (Fin.last (m+1)) = u.val := by simp only [weights,Fin.snoc_last]

omit [FiniteDirect.Regularity] in
lemma weights_cont (m : ℕ) : Continuous (fun p : S m × I => weights p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_const.sub continuous_snd.subtype_val).mul
      ((continuous_apply j).comp continuous_fst.subtype_val)

omit [FiniteDirect.Regularity] in
lemma weights_zero (t : S m) : weights t 0 = insert (Fin.last (m+1)) t := by
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last => rw [weights_last,insert_zero]; rfl
  | cast i =>
    have e := insert_other (Fin.last (m+1)) t i
    rw [Fin.succAbove_last] at e
    rw [weights_first,e]
    simp

omit [FiniteDirect.Regularity] in
lemma raised_last (i : IX (m+1)) :
    i.castSucc.succAbove (Fin.last (m+1)) = Fin.last (m+2) := by
  rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)]
  rfl

omit [FiniteDirect.Regularity] in
lemma weights_face (i : IX (m+1)) (t : S m) (u : I) :
    weights (insert i t) u = insert i.castSucc (weights t u) := by
  apply Subtype.ext
  funext j
  cases j using Fin.lastCases with
  | last =>
    have h := insert_other i.castSucc (weights t u) (Fin.last (m+1))
    rw [raised_last] at h
    rw [weights_last,h,weights_last]
  | cast j =>
    rw [weights_first]
    cases j using Fin.succAboveCases i
    · rw [insert_zero,insert_zero,mul_zero]
    · rw [←Fin.castSucc_succAbove_castSucc,insert_other,insert_other,weights_first]

end FiniteOrderTools.FiniteGerms.LiftFrame
