import GermFiber
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Orientation of an invertible real linear map

Choose one orientation-reversing linear map if such a map exists.
Only the sign of the moving frame determines whether that fixed
coordinate change or the identity is used.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology Classical
open Filter

abbrev G (n : ℕ) := Geometric.GL (Model n)

variable {n : ℕ}

def det (A : G n) : ℝ := A.val.det
def Positive (A : G n) : Prop := 0 < det A

lemma det_one (n : ℕ) : det (1:G n) = 1 := LinearMap.det_id
lemma det_mul (a b : G n) : det (a*b) = det a * det b :=
  LinearMap.det_comp a.val.toLinearMap b.val.toLinearMap

lemma det_ne_zero (a : G n) : det a ≠ 0 :=
  (LinearEquiv.isUnit_det' (ContinuousLinearEquiv.ofUnit a).toLinearEquiv).ne_zero

lemma det_cont (n : ℕ) : Continuous (det (n:=n)) :=
  ContinuousLinearMap.continuous_det.comp Units.continuous_val

lemma positive_one (n : ℕ) : Positive (1:G n) := by rw [Positive,det_one]; exact zero_lt_one

lemma Positive.mul {a b : G n} (ha : Positive a) (hb : Positive b) :
    Positive (a*b) := by rw [Positive,det_mul]; exact mul_pos ha hb

lemma positive_inv (a : G n) : Positive a⁻¹ ↔ Positive a := by
  have h : det a⁻¹ * det a = 1 := by rw [← det_mul,inv_mul_cancel,det_one]
  unfold Positive
  rw [eq_inv_of_mul_eq_one_left h,inv_pos]

lemma positive_mul {a : G n} (ha : Positive a) (b : G n) :
    Positive (a*b) ↔ Positive b := by
  unfold Positive
  rw [det_mul,mul_pos_iff_of_pos_left ha]

lemma positive_iff_mul (a b : G n) :
    Positive (a*b) ↔ (Positive a ↔ Positive b) := by
  unfold Positive
  rw [det_mul,mul_pos_iff]
  have ea := det_ne_zero a
  have eb := det_ne_zero b
  rcases lt_or_gt_of_ne ea with ha|ha <;> rcases lt_or_gt_of_ne eb with hb|hb <;>
    simp [ha,hb,ha.not_gt,hb.not_gt]

def preserving (n : ℕ) : Subgroup (G n) where
  carrier := {a | Positive a}
  one_mem' := positive_one n
  mul_mem' := Positive.mul
  inv_mem' := fun {a} h => (positive_inv a).mpr h

lemma positive_clopen (n : ℕ) : IsClopen {a : G n | Positive a} := by
  refine ⟨?_,isOpen_lt continuous_const (det_cont n)⟩
  have e : {a : G n | Positive a} = {a | 0 ≤ det a} := by
    ext a
    change 0 < det a ↔ 0 ≤ det a
    exact ⟨fun h => le_of_lt h,fun h => lt_of_le_of_ne h (det_ne_zero a).symm⟩
  rw [e]
  exact isClosed_le continuous_const (det_cont n)

def change (a : G n) : G n :=
  if h : ¬Positive a then (show ∃ b : G n, ¬Positive b from ⟨a,h⟩).choose else 1

lemma change_pos {a : G n} (ha : Positive a) : change a = 1 := by
  rw [change,dite_eq_right (not_not.mpr ha)]

lemma positive_change (a : G n) : Positive (change a) ↔ Positive a := by
  by_cases h : Positive a
  · rw [change_pos h]
    exact iff_of_true (positive_one _) h
  rw [change,dite_eq_left h]
  exact iff_of_false (show ∃ b : G n, ¬Positive b from ⟨a,h⟩).choose_spec h

lemma change_mul_pos (a : G n) : Positive (change a * a) :=
  (positive_iff_mul _ _).mpr (positive_change a)

lemma change_eq {a b : G n} (e : Positive a ↔ Positive b) : change a = change b := by
  by_cases h : Positive a
  · rw [change_pos h,change_pos (e.mp h)]
  rw [change,change,dite_eq_left h,dite_eq_left (mt e.mpr h)]

lemma change_local (a : G n) : ∀ᶠ b in 𝓝 a, change b = change a := by
  by_cases h : Positive a
  · filter_upwards [(positive_clopen n).isOpen.mem_nhds h] with b hb
    exact change_eq (iff_of_true hb h)
  filter_upwards [(positive_clopen n).isClosed.isOpen_compl.mem_nhds h] with b hb
  exact change_eq (iff_of_false hb h)

lemma change_after (a b : G n) : change (a * change b) = change (a*b) := by
  apply change_eq
  rw [positive_iff_mul,positive_iff_mul,positive_change]

end HaefligerThurston.Geometric.Plus
