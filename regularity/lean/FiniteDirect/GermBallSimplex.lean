import FiniteDirect.Order
import FiniteDirect.GermBallRadial

/-!
# The simplex as a sublevel set

Subtract the last barycentric coordinate to obtain k+1 free coordinates.
After subtracting the minimum, distributing the missing mass equally over
all k+2 entries is exactly the inverse operation. The missing mass vanishes
precisely on the rim.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Radial
open Hur Points.Coordinates

variable {k : ℕ}

def project (t : S (k+1)) : Model (k+1) :=
  WithLp.toLp 2 fun j : Fin (k+1) => t.val j.castSucc - t.val (Fin.last (k+1))

omit [FiniteDirect.Regularity] in
lemma project_cont (k : ℕ) : Continuous (project (k:=k)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (k+1) => ℝ)).comp
  apply continuous_pi
  intro j
  exact ((continuous_apply _).comp continuous_subtype_val).sub
    ((continuous_apply _).comp continuous_subtype_val)

omit [FiniteDirect.Regularity] in
lemma raw_project (t : S (k+1)) (j : Fin (k+2)) :
    raw (Nat.lt_succ_self k) (project t) j = t.val j - t.val (Fin.last (k+1)) := by
  cases j using Fin.lastCases with
  | last => rw [end_zero,sub_self]
  | cast j => rw [first]; rfl

omit [FiniteDirect.Regularity] in
lemma count_pos (k : ℕ) : (0 : ℝ) < Fintype.card (Fin (k+2)) := by
  exact_mod_cast Fintype.card_pos

def offset (z : Model (k+1)) := (1 - radius z) / (Fintype.card (Fin (k+2)) : ℝ)

def restore (z : Model (k+1)) (j : Fin (k+2)) : ℝ :=
  lifted (Nat.lt_succ_self k) z j + offset z

omit [FiniteDirect.Regularity] in
lemma restore_sum (z : Model (k+1)) : ∑ j, restore z j = 1 := by
  unfold restore offset
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ (count_pos k).ne']
  exact add_sub_cancel _ _

omit [FiniteDirect.Regularity] in
lemma restore_project (t : S (k+1)) : restore (project t) = t.val := by
  let c := t.val (Fin.last (k+1)) + minimum (Nat.lt_succ_self k) (project t)
  have e (j : Fin (k+2)) : lifted (Nat.lt_succ_self k) (project t) j + c = t.val j := by
    unfold lifted c
    rw [raw_project,sub_sub,sub_add_cancel]
  have h : 1 = radius (project t) + (Fintype.card (Fin (k+2)) : ℝ) * c := by
    calc
      _ = ∑ j, t.val j := t.property.2.symm
      _ = ∑ j, (lifted (Nat.lt_succ_self k) (project t) j + c) :=
        Finset.sum_congr rfl (fun j _ => (e j).symm)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rfl
  have he : offset (project t) = c := by
    apply (div_eq_iff (count_pos k).ne').mpr
    rw [mul_comm c]
    exact sub_eq_iff_eq_add'.mpr h
  funext j
  rw [restore,he,e]

omit [FiniteDirect.Regularity] in
lemma offset_project_nonneg (t : S (k+1)) : 0 ≤ offset (project t) := by
  obtain ⟨i,hi⟩ := vanishes (Nat.lt_succ_self k) (project t)
  have h := congrFun (restore_project t) i
  rw [restore,hi,zero_add] at h
  exact (t.property.1 i).trans_eq h.symm

omit [FiniteDirect.Regularity] in
lemma radius_project_le (t : S (k+1)) : radius (project t) ≤ 1 :=
  sub_nonneg.mp (by
    have h := (le_div_iff₀ (count_pos k)).mp (offset_project_nonneg t)
    rwa [zero_mul] at h)

omit [FiniteDirect.Regularity] in
lemma rim_iff_radius (t : S (k+1)) : Rim t ↔ radius (project t) = 1 := by
  have ho : offset (project t) = 0 ↔ radius (project t) = 1 := by
    unfold offset
    rw [div_eq_zero_iff,or_iff_left (count_pos k).ne',sub_eq_zero,eq_comm]
  rw [← ho]
  constructor
  · rintro ⟨j,hj⟩
    have he := (congrFun (restore_project t) j).trans hj
    exact le_antisymm ((le_add_of_nonneg_left
      (lifted_nonneg (Nat.lt_succ_self k) (project t) j)).trans_eq he)
      (offset_project_nonneg t)
  · intro h
    obtain ⟨j,hj⟩ := vanishes (Nat.lt_succ_self k) (project t)
    refine ⟨j,(congrFun (restore_project t) j).symm.trans ?_⟩
    rw [restore,hj,h,add_zero]

def restorePoint (z : Model (k+1)) (hz : radius z ≤ 1) : S (k+1) :=
  ⟨restore z,fun j => add_nonneg (lifted_nonneg (Nat.lt_succ_self k) z j)
    (div_nonneg (sub_nonneg.mpr hz) (count_pos k).le),restore_sum z⟩

omit [FiniteDirect.Regularity] in
lemma project_restorePoint (z : Model (k+1)) (hz : radius z ≤ 1) :
    project (restorePoint z hz) = z := by
  ext j
  change restore z j.castSucc - restore z (Fin.last (k+1)) = _
  rw [restore,restore,add_sub_add_right_eq_sub,lifted,lifted,sub_sub_sub_cancel_right,
    first,end_zero,sub_zero]
  rfl

end FiniteOrderTools.FiniteGerms.Radial
