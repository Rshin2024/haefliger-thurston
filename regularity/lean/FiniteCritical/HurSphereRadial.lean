import FiniteCritical.HurFaces

/-!
The radial homotopy subtracts the same amount from every barycentric
coordinate, stopping at the first zero. Its denominator stays at least
one half, including at the barycenter and throughout the homotopy.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace Radial

def least (t : S k) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty t.val

lemma least_le (t : S k) (i : Fin (k+1)) : least t ≤ t.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma least_nn (t : S k) : 0 ≤ least t :=
  Finset.le_inf' _ _ (fun i _ => t.property.1 i)

lemma least_eq (t : S k) : ∃ i, least t = t.val i := by
  obtain ⟨i,_,e⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k+1))) t.val
  exact ⟨i,e⟩

lemma least_cont (k : ℕ) : Continuous (least (k := k)) :=
  Continuous.finset_inf'_apply (f := fun i (t : S k) => t.val i)
    Finset.univ_nonempty (fun i _ => (continuous_apply i).comp continuous_subtype_val)

def share (r : I) (k : ℕ) : ℝ := ((1-r.val)/2)/((k:ℝ)+1)

lemma count_pos (k : ℕ) : 0 < (k:ℝ)+1 := by positivity

lemma share_nn (r : I) (k : ℕ) : 0 ≤ share r k :=
  div_nonneg (div_nonneg (sub_nonneg.mpr r.property.2) (by norm_num)) (count_pos k).le

lemma share_mul (r : I) (k : ℕ) : ((k:ℝ)+1)*share r k = (1-r.val)/2 :=
  mul_div_cancel₀ _ (count_pos k).ne'

def cut (w : I × S k) := min (share w.1 k) (least w.2)

lemma cut_cont (k : ℕ) : Continuous (cut (k:=k)) := by
  have c : Continuous (fun w : I × S k => share w.1 k) :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const _).div_const _)
  exact c.min ((least_cont k).comp continuous_snd)

lemma cut_nn (w : I × S k) : 0 ≤ cut w := le_min (share_nn _ _) (least_nn _)

lemma cut_le (w : I × S k) (i : Fin (k+1)) : cut w ≤ w.2.val i :=
  (min_le_right _ _).trans (least_le _ _)

lemma cut_zero (r : I) {t : S k} (h : Rim t) : cut (r,t) = 0 := by
  obtain ⟨i,hi⟩ := h
  exact le_antisymm ((cut_le _ i).trans_eq hi) (cut_nn _)

def used (w : I × S k) := ((k:ℝ)+1)*cut w

lemma used_cont (k : ℕ) : Continuous (used (k:=k)) := continuous_const.mul (cut_cont k)

lemma used_nn (w : I × S k) : 0 ≤ used w :=
  mul_nonneg (count_pos _).le (cut_nn _)

lemma used_cap (w : I × S k) : used w ≤ (1-w.1.val)/2 :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) (count_pos k).le).trans_eq (share_mul _ _)

lemma spare (w : I × S k) : 0 < 1-used w := by
  linarith [used_cap w,w.1.property.1]

def coord (w : I × S k) (i : Fin (k+1)) := (w.2.val i-cut w)/(1-used w)

lemma coord_sum (w : I × S k) : ∑ i, coord w i = 1 := by
  simp only [coord,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,
    w.2.property.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (spare w).ne'

lemma coord_cont (k : ℕ) : Continuous (coord (k:=k)) := by
  apply continuous_pi
  intro i
  have c : Continuous (fun w : I × S k => w.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact (c.sub (cut_cont k)).div (continuous_const.sub (used_cont k)) (fun w => (spare w).ne')

def push (k : ℕ) : C(I × S k,S k) :=
  ⟨fun w => ⟨coord w,fun i => div_nonneg (sub_nonneg.mpr (cut_le w i)) (spare _).le,
    coord_sum w⟩,(coord_cont k).subtype_mk _⟩

lemma push_of_zero (w : I × S k) (h : cut w = 0) : push k w = w.2 := by
  apply Subtype.ext
  funext i
  change coord w i = _
  simp [coord,used,h]

lemma push_one (t : S k) : push k (1,t) = t := by
  apply push_of_zero
  change min (((1-(1:ℝ))/2)/((k:ℝ)+1)) (least t) = 0
  simp [min_eq_left (least_nn t)]

lemma push_rim (r : I) {t : S k} (h : Rim t) : push k (r,t) = t :=
  push_of_zero _ (cut_zero _ h)

lemma push_boundary (w : I × S k) (h : cut w = least w.2) : Rim (push k w) := by
  obtain ⟨i,e⟩ := least_eq w.2
  refine ⟨i,?_⟩
  change coord w i = _
  rw [coord,h,e,sub_self,zero_div]

end Radial

end FiniteOrderTools.Hur

