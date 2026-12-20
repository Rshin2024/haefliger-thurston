import KoszulRules

/-! Counting translation slots and derivative symbols by two Euler
operators. Lists may contain repeated indices. -/
noncomputable section
namespace HaefligerThurston.Koszul
open MvPolynomial TensorProduct ExteriorAlgebra
variable {R L I : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [DecidableEq I] [Fintype I]

def polyCount (p : MvPolynomial I R) := ∑ i, X i * pderiv i p

lemma poly_step (j : I) (p : MvPolynomial I R) :
    polyCount (X j * p) = X j * p + X j * polyCount p := by
  have eq (i : I) : (X i * pderiv i (X j * p)) =
      (if i=j then X j*p else 0) + X j * (X i * pderiv i p) := by
    rw [pderiv_mul,mul_add,mul_left_comm (X i) (X j)]
    by_cases h : i=j
    · subst j; simp
    · rw [pderiv_X_of_ne (Ne.symm h),zero_mul,mul_zero,ite_eq_right h]
  unfold polyCount
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),Finset.mul_sum]

def symbol (R : Type) [CommRing R] (l : List I) : MvPolynomial I R :=
  (l.map X).prod

omit [DecidableEq I] [Fintype I] in
lemma symbol_cons (j : I) (l : List I) :
    symbol R (j::l) = X j * symbol R l := by simp [symbol]

lemma count_symbols (l : List I) : polyCount (symbol R l) = l.length • symbol R l := by
  induction l with
  | nil => simp [symbol,polyCount]
  | cons j l h =>
    rw [symbol_cons,poly_step,h,List.length_cons,succ_nsmul,mul_smul_comm,add_comm]

namespace Coordinates
variable (C : Coordinates R L I)
def extCount (v : E R L) := ∑ i, C.up i (C.low i v)
def wedge (l : List I) (v : E R L) := (l.map (fun i => ι R (C.e i))).prod * v

omit [Fintype I] in
lemma wedge_cons (j : I) (l : List I) (v : E R L) :
    C.wedge (j::l) v = C.up j (C.wedge l v) := by simp [wedge,up,mul_assoc]

omit [Fintype I] in
lemma change_order (i j : I) (v : E R L) :
    C.up i (C.up j v) = -C.up j (C.up i v) := by
  simp only [up,LinearMap.mulLeft_apply, ←mul_assoc]
  rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R:=R) (C.e i) (C.e j)),neg_mul]

lemma ext_step (j : I) (v : E R L) :
    C.extCount (C.up j v) = C.up j v + C.up j (C.extCount v) := by
  have eq (i : I) : C.up i (C.low i (C.up j v)) =
      (if i=j then C.up j v else 0) + C.up j (C.up i (C.low i v)) := by
    rw [low_up,map_sub,change_order,sub_neg_eq_add]
    split <;> simp_all
  unfold extCount
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),map_sum]

lemma count_wedge (l : List I) {v : E R L} (hv : ∀ i, C.low i v = 0) :
    C.extCount (C.wedge l v) = l.length • C.wedge l v := by
  induction l with
  | nil => simp [wedge,extCount,hv]
  | cons j l h =>
    rw [wedge_cons,ext_step,h,List.length_cons,succ_nsmul,map_nsmul,add_comm]

end Coordinates
end HaefligerThurston.Koszul
