import EvaluationPolynomial
import HopfInput
/-!
# Passing between the genuine Laurent filtration and polynomials

Only nonnegative grades occur in the relevant bands. On that part, packing
a finite Laurent vector into a polynomial vector preserves the bracket.
Upper masks become equality modulo a power of the independent variable.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Sharp WeightedCE WeightedCE.Grading Polynomial
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {D : Chart ι A} {S : Submodule ℚ (ι → A)} {z w : A}

lemma scale_pair (hz : Flat D z) (hw : Flat D w) (P Q : ι → A) :
    vfBracket D (z • P) (w • Q) = (z*w) • vfBracket D P Q := by
  funext i
  simp only [vfBracket, Pi.smul_apply, smul_eq_mul, act_mulfield, act_const hw, act_const hz]
  ring

lemma Close.bracket {P Q U V : ι → A} {n : ℕ} (hz : Flat D z)
    (h : Close z n P Q) (k : Close z n U V) :
    Close z n (vfBracket D P U) (vfBracket D Q V) := by
  intro i
  rw [vfBracket, vfBracket]
  exact (op_close hz h 1 (k i)).sub (op_close hz k 1 (h i))

namespace Poly
variable (s : Region D S)

def toTerm (S : Submodule ℚ (ι → A)) (i : ℤ) : S →ₗ[ℚ] (ι → A[X]) where
  toFun u j := C (u.val j) * X^i.toNat
  map_add' u v := by funext j; simp [add_mul]
  map_smul' q u := by
    funext j
    change C (q • u.val j) * X^i.toNat = q • (C (u.val j) * X^i.toNat)
    rw [map_rat_smul,smul_mul_assoc]

def pack : Laurent s →ₗ[ℚ] (ι → A[X]) := Finsupp.lsum ℚ (toTerm S)

lemma pack_pure (i : ℤ) (u : S) (j : ι) :
    pack s (Laurent.pure s i u) j = C (u.val j) * X^i.toNat := by
  change (Finsupp.lsum ℚ (toTerm S) (Finsupp.single i u)) j = _
  rw [Finsupp.lsum_single];rfl

lemma pack_form (i : ℤ) (u : S) :
    pack s (Laurent.pure s i u)  = ((X : A[X])^i.toNat) • ((embed D).hom ∘ u.val) := by
  funext j
  rw [pack_pure, mul_comm];rfl

def index (i : ℤ) : Laurent s →ₗ[ℚ] S := Finsupp.lapply i

lemma index_pure (i j : ℤ) (u : S) :
    index s j (Laurent.pure s i u) = if i=j then u else 0 :=
  Finsupp.single_apply

lemma index_ext {x y : Laurent s} (h : ∀ i, index s i x = index s i y) : x = y :=
  Finsupp.ext h

variable {a N : ℤ} {x y : Laurent s}

lemma index_low (hx : x ∈ (Laurent.grading s).lower a) {j : ℤ} (hj : j < a) :
    index s j x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk,⟨u,rfl⟩⟩ := hx
    rw [index_pure,ite_eq_right (by omega)]
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]

lemma index_mask (N j : ℤ) (x : Laurent s) :
    index s j ((Laurent.grading s).mask N x) =
      if j<N then index s j x else 0 := by
  induction x using Laurent.induction s with
  | zero => simp
  | add x y h k => rw [map_add,map_add,h,k,map_add];split <;> simp
  | one i u =>
    have e : (Laurent.grading s).mask N (Laurent.pure s i u) =
        if i<N then Laurent.pure s i u else 0 :=
      mask_pure N (⟨i,_,⟨u,rfl⟩⟩ : Slot (Laurent.grading s))
    rw [e]
    by_cases h : i=j
    · subst j; split <;> simp
    · have he : index s j (Laurent.pure s i u) = 0 := by rw [index_pure,ite_eq_right h]
      split_ifs <;> simp [he]

lemma pack_coeff (ha : 0 ≤ a) (hx : x ∈ (Laurent.grading s).lower a)
    (j : ι) (k : ℕ) : (pack s x j).coeff k = (index s k x).val j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,⟨u,rfl⟩⟩ := hx
    rw [pack_pure, coeff_C_mul_X_pow,index_pure]
    split_ifs with h e e
    · rfl
    · omega
    · omega
    · rfl
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add,Pi.add_apply,coeff_add,h,k,Submodule.coe_add]
  | smul _ _ _ h => simp only [map_smul,Pi.smul_apply,coeff_smul,h,Submodule.coe_smul_of_tower]

lemma pack_lie (ha : 0 ≤ a) (hx : x ∈ (Laurent.grading s).lower a)
    (hy : y ∈ (Laurent.grading s).lower a) :
    pack s ⁅x,y⁆ = vfBracket (poly D) (pack s x) (pack s y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,⟨u,rfl⟩⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj,⟨v,rfl⟩⟩ := hy
      rw [Laurent.lie_pure, pack_form, pack_form, pack_form,
        scale_pair ((flat D).pow _) ((flat D).pow _), ←(embed D).bracket, ←pow_add,
        show (i+j).toNat=i.toNat+j.toNat by omega]
      rfl
    | zero => funext j; simp [vfBracket,act]
    | add _ _ _ _ h k => rw [lie_add,map_add,map_add,h,k,vf_lin_right]
    | smul _ _ _ h => rw [lie_smul,map_smul,map_smul,h,vf_smul_right]
  | zero => funext j; simp [vfBracket,act]
  | add _ _ _ _ h k => rw [add_lie,map_add,map_add,h,k,vf_lin_left]
  | smul _ _ _ h => rw [smul_lie,map_smul,map_smul,h,vf_smul_left]

end Poly
end HaefligerThurston.Evaluation
