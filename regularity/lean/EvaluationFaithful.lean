import EvaluationLaw
import HopfLaw

/-!
# Faithfulness and associativity from the finite associative BCH identity

Equality of the exponentials is tested just on coordinates, using the
formal logarithm to recover each generator.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {z : A} {n : ℕ} {ts : Terms}

lemma longer_taylor (hz : Flat C z) {m : ℕ} (hm : n ≤ m) (X : ι → A) (f : A) :
    exp (-scaled hz n X) (proj z n f) = proj z n (taylor C z m X f) := by
  rw [exp_eq_sum (show (-scaled hz n X)^m = 0 from by
    rw [←neg_one_smul ℚ (scaled hz n X),smul_pow,pow_eq_zero_of_le hm (scaled_nil hz n X),smul_zero]), LinearMap.sum_apply, taylor, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have e : (-scaled hz n X)^k = ((-1:ℚ)^k) • (scaled hz n X)^k := by
    rw [←smul_pow, neg_one_smul]
  rw [e,LinearMap.smul_apply,LinearMap.smul_apply,scaled_pow,←map_smul,←map_smul,
    smul_smul,coef,div_eq_mul_inv,mul_comm ( (-1:ℚ)^k),mul_smul_comm]

lemma scaled_faithful (hz : Flat C z) (hr : IsLeftRegular z) (P Q : ι → A)
    (h : exp (-scaled hz n P) = exp (-scaled hz n Q)) :
    Close z n (z • P) (z • Q) := by
  cases n with
  | zero => exact fun _ => Cong.zero _ _ _
  | succ n =>
    have e : Close z n (disp C z n P) (disp C z n Q) := by
      intro i
      have q := LinearMap.congr_fun h (proj z (n+1) (C.coord i))
      rw [longer_taylor hz (show n+1 ≤ n+2 by omega), longer_taylor hz (show n+1 ≤ n+2 by omega),
        proj_eq,coordinate,coordinate] at q
      exact Cong.cancel hr (Cong.uncenter q)
    have k := log_unique hz e
    exact fun i => ((k i).symm.trans (log_disp hz n n Q i)).gain

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ A] in
lemma factor (z : A) {P : ι → A} (h : ∀ i, z ∣ P i) :
    ∃ U : ι → A, P = z • U := by
  choose U hU using h
  exact ⟨U,funext hU⟩

lemma faithful (hz : Flat C z) (hr : IsLeftRegular z) {P Q : ι → A}
    (hp : ∀ i, z ∣ P i) (hq : ∀ i, z ∣ Q i)
    (h : exp (-rep hz n P) = exp (-rep hz n Q)) : Close z n P Q := by
  obtain ⟨U,rfl⟩ := factor _ hp
  obtain ⟨V,rfl⟩ := factor _ hq
  exact scaled_faithful hz hr U V h

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

def lieRep (P : L →ₗ[ℚ] (ι → A)) (hz : Flat C z)
    (hp : ∀ x y, Close z n (P ⁅x,y⁆) (vfBracket C (P x) (P y))) :
    L →ₗ⁅ℚ⁆ End z n where
  toFun x := rep hz n (P x)
  map_add' x y := by rw [map_add,rep_add]
  map_smul' c x := by rw [map_smul,rep_smul];rfl
  map_lie' {x y} := (rep_close hz (hp x y)).trans (rep_lie hz n (P x) (P y))

theorem represented_law (P : L →ₗ[ℚ] (ι → A)) (hz : Flat C z)
    (hp : ∀ x y, Close z n (P ⁅x,y⁆) (vfBracket C (P x) (P y)))
    (positive : ∀ x i, z ∣ P x i) (hb : BCH n ts) (x y : L) :
    exp (-rep hz n (P (law ts x y))) = exp (-rep hz n (P y)) * exp (-rep hz n (P x)) := by
  have e : rep hz n (P (law ts x y)) = law ts (rep hz n (P x)) (rep hz n (P y)) :=
    law_hom (lieRep P hz hp) x y ts
  obtain ⟨U,hu⟩ := factor _ (positive x)
  obtain ⟨V,hv⟩ := factor _ (positive y)
  rw [e,hu,hv]
  change exp (-law ts (scaled hz n U) (scaled hz n V)) = _
  rw [←merge_rep]
  exact (reverse_bch hb hz U V).symm

theorem associative (P : L →ₗ[ℚ] (ι → A)) (hz : Flat C z) (hr : IsLeftRegular z)
    (hp : ∀ x y, Close z n (P ⁅x,y⁆) (vfBracket C (P x) (P y)))
    (positive : ∀ x i, z ∣ P x i) (injective : ∀ x y, Close z n (P x) (P y) → x = y)
    (hb : BCH n ts) : AssociativeOn ts L := by
  intro x y w
  apply injective
  apply faithful hz hr (positive _) (positive _)
  simp only [represented_law P hz hp positive hb, mul_assoc]

namespace Poly
open Sharp Polynomial
variable {S : Submodule ℚ (ι → A)} (s : Region C S) {a N : ℕ}

lemma positive (ha : 1 ≤ a) (v : Band s a N) (i : ι) : X ∣ polynomial s a N v i :=
  dvd_trans (by simpa using pow_dvd_pow (X : A[X]) ha) (polynomial_low s v i)

theorem band_assoc (ha : 1 ≤ a) (h : BCH N ts) : AssociativeOn ts (Band s a N) :=
  associative (polynomial s a N) (flat C) isRegular_X.left (polynomial_bracket s)
    (positive s ha) (fun _ _ => polynomial_injective s) h

end Poly
end HaefligerThurston.Evaluation
