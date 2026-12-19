import KoszulEuler

/-! The actual complex with polynomial Koszul differential admits
a direct filling of all positive-weight cycles. -/
noncomputable section
namespace HaefligerThurston.Koszul.Coordinates
open MvPolynomial TensorProduct ExteriorAlgebra
variable {R L I : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [DecidableEq I] [Fintype I] (C : Coordinates R L I)

def d : Module.End R (Terms R L I) := ∑ i, C.delta i
def h : Module.End R (Terms R L I) := ∑ i, C.insert i

lemma euler (v : E R L) (p : MvPolynomial I R) :
    C.d (C.h (v ⊗ₜ[R] p)) + C.h (C.d (v ⊗ₜ[R] p)) =
      v ⊗ₜ[R] polyCount p + C.extCount v ⊗ₜ[R] p := by
  let t := v ⊗ₜ[R] p
  have e :
      (∑ i, ∑ j, (C.delta i (C.insert j t) + C.insert j (C.delta i t))) =
        v ⊗ₜ[R] polyCount p + C.extCount v ⊗ₜ[R] p := by
    simp only [t,double,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_add_distrib,polyCount,extCount,tmul_sum,sum_tmul]
  rw [← e]
  simp only [d,h,LinearMap.sum_apply,map_sum,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma total (a b : List I) (v : E R L) (hv : ∀ i, C.low i v = 0) :
    C.d (C.h (C.wedge a v ⊗ₜ[R] symbol R b)) + C.h (C.d (C.wedge a v ⊗ₜ[R] symbol R b)) =
      (a.length+b.length) • (C.wedge a v ⊗ₜ[R] symbol R b) := by
  rw [euler, count_symbols, count_wedge _ _ hv,add_smul,add_comm]
  simp only [← Nat.cast_smul_eq_nsmul R, tmul_smul, smul_tmul']

def weight (w : ℕ) := Submodule.span R {z : Terms R L I | ∃ a b : List I, ∃ v : E R L,
  (∀ i, C.low i v = 0) ∧ a.length+b.length=w ∧ z = C.wedge a v ⊗ₜ[R] symbol R b}

lemma on_weight {w : ℕ} {z : Terms R L I} (hz : z ∈ C.weight w) :
    C.d (C.h z) + C.h (C.d z) = w • z := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨a,b,v,hv,rfl,rfl⟩ := h
    exact C.total a b v hv
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,smul_add,←hx,←hy]
    abel
  | smul t x _ hx =>
    rw [map_smul,map_smul,map_smul,map_smul,←smul_add,hx, smul_comm]

theorem fill [Algebra ℚ R] {w : ℕ} (hw : 0 < w) {z : Terms R L I}
    (hz : z ∈ C.weight w) (hc : C.d z = 0) :
    C.d ((algebraMap ℚ R (w:ℚ)⁻¹) • C.h z) = z := by
  have e := C.on_weight hz
  rw [hc,map_zero,add_zero,← Nat.cast_smul_eq_nsmul R] at e
  have hw' : (w:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  rw [map_smul,e,smul_smul, ←map_natCast (algebraMap ℚ R),← map_mul,
    inv_mul_cancel₀ hw',map_one,one_smul]

end HaefligerThurston.Koszul.Coordinates
