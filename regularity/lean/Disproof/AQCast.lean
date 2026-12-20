import Disproof.AManyDefs
import Mathlib.RingTheory.Localization.Module

/-! Change coefficients on finite chains and clear denominators. -/
noncomputable section
namespace HTNegative.Many

def qc {α : Type} : (α →₀ ℤ) →+ (α →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

@[simp] theorem qc_single {α : Type} (x : α) (n : ℤ) :
    qc (Finsupp.single x n) = Finsupp.single x (n : ℚ) :=
  Finsupp.mapRange_single (hf := map_zero (Int.castAddHom ℚ))

theorem qc_injective {α : Type} : Function.Injective (qc (α := α)) := by
  intro x y h
  ext a
  have he : (x a : ℚ) = (y a : ℚ) := DFunLike.congr_fun h a
  exact Int.cast_injective he

theorem qc_clear {α : Type} (x : α →₀ ℚ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ y : α →₀ ℤ, qc y = n • x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | single a q =>
    refine ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, Finsupp.single a q.num, ?_⟩
    rw [qc_single, Finsupp.smul_single, zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num]
  | add x y hx hy =>
    obtain ⟨m, hm, u, hu⟩ := hx
    obtain ⟨n, hn, v, hv⟩ := hy
    refine ⟨m*n, mul_ne_zero hm hn, n • u + m • v, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hu, hv, smul_add, ← mul_smul, ← mul_smul, mul_comm n m]

theorem q_independent {V : Type} [AddCommGroup V] [Module ℚ V] {v : Branch → V}
    (h : LinearIndependent ℤ v) : LinearIndependent ℚ v :=
  (LinearIndependent.iff_fractionRing ℤ ℚ).mp h

end HTNegative.Many
