import FiniteCritical.CalculusCompressWord
import FiniteCritical.PackShift

/-!
# Initial reduction of the radius and its fixed entry

The conjugated input lies in the quarter ball. Its ratio with the
original input is a single commutator, with fixed first entry.
-/

noncomputable section
namespace Critical.Calculus

open Equiv Metric Set
open scoped ContDiff commutatorElement

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (r : ℕ)

/-- A single change of coordinates and one linear bound work for every
input of size at most one. The radius factor is any fixed number in (0,1]. -/
theorem initialDilation {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ (g : Perm E) (C : ℝ), Actor 2 g ∧ 1 ≤ C ∧
      (∀ x ∈ closedBall (0:E) 1, g x = c • x) ∧
      ∀ a : ℝ, a ≤ 1 → ∀ Y : Perm E, Small r 1 a Y →
        Small r c (C*a) (g*Y*g⁻¹) := by
  obtain ⟨g,hg,hb,hc₀,hout⟩ := Pack.smooth_contraction hc hc' (0:E) zero_lt_one
  have ha : Actor 2 g := ⟨by simpa only [Shift.Supported,one_add_one_eq_two] using hout,hg,hb⟩
  have hx : ∀ x ∈ closedBall (0:E) 1, g x = c • x := by
    intro x h
    simp [hc₀ x h]
  have hm : MapsTo g (closedBall (0:E) 1) (closedBall 0 c) := by
    intro x h
    rw [mem_closedBall_zero_iff,hx x h,norm_smul,Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.mp h)
  obtain ⟨C,hC,k⟩ := small_image r ha hm
  exact ⟨g,C,ha,hC,hx,k⟩

theorem initialBracket :
    ∃ (A : Perm E) (C : ℝ), Actor 2 A ∧ 1 ≤ C ∧
      ∀ a : ℝ, a ≤ 1 → ∀ Y : Perm E, Small r 1 a Y →
        ∃ H : Perm E, Small r (1/4) (C*a) H ∧ Y = ⁅A,H⁆ * H := by
  obtain ⟨g,C,hg,hC,_,h⟩ :=
    initialDilation E r (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  refine ⟨g⁻¹,C,hg.inv,hC,?_⟩
  intro a ha Y hY
  refine ⟨_,h a ha Y hY,?_⟩
  simp [commutatorElement_def,mul_assoc]

theorem initialAdmissible :
    ∃ (A : Perm E) (C : ℝ), Actor 2 A ∧ 1 ≤ C ∧
      ∀ a : ℝ, a ≤ 1 → ∀ Y : Perm E, Small r 1 a Y →
        ∃ H : Perm E, Small r (1/4) (C*a) H ∧
          Word.Rep (Small r 2 (C*a)) [A] 1 (Y * H⁻¹) := by
  obtain ⟨A,C,hA,hC,h⟩ := initialBracket E r
  refine ⟨A,C,hA,hC,?_⟩
  intro a ha Y hY
  obtain ⟨H,hH,hEq⟩ := h a ha Y hY
  refine ⟨H,hH,?_⟩
  rw [hEq,mul_inv_cancel_right]
  exact Word.Entry.rep (.inr (.inl ⟨List.mem_singleton_self _, hH.mono (by norm_num) le_rfl⟩))

end Critical.Calculus
