import FiniteDirect.GermSphereQuotientFibers

/-! Inverting the radial formula for prescribed tail mass and tail
shape. This is a pointwise reconstruction, including at zero mass. -/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace Radial
variable {b : ℝ}

def deposit (k : ℕ) (b : ℝ) := (b/2)/((k:ℝ)+1)

lemma returned (k : ℕ) (b : ℝ) : ((k:ℝ)+1)*deposit k b = b/2 :=
  mul_div_cancel₀ _ (count_pos _).ne'

lemma reserve (h : b ≤ 1) : 0 < 1-b/2 := by linarith

def inflate (u : S k) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) : S k := by
  refine ⟨fun i => (1-b/2)*u.val i + deposit k b,?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (reserve h₁).le (u.property.1 i))
      (div_nonneg (div_nonneg h₀ (by norm_num)) (count_pos k).le)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,u.property.2,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,returned,sub_add_cancel]

lemma cut_inflate (u : S k) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (a : b = 1 ∨ Rim u) :
    cut (0,inflate u h₀ h₁) = deposit k b := by
  apply le_antisymm
  · rcases a with e|⟨i,e⟩
    · apply (min_le_left _ _).trans
      change ((1-(0:ℝ))/2)/((k:ℝ)+1) ≤ (b/2)/((k:ℝ)+1)
      rw [e,sub_zero]
    refine (cut_le _ i).trans ?_
    change (1-b/2)*u.val i + deposit k b ≤ _
    rw [e,mul_zero,zero_add]
  apply le_min
  · change (b/2)/((k:ℝ)+1) ≤ ((1-(0:ℝ))/2)/((k:ℝ)+1)
    exact div_le_div_of_nonneg_right (by linarith) (count_pos k).le
  apply Finset.le_inf'
  intro i _
  exact le_add_of_nonneg_left (mul_nonneg (reserve h₁).le (u.property.1 i))

lemma used_inflate (u : S k) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (a : b = 1 ∨ Rim u) :
    used (0,inflate u h₀ h₁) = b/2 := by
  rw [used,cut_inflate u h₀ h₁ a,returned]

lemma gain_inflate (u : S k) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (a : b = 1 ∨ Rim u) :
    gain (inflate u h₀ h₁) = b := by
  rw [gain,used_inflate u h₀ h₁ a,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma core_inflate (u : S k) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (a : b = 1 ∨ Rim u) :
    core k (inflate u h₀ h₁) = u := by
  apply Subtype.ext
  funext i
  change ((1-b/2)*u.val i+deposit k b-cut (0,inflate u h₀ h₁)) /
    (1-used (0,inflate u h₀ h₁)) = u.val i
  rw [cut_inflate u h₀ h₁ a,used_inflate u h₀ h₁ a,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (reserve h₁).ne']

end Radial

end FiniteOrderTools.Hur

