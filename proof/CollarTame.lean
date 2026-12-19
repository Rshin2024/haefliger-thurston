import CollarRescale
import RapidEstimate

/-!
# Polynomial cost of transporting all factor entries

The only input in this file is the composition estimate for a general
smooth conjugation. Both varying charts have already been constructed.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid

def Tame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :=
  ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ g h : Diff E, gauge h 1 ≤ 1 →
    gauge (g*h*g⁻¹) n ≤ K * (1 + gauge g (n+1) + gauge g⁻¹ (n+1))^(n+2) * gauge h n

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {C : ℝ} (hC : 2 ≤ C)

lemma chart_growth (n : ℕ) :
    ∃ p : Budget, ∀ b : Param,
      1 + gauge (squeeze E hC (half b)) n + gauge (squeeze E hC (half b))⁻¹ n ≤ p.val b := by
  obtain ⟨K,d,hK,h⟩ := polynomial E hC n
  let p : Budget := ⟨K*2^d,d,one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num))⟩
  have e (b : Param) : K * (half b).val⁻¹^d = p.val b := by
    rw [half_power, Budget.val]; change K * (2^d * b.val⁻¹^d) = K*2^d*b.val⁻¹^d
    rw [mul_assoc]
  refine ⟨((Budget.constant 1).sum p).sum p,fun b => ?_⟩
  obtain ⟨x,y⟩ := h (half b)
  rw [e] at x y
  exact (add_le_add ((add_le_add (Budget.constant_le _ _) x).trans (Budget.sum_le ..)) y).trans
    (Budget.sum_le ..)

theorem return_budget (ht : Tame E) (n : ℕ) :
    ∃ p : Budget, ∀ r : Radius, ∀ b : Param, ∀ g : Diff E, gauge g 1 ≤ 1 →
      gauge (returnMap E hC r b g) n ≤ p.val b * gauge g n := by
  obtain ⟨p,hp⟩ := chart_growth (E:=E) hC (n+1)
  obtain ⟨K,hK,e⟩ := ht n
  refine ⟨(Budget.constant (2*2^n*K)).product (p.power (n+2)),?_⟩
  intro r b g hg
  rw [return_apply,Budget.product_val,Budget.power_val]
  apply (enlarge_gauge r _ n).trans
  apply (mul_le_mul_of_nonneg_left (e _ g hg) (by positivity : 0 ≤ (2:ℝ)*2^n)).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gauge_nn _ _)
  have a := gauge_nn (squeeze E hC (half b)) (n+1)
  have a' := gauge_nn (squeeze E hC (half b))⁻¹ (n+1)
  exact mul_le_mul (Budget.constant_le _ _) (pow_le_pow_left₀ (by positivity) (hp b) _)
    (by positivity) (Budget.nn ..)

theorem return_polynomial (ht : Tame E) (n : ℕ) :
    ∃ K : ℝ, ∃ d : ℕ, 1 ≤ K ∧ ∀ r : Radius, ∀ b : Param, ∀ g : Diff E, gauge g 1 ≤ 1 →
      gauge (returnMap E hC r b g) n ≤ K*b.val⁻¹^d * gauge g n := by
  obtain ⟨p,hp⟩ := return_budget hC ht n
  exact ⟨p.c,p.k,p.large,hp⟩

end HaefligerThurston.Collar
