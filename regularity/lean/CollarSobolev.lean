import CollarComposition
import TameConjugate

/-!
# No loss of Sobolev order on the shrinking collar

The fixed-order chart bound is polynomial in β⁻¹. A fixed third-order
smallness threshold on the factor suffices for all high orders. We
retain the simultaneous linear gauge bound for the low-order tests.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}


lemma three : (2:ℝ) ≤ 3 := by norm_num

def transport (I : Type) [Fintype I] (r : Radius) (b : Param) :=
  returnMap (Space I) three r b

theorem conjugate_budget (n : ℕ) :
    ∃ p : Budget, ∀ b : Param, ∀ h : Diff (Space I), Inside h.val 3 → gauge h 3 ≤ epsilon I →
      let k := squeeze (Space I) three (half b)
      H μ n (k*h*k⁻¹) ≤ p.val b * (1 + H μ n h) := by
  obtain ⟨p,hp⟩ := chart_growth (E:=Space I) three (max n 3)
  obtain ⟨K,hK,prod⟩ := left_product μ n
  let q := (Budget.constant K).product p
  let a := ((Budget.constant (sumCost I n)).product
    (p.power (n+Module.finrank ℝ (Space I)))).product q
  let c := (Budget.constant (supTotal μ 4 n)).product p
  refine ⟨a.sum c,?_⟩
  intro b h hs he
  let k := squeeze (Space I) three (half b)
  have e : 1+gauge k (max n 3)+gauge k⁻¹ (max n 3) ≤ p.val b := hp b
  have hk1 : gauge k (max n 3) + 1 ≤ p.val b := by linarith [gauge_nn k⁻¹ (max n 3)]
  have hk2 : gauge k⁻¹ (max n 3) + 1 ≤ p.val b := by linarith [gauge_nn k (max n 3)]
  have hk : Inside k.val 4 := by
    rw [show (4:ℝ) = 3+1 by norm_num]
    exact Collar.support three _
  have hm := p.one b
  have hm' := p.nn b
  have hn := H_nn μ n h
  have v : H μ n (k*h) ≤ q.val b * (1+H μ n h) := by
    apply (prod hm hk ((le_add_of_nonneg_right zero_le_one).trans hk1) hs he).trans
    unfold q; rw [Budget.product_val]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Budget.constant_le _ _) hm') (by positivity)
  have u := right_product μ (n:=n) (h:=k*h) (g:=k⁻¹) hm hk.inv hk2
    (by rw [inv_inv]; exact hk1)
  apply u.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Budget.sum_le a c b)
    (add_nonneg zero_le_one hn))
  rw [add_mul]
  apply add_le_add
  · have hl := sumCost_nn I n
    unfold a
    rw [Budget.product_val,Budget.product_val,Budget.power_val,mul_assoc _ (q.val b) (1 + H μ n h)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Budget.constant_le _ _) (by positivity)) v
      (H_nn ..) (mul_nonneg (Budget.nn ..) (by positivity))
  · unfold c
    rw [Budget.product_val]
    exact (mul_le_mul_of_nonneg_right (Budget.constant_le _ _) hm').trans
      (le_mul_of_one_le_right (mul_nonneg (Budget.nn ..) hm') (by linarith))

theorem transport_budget (n : ℕ) :
    ∃ p : Budget, ∀ r : Radius, ∀ b : Param, ∀ h : Diff (Space I),
      Inside h.val 3 → gauge h 3 ≤ epsilon I →
      H μ n (transport I r b h) ≤ p.val b * (1+H μ n h) := by
  obtain ⟨p,hp⟩ := conjugate_budget μ n
  refine ⟨(Budget.constant (linearPrice I n)).product p,?_⟩
  intro r b h hs he
  rw [transport,return_apply,Budget.product_val,mul_assoc _ (p.val b) (1+H μ n h)]
  exact (H_enlarge μ r _ n).trans
    (mul_le_mul (Budget.constant_le _ _) (hp b h hs he) (H_nn ..) (Budget.nn ..))

theorem simultaneous (n : ℕ) :
    ∃ p : Budget, ∀ r : Radius, ∀ b : Param, ∀ h : Diff (Space I),
      Inside h.val 3 → gauge h 3 ≤ epsilon I →
      gauge (transport I r b h) n ≤ p.val b * gauge h n ∧
      H μ n (transport I r b h) ≤ p.val b * (1+H μ n h) := by
  obtain ⟨p,hp⟩ := transport_budget μ n
  obtain ⟨q,hq⟩ := return_budget three (HaefligerThurston.Tame.conjugation (Space I)) n
  refine ⟨p.sum q,?_⟩
  intro r b h hs he
  constructor
  · apply (hq r b h ((Rapid.gauge_mono h (by decide : 1 ≤ 3)).trans
      (he.trans (epsilon_one I)))).trans
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (p.nn b)).trans (p.sum_le q b)) (gauge_nn ..)
  · apply (hp r b h hs he).trans
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (q.nn b)).trans (p.sum_le q b))
      (add_nonneg zero_le_one (H_nn ..))

end HaefligerThurston.Collar.Sobolev
