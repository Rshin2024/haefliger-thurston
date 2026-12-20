import FactorRealTame

/-!
# Uniform bounds for the fixed first entries and their inverses

The coefficient fields are smooth with compact support and fixed before
the scale is chosen. The derivative threshold is independent of order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {m : ℕ} {u : Fin m → Space I → Space I}

def asHomeo (A : Disk (Space I)) : Space I ≃ₜ Space I where
  toEquiv := A.val.val
  continuous_toFun := (Rapid.smooth A.val).continuous
  continuous_invFun := (Rapid.smooth A.val⁻¹).continuous

omit [DecidableEq I] in
lemma disk_smallMap (A : Disk (Space I)) (h : ∀ x, ‖fderiv ℝ (displacement A) x‖ ≤ 1/2) :
    SmallMap (asHomeo A) (displacement A) where
  value x := by change A • x = x + (A • x - x); abel
  smooth := displacement_smooth A
  inverse := Rapid.smooth A.val⁻¹
  half := h

omit [DecidableEq I] in
lemma fixed_derivatives (h : ∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i)) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ C := by
  choose c hc using fun i j => ((h i).2.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    ((h i).1.continuous_iteratedFDeriv (by simp))
  obtain ⟨L,hL⟩ := Finite.exists_le (fun j : Fin m × Fin (r+1) => c j.1 j.2)
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro i j hj x
  exact (hc i j x).trans ((hL (i,⟨j,by omega⟩)).trans (le_max_right _ _))

omit [DecidableEq I] in
lemma scale_derivatives {f : Space I → Space I} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (x : Space I) :
    ‖iteratedFDeriv ℝ j (t • f) x‖ = t * ‖iteratedFDeriv ℝ j f x‖ := by
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg ht]

omit [DecidableEq I] in
lemma fixed_small (h : ∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ d →
      ∀ (i : Fin m) (A : Disk (Space I)), displacement A = t • u i →
        SmallMap (asHomeo A) (displacement A) := by
  obtain ⟨V,hV,hv⟩ := fixed_derivatives h 1
  have hv' := zero_lt_one.trans_le hV
  refine ⟨(1/2)/V,by positivity,(div_le_one hv').mpr (by linarith),?_⟩
  intro t ht ht' i A he
  apply disk_smallMap
  intro x
  rw [he,← norm_iteratedFDeriv_one,scale_derivatives (h i).1 ht]
  exact (mul_le_mul_of_nonneg_left (hv i 1 le_rfl x) ht).trans ((le_div_iff₀ hv').mp ht')

theorem fixed_orders (h : ∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {t : ℝ}, 0 ≤ t → t ≤ d → ∀ (i : Fin m) (A : Disk (Space I)),
        displacement A = t • u i →
        orderNorm μ r (displacement A) ≤ C * t ∧
        orderNorm μ r (displacement A⁻¹) ≤ C * t := by
  obtain ⟨d,hd,hd',hs⟩ := fixed_small h
  refine ⟨d,hd,?_⟩
  intro r hr
  obtain ⟨V,hV,hv⟩ := fixed_derivatives h r
  obtain ⟨P,hp⟩ := Finite.exists_le (fun i => orderNorm μ r (u i))
  let Z := Real.sqrt (μ.real (closedBall (0:Space I) 3))
  let H := reverseCost I r (reverseLimit I V r) * V
  let C := max 1 (max P (Z*H))
  have hP : P ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hH : Z*H ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro t ht ht' i A he
  have hA := hs ht ht' i A he
  constructor
  · rw [he,order_scale μ (h i).1 ht,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hp i).trans hP) ht
  · have hu (j : ℕ) (hj : j ≤ r) (x : Space I) :
        ‖iteratedFDeriv ℝ j (displacement A) x‖ ≤ V*t := by
      rw [he,scale_derivatives (h i).1 ht,mul_comm V]
      exact mul_le_mul_of_nonneg_left (hv i j hj x) ht
    have hx (x : Space I) : ‖components I (displacement A⁻¹) r x‖ ≤ H*t :=
      hA.reverse_uniform hr (zero_le_one.trans hV) ht (ht'.trans hd') hu x
    have hsup : ∀ x ∉ closedBall (0:Space I) 3, displacement A⁻¹ x = 0 :=
      fun x hx => displacement_support _ x (by simpa [mem_closedBall_zero_iff] using hx)
    apply (order_of_sup μ (isCompact_closedBall _ _) hsup hx).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hH ht

end HaefligerThurston.Factor.Concrete
