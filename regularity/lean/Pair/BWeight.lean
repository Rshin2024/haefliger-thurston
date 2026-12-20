import Pair.BRawDefs
import Pair.QMatrix

/-! The weight on a row cancels the intermediate density and Jacobian.
The remaining covector and cutoff depend only on the terminal label. -/
noncomputable section
namespace HTPair.B

variable {d : Shape} {G : Type} [Group G] {P : Dynamics d G}
  {F : Fin d.p → G} {flatG : G → Prop}

private theorem weight_cancel (P : Dynamics d G) (u : G) (y : P.Y)
    (q : Freq d) (b : G) (v : ℝ) :
    P.weight u y q *
      (density d (P.cov u y q.val) / Real.sqrt (P.J (b*u⁻¹) (P.T u y)) * v) =
      density d q.val / Real.sqrt (P.J b y) * v := by
  have hj : Real.sqrt (P.J b y) =
      Real.sqrt (P.J (b*u⁻¹) (P.T u y)) * Real.sqrt (P.J u y) := by
    rw [← Real.sqrt_mul (P.J_pos _ _).le, ← P.J_mul, inv_mul_cancel_right]
  have hn : density d (P.cov u y q.val) ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg _) _)).ne'
  change (density d q.val / (Real.sqrt (P.J u y) * density d (P.cov u y q.val))) *
    (_ / _ * v) = _
  rw [hj, ← mul_assoc, div_mul_div_comm,
    mul_comm _ (Real.sqrt (P.J (b*u⁻¹) (P.T u y))), ← mul_assoc, mul_div_mul_right _ _ hn]

open scoped Classical in
theorem raw_eq (D : Coeffs P F flatG) (j : G × Fin d.p) (u : G)
    (y : P.Y) (q : Freq d) (b : G) :
    raw D j u y q b =
      if h : P.cov b y q.val ∈ window d then
        density d q.val / Real.sqrt (P.J b y) *
          D.V j.1 j.2 (P.T u y) (b*u⁻¹) ⟨_,h⟩
      else 0 := by
  simp only [raw, Coeffs.Kraw, Dynamics.lift, Dynamics.point,
    ← P.cov_mul, inv_mul_cancel_right]
  split
  · exact weight_cancel P u y q b _
  · exact mul_zero _

end HTPair.B
