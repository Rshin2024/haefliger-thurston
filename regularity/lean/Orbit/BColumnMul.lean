import Orbit.BColumnDefs

/-! # The selected column obeys the right cocycle law

Changing the row by left multiplication keeps the terminal column fixed.
The inverse in the label therefore changes by right multiplication.
-/

noncomputable section
namespace HTOrbit.B

variable {d : Shape} {G : Type} [Group G] [Countable G]
    {F : I d → G} {flatG : G → Prop}

private theorem pull_scalar (A : Matrix d) (c : ℝ) (z : Tensor d) :
    pull A (c • z) = c • pull A z := by
  funext j
  simp only [pull, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem transport_sum {ι : Type} (A : Matrix d) (f : ι → Tensor d)
    (z : Tensor d) (hf : ∀ j, HasSum (fun a => f a j) (z j)) (j : Ind d) :
    HasSum (fun a => transport A (f a) j) (transport A z j) := by
  let m (b : Ind d) := ∏ l : Fin d.d, (A (basis (j l))) (b l)
  have hs := hasSum_sum (s := Finset.univ) (f := fun b a => m b * f a b)
    (a := fun b => m b * z b) (fun b _ => (hf b).mul_left (m b))
  exact hs.mul_left (height d A.det)

variable (P : Profile d G F flatG) (x : P.X) (v : P.space.O x → ℝ)

/-- A least representative of the new row gives the same lifted point,
including the reciprocal height. -/
theorem column_lift (h : G) (u : P.space.O x) :
    P.lift (P.space.ρ x h u).val x = P.lift h (P.lift u.val x) := by
  rw [← P.lift_mul]
  exact P.space.tie_T (P.space.ρ_tie x h u)

/-- The original terminal label seen from the new row. -/
theorem column_reindex (h : G) (u : P.space.O x) (a : G) :
    P.tie (P.T h (P.lift u.val x).1)
      (a * u.val⁻¹ * h⁻¹) (a * (P.space.ρ x h u).val⁻¹) := by
  have ht : P.tie x.1 (P.space.ρ x h u).val (h * u.val) := P.space.ρ_tie x h u
  change P.tie (P.T h (P.T u.val x.1)) _ _
  rw [← P.T_mul, P.tie_shift]
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
    (P.tie_left x.1 (a * (P.space.ρ x h u).val⁻¹) _ _).mpr ht

theorem column_height (hx : 0 < x.2) (h : G) (u : P.space.O x) :
    height d (jacAt P x h u).det * height d (P.lift (P.space.ρ x h u).val x).2 =
      height d (P.lift u.val x).2 := by
  have hu : 0 < (P.lift u.val x).2 := div_pos hx (P.A_pos _ _)
  have hh : 0 < (jacAt P x h u).det := P.A_pos _ _
  rw [column_lift]
  change (jacAt P x h u).det ^ exponent d *
    ((P.lift u.val x).2 / (jacAt P x h u).det) ^ exponent d =
      (P.lift u.val x).2 ^ exponent d
  rw [Real.div_rpow hu.le hh.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hh _).ne']

private def component (g : G) (i : I d) (u a : P.space.O x) : Tensor d :=
  fun j => P.K (g,i,j) (P.lift u.val x) (a.val * u.val⁻¹) * v a

private theorem component_eq (g : G) (i : I d) (u a : P.space.O x) :
    component P x v g i u a =
      (height d (P.lift u.val x).2 * v a) •
        P.V g i (P.lift u.val x).1 (a.val * u.val⁻¹) := by
  funext j
  exact mul_right_comm _ _ _

private theorem component_law (hx : 0 < x.2) (g h : G) (i : I d) (u a : P.space.O x) :
    component P x v (g*h) i u a = component P x v h i u a +
      transport (jacAt P x h u) (component P x v g i (P.space.ρ x h u) a) := by
  have he : P.V g i (P.T h (P.lift u.val x).1) (a.val * u.val⁻¹ * h⁻¹) =
      P.V g i (P.lift (P.space.ρ x h u).val x).1
        (a.val * (P.space.ρ x h u).val⁻¹) := by
    rw [column_lift]
    exact P.V_tie g i (column_reindex P x h u a.val)
  rw [component_eq, component_eq, component_eq, P.V_mul, he, smul_add, transport,
    pull_scalar, smul_smul, ← mul_assoc, column_height P x hx]
  rfl

/-- Projection onto one fixed column commutes with the tensor transport.
Only the row index and its Jacobian change under left multiplication. -/
theorem column_law {c ε : ℝ} (hv : V.Selected P.space P.K (P.region c) ε x v)
    (g h : G) (i : I d) (u : P.space.O x) :
    column P x v (g*h) i u = column P x v h i u +
      transport (jacAt P x h u) (column P x v g i (P.space.ρ x h u)) := by
  have hx : 0 < x.2 := zero_lt_one.trans_le hv.mem.2.1
  have hsum (b : G) (w : P.space.O x) (j : Ind d) :
      HasSum (fun a => component P x v b i w a j) (column P x v b i w j) :=
    (hv.row (b,i,j) w).hasSum
  funext j
  have he := (hsum h u j).add
    (transport_sum (jacAt P x h u) _ _ (hsum g (P.space.ρ x h u)) j)
  exact (hsum (g*h) u j).unique (by
    simpa only [component_law P x v hx g h i u, Pi.add_apply] using he)

end HTOrbit.B
