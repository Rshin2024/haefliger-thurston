import Orbit.VMassRebase
import Orbit.VHilbert

/-! # Scalar rows of a kernel in coordinates at a fixed anchor -/
noncomputable section
namespace HTOrbit.V
open MeasureTheory
variable {G J : Type} [Group G] [Countable G]

def Space.kernel (s : Space G) (K : J → s.X → G → ℝ) (j : J)
    (x : s.X) (a b : s.O x) : ℝ :=
  K j (s.T a.val x) (b.val * a.val⁻¹)

namespace Rows

variable {s : Space G} {K : J → s.X → G → ℝ} (h : Rows s K)

include h in
theorem kernel_rep (j : J) (x : s.X) (a b : G) :
    s.kernel K j x (s.rep x a) (s.rep x b) = K j (s.T a x) (b * a⁻¹) := by
  unfold Space.kernel
  rw [s.tie_T (s.rep_tie x a)]
  apply h.tied
  rw [s.tie_shift, inv_mul_cancel_right, mul_assoc]
  have e := s.tie_equiv x
  have ha := (s.tie_left x (s.rep x a).val⁻¹ _ _).mpr (e.symm (s.rep_tie x a))
  rw [inv_mul_cancel] at ha
  have hb := (s.tie_left x (s.rep x b).val _ _).mpr ha
  rw [mul_one] at hb
  exact e.trans hb (s.rep_tie x b)

include h in
theorem kernel_meas (j : J) (a b : G) :
    Measurable (fun x => s.kernel K j x (s.rep x a) (s.rep x b)) := by
  simp only [h.kernel_rep]
  exact (h.meas _ _).comp (s.preserve a).measurable

include h in
theorem kernel_reb (j : J) (x : s.X) (g : G) (a b : s.O x) :
    s.kernel K j (s.T g x) (s.reb x g a) (s.reb x g b) = s.kernel K j x a b := by
  change s.kernel K j _ (s.rep _ (a.val * g⁻¹)) (s.rep _ (b.val * g⁻¹)) = _
  rw [h.kernel_rep, ← s.T_mul, inv_mul_cancel_right, mul_inv_rev, inv_inv,
    ← mul_assoc, inv_mul_cancel_right]
  rfl

private theorem finite_row_bound (j : J) (x : s.X) (a : s.O x)
    {w : ℝ} (hw : ∀ D : Finset G, s.ValidFin (s.T a.val x) D →
      (∑ b ∈ D, (K j (s.T a.val x) b)^2) ≤ w) (F : Finset (s.O x)) :
    (∑ b ∈ F, (s.kernel K j x a b)^2) ≤ w := by
  let ι : s.O x ↪ G := ⟨fun b => b.val * a.val⁻¹,
    fun _ _ h => Subtype.ext (mul_right_cancel h)⟩
  have hv : s.ValidFin (s.T a.val x) (F.map ι) := by
    intro u hu v hv ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hv
    change s.tie (s.T a.val x) (b.val * a.val⁻¹) (c.val * a.val⁻¹) at ht
    rw [s.tie_shift, inv_mul_cancel_right, inv_mul_cancel_right, ← s.rep_eq, s.rep_val,
      s.rep_val] at ht
    exact congrArg ι ht
  have ho := hw _ hv
  rw [Finset.sum_map] at ho
  exact ho

def row (j : J) (x : s.X) (a : s.O x) : H (s.O x) :=
  ofSq (s.kernel K j x a)
    (finite_row_bound j x a (h.bound j (s.T a.val x)).choose_spec)

theorem row_apply (j : J) (x : s.X) (a b : s.O x) :
    h.row j x a b = s.kernel K j x a b := rfl

theorem norm_row_le (j : J) (x : s.X) {w : ℝ}
    (hw : ∀ D : Finset G, s.ValidFin x D → (∑ b ∈ D, (K j x b)^2) ≤ w) :
    ‖h.row j x (s.o x)‖^2 ≤ w := by
  rw [← sq_tsum]
  apply (sq_summable _).tsum_le_of_sum_le
  have hm : ∀ D : Finset G, s.ValidFin (s.T (s.o x).val x) D →
      (∑ b ∈ D, (K j (s.T (s.o x).val x) b)^2) ≤ w := by
    rw [s.o_val, s.T_one]
    exact hw
  exact finite_row_bound j x (s.o x) hm

end Rows
end HTOrbit.V
