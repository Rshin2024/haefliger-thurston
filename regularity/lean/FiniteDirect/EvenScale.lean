import FiniteDirect.EvenData
import FiniteCritical.PackScale
import FiniteCritical.WordTravel

/-!
# Scaling the support and all displacement jets

The compact actor need only agree with the homothety on the closed
support ball. Equality of conjugates on the entire ambient space then
lets us differentiate the global affine formula even at the boundary.
-/
noncomputable section
namespace HTFamily.G.Packing
open Critical Metric
open scoped ContDiff

theorem scale {n r : ℕ} {a : ℝ} {z : E n} {T f : D n} {ε : ℝ}
    (hr : 1 ≤ r) (ha : 0 < a) (ha1 : a ≤ 1) (hT : Critical.Actor 6 T)
    (hc : ∀ x ∈ Metric.closedBall (0 : E n) 1, T x = z + a • (x-z))
    (hf : Critical.Small r 1 (ε / 2 * a^(r-1)) f) :
    Critical.Small r 6 (ε/2) (T*f*T⁻¹) ∧
      Critical.Shift.Supported (T '' Metric.closedBall (0 : E n) 1) (T*f*T⁻¹) := by
  let S := Pack.chart z a ha
  have he : T*f*T⁻¹ = S*f*S⁻¹ := Word.conj_eq_on hf.supp hc
  have hs := Word.conj_supported hf.supp T
  have ht : ContDiff ℝ r (T : E n → E n) := hT.regular.of_le (by simp)
  have hi : ContDiff ℝ r (T.symm : E n → E n) := hT.back.of_le (by simp)
  refine ⟨⟨hs.mono ?_, (ht.comp hf.regular).comp hi, ht.comp (hf.back.comp hi), ?_⟩, hs⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hT.supp.maps (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 6) hx)
  · have eq : ((T*f*T⁻¹ : D n) : E n → E n) - id =
        Pack.zoom z a ((f : E n → E n) - id) := by
      rw [he]
      funext x
      obtain ⟨y,rfl⟩ := S.surjective x
      change S (f (S.symm (S y))) - S y = a • (f (S.symm (S y)) - S.symm (S y))
      rw [Equiv.symm_apply_apply]
      change z + a • (f y - z) - (z + a • (y-z)) = _
      module
    have hp : 0 < a^(r-1) := pow_pos ha _
    have hε : 0 ≤ ε/2 := nonneg_of_mul_nonneg_left hf.nonneg hp
    have hb : Pack.Size r (ε/2 * (a^(r-1))^1) ((f : E n → E n) - id) := by
      rw [pow_one]
      exact fun k hk x => hf.size x k hk
    have hz := Pack.zoom_size (hf.regular.sub contDiff_id) ha ha1 hr hp.le hε hb z
    rw [pow_one, pow_one, div_self hp.ne', mul_one] at hz
    rw [eq]
    exact fun x k hk => hz k hk x

end HTFamily.G.Packing

