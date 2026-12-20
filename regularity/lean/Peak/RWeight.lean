import Peak.RIndex
import Peak.RMatrix
import Peak.RTel
import Peak.ASignal
import Peak.CDetBounds

/-! Lipschitz bounds for the multiplier that remains after the phase and the
cell cutoff have been removed. The constant is uniform in the direction. -/

noncomputable section
namespace Peak

variable {d : Shape}

def rWeight (v : Scalar d) (a h : D d) (θ : E d) (u : CurlIndex d)
    (y : E d) : ℝ :=
  v y * mix (rT a h θ y) (rR (a * h⁻¹) θ y) u.1 u.2.1 u.2.2

/-- With no coordinate change the two polarizations agree, so the mixed
product is a tensor-power coordinate times one remaining component. -/
theorem rWeight_id (v : Scalar d) (a : D d) (θ : E d) (u : CurlIndex d) (y : E d) :
    rWeight v a 1 θ u y = v y * (power (rR a θ y) u.1 * rR a θ y u.2.2) := by
  have ht : rT a 1 θ y = rR a θ y := by
    change fderiv ℝ (id : E d → E d) y (rR a θ y) = _
    rw [fderiv_id]
    rfl
  simp [rWeight, ht, mix, power]

theorem r_weight_bound {v : Weight d} {a h : Maps d}
    (hv : lip v) (ha : uniformD a) (hh : uniformD h) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (θ : E d), ‖θ‖ = 1 → ∀ u,
      (∀ y, |rWeight (v n) (a n) (h n) θ u y| ≤ L) ∧
      ∀ y z, |rWeight (v n) (a n) (h n) θ u y - rWeight (v n) (a n) (h n) θ u z| ≤
        L * dist y z := by
  obtain ⟨B, hB, hv, hv'⟩ := hv
  obtain ⟨C, hC, mat⟩ := r_matrix_bounds ha hh
  have hB0 := zero_le_one.trans hB
  have hC0 := zero_le_one.trans hC
  let A := C ^ (d.d + 1)
  let D₀ := ((d.d:ℝ)+1) * C^d.d * (C+C)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D₀ := by unfold D₀; positivity
  refine ⟨B*A + B*D₀, by positivity, ?_⟩
  intro n θ hθ u
  let m := fun y => mix (rT (a n) (h n) θ y) (rR ((a*h⁻¹) n) θ y) u.1 u.2.1 u.2.2
  have hm (y) : |m y| ≤ A :=
    r_mix_bound hC (mat n θ hθ y y).1 (mat n θ hθ y y).2.1 _ _ _
  have hml (y z) : |m y - m z| ≤ D₀ * dist y z := by
    obtain ⟨hT,hR,hT',hR'⟩ := mat n θ hθ y z
    have hz := mat n θ hθ z z
    refine (r_mix_lip hC hT hR hz.1 hz.2.1 _ _ _).trans ?_
    unfold D₀
    rw [mul_assoc _ (C+C), add_mul C C]
    exact mul_le_mul_of_nonneg_left (add_le_add hT' hR') (by positivity)
  constructor
  · intro y
    change |v n y * m y| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hv n y) (hm y) (abs_nonneg _) hB0).trans
      (le_add_of_nonneg_right (by positivity))
  intro y z
  change |v n y * m y - v n z * m z| ≤ _
  rw [show v n y * m y - v n z * m z =
    (v n y - v n z) * m y + v n z * (m y - m z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul (hv' n y z) (hm y) (abs_nonneg _) (by positivity))
    (mul_le_mul (hv n z) (hml y z) (abs_nonneg _) hB0)).trans ?_
  exact le_of_eq (by ring)

theorem r_shift_lip {w : Weight d} {a h : Maps d} (m : ℝ)
    (hw : lip w) (ha : uniformD a) (hh : uniformD h) :
    lip (fun n y => w n ((h n)⁻¹ y) * jac ((a * h⁻¹) n) y * m) := by
  have hm : lip (fun _ _ => m : Weight d) := by
    refine ⟨max 1 |m|, le_max_left .., fun _ _ => le_max_right .., ?_⟩
    intro n x y
    rw [sub_self, abs_zero]
    positivity
  exact ((hw.comp hh.inv).mul (ha.mul hh.inv).lip_det).mul hm

end Peak
