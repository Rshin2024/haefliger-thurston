import Peak.FMatDefs
import Peak.SMatBounds
import Mathlib.Tactic.Ring

/-! Uniform control of determinants and normalized tensor amplitudes. -/

noncomputable section
namespace Peak

private theorem wMat_roots {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a-b| := by
  have hua := Real.sqrt_nonneg a
  have hub := Real.sqrt_nonneg b
  have hsum : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hua, abs_of_nonneg hub] using
      norm_sub_le (Real.sqrt a) (Real.sqrt b)
  have he : (Real.sqrt a + Real.sqrt b) * |Real.sqrt a - Real.sqrt b| = |a-b| := by
    calc
      _ = |(Real.sqrt a + Real.sqrt b) * (Real.sqrt a - Real.sqrt b)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hua hub)]
      _ = _ := by rw [← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a-b| := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans_eq he
  exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)

variable {d : Shape}

private theorem wMat_amp_diff {C L : ℝ} (hs : SphereBounds d C L)
    (hL : 0 ≤ L) (A B : Matrix d) (θ : E d)
    (hA : MatOK C A) (hB : MatOK C B) (hθ : ‖θ‖ = 1) :
    ‖ampT A θ - ampT B θ‖ ≤ (L*L + L*L) * ‖A-B‖ := by
  obtain ⟨_, hd, _, _, hv, hw⟩ := hs A B hA hB θ θ hθ hθ
  rw [sub_self, norm_zero, add_zero] at hw
  have hB' := (hs B B hB hB θ θ hθ hθ).1
  let v := power (dual (trans A θ))
  let w := power (dual (trans B θ))
  have he : A.det • v - B.det • w = (A.det-B.det) • v + B.det • (v-w) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  change ‖A.det • v - B.det • w‖ ≤ _
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB.pos.le]
  refine (add_le_add
    (mul_le_mul hd hv (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)))
    (mul_le_mul hB' hw (norm_nonneg _) hL)).trans ?_
  exact le_of_eq (by ring)

theorem mat_costs (d : Shape) : MatCosts d := by
  intro C hC
  obtain ⟨L, hL1, hs⟩ := sphere_bounds d hC
  have hL : 0 ≤ L := zero_le_one.trans hL1
  have hu : ‖basis (d := d) 0‖ = 1 := by simp [basis]
  have hdet (A B : Matrix d) (hA : MatOK C A) (hB : MatOK C B) :
      A.det ≤ L ∧ |A.det-B.det| ≤ L * ‖A-B‖ := by
    obtain ⟨h, h', _⟩ := hs A B hA hB (basis 0) (basis 0) hu hu
    exact ⟨h, h'⟩
  have hamp (A : Matrix d) (θ : E d) (hA : MatOK C A) (hθ : ‖θ‖ = 1) :
      ‖ampT A θ‖ ≤ L*L := by
    obtain ⟨hd, _, _, _, hv, _⟩ := hs A A hA hA θ θ hθ hθ
    change ‖A.det • power (dual (trans A θ))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hA.pos.le]
    exact mul_le_mul hd hv (norm_nonneg _) hL
  let U := L*L
  let V := U+U
  let K := max (max L U) V
  have hLK : L ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hUK : U ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hVK : V ≤ K := le_max_right ..
  have hroot : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL1)
  refine ⟨K, hL1.trans hLK, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact (hdet A A hA hA).1.trans hLK
  · intro A hA
    exact (Real.sqrt_le_sqrt (hdet A A hA hA).1).trans (hroot.trans hLK)
  · intro A B hA hB
    refine (wMat_roots hA.pos.le hB.pos.le).trans
      ((Real.sqrt_le_sqrt (hdet A B hA hB).2).trans ?_)
    rw [Real.sqrt_mul hL]
    exact mul_le_mul_of_nonneg_right (hroot.trans hLK) (Real.sqrt_nonneg _)
  · intro A θ hA hθ
    exact (hamp A θ hA hθ).trans hUK
  · intro A B θ hA hB hθ
    exact (wMat_amp_diff hs hL A B θ hA hB hθ).trans
      (mul_le_mul_of_nonneg_right hVK (norm_nonneg _))

end Peak
