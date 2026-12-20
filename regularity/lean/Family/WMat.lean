import Family.WBounds
import Family.SMatBounds
import Mathlib.Tactic.Ring

/-! Uniform control of the normalized tensor amplitudes and their mixed Gram cost. -/

noncomputable section
namespace HTFamily

private theorem wMat_roots {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a-b| ∧
    |a - Real.sqrt a * Real.sqrt b| ≤ |a-b| := by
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
  constructor
  · have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a-b| := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans_eq he
    exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  · rw [show a - Real.sqrt a * Real.sqrt b =
        Real.sqrt a * (Real.sqrt a - Real.sqrt b) by rw [mul_sub, Real.mul_self_sqrt ha],
        abs_mul, abs_of_nonneg hua]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hub)
      (abs_nonneg _)).trans_eq he

variable {d : ℕ}

private theorem wMat_dot (X Y : Tensor d) :
    |dot X Y| ≤ (Fintype.card (Ind d) : ℝ) * (‖X‖ * ‖Y‖) := by
  unfold dot
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Ind d, ‖X‖ * ‖Y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm X i) (norm_le_pi_norm Y i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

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

theorem mat_costs {d : ℕ} [NeZero d] : MatCosts d := by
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
  let N : ℝ := Fintype.card (Ind d)
  let U := L*L
  let V := U+U
  let K := max (max L U) (max V (N*(U*V)+L))
  have hLK : L ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hUK : U ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hVK : V ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hroot : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL1)
  refine ⟨K, hL1.trans hLK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact (hdet A A hA hA).1.trans hLK
  · intro A hA
    exact (Real.sqrt_le_sqrt (hdet A A hA hA).1).trans (hroot.trans hLK)
  · intro A B hA hB
    refine (wMat_roots hA.pos.le hB.pos.le).1.trans
      ((Real.sqrt_le_sqrt (hdet A B hA hB).2).trans ?_)
    rw [Real.sqrt_mul hL]
    exact mul_le_mul_of_nonneg_right (hroot.trans hLK) (Real.sqrt_nonneg _)
  · intro A θ hA hθ
    exact (hamp A θ hA hθ).trans hUK
  · intro A B θ hA hB hθ
    exact (wMat_amp_diff hs hL A B θ hA hB hθ).trans
      (mul_le_mul_of_nonneg_right hVK (norm_nonneg _))
  · intro A B θ hA hB hθ
    have he : mixCost A B θ - sameCost A θ =
        dot (ampT A θ) (ampT B θ - ampT A θ) +
          (A.det - Real.sqrt A.det * Real.sqrt B.det) := by
      simp only [mixCost, sameCost, dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have hd := wMat_amp_diff hs hL B A θ hB hA hθ
    rw [norm_sub_rev B A] at hd
    have hn : 0 ≤ N := Nat.cast_nonneg _
    have hu' : 0 ≤ U := mul_nonneg hL hL
    have hdot : |dot (ampT A θ) (ampT B θ - ampT A θ)| ≤ N * (U * (V * ‖A-B‖)) :=
      (wMat_dot _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hamp A θ hA hθ) hd (norm_nonneg _) hu') hn)
    have hmix := (wMat_roots hA.pos.le hB.pos.le).2.trans (hdet A B hA hB).2
    rw [he]
    apply (abs_add_le ..).trans
    apply (add_le_add hdot hmix).trans
    have hfinal : N*(U*V)+L ≤ K := (le_max_right ..).trans (le_max_right ..)
    rw [← mul_assoc U, ← mul_assoc N, ← add_mul]
    exact mul_le_mul_of_nonneg_right hfinal (norm_nonneg _)

end HTFamily
