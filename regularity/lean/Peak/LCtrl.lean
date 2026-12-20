import Peak.LData
import Peak.LJacLip

/-!
# Uniform actor controls and a bottom dyadic Jacobian level

A finite list of uniformly controlled sequences admits a common radius
and derivative bound. The determinant estimate for their inverses supplies
a positive lower bound on every forward Jacobian.
-/

noncomputable section
namespace Peak.Layer

variable {d : Shape}

theorem uniform_actors {ι : Type} [Fintype ι] (A : ι → Maps d)
    (hA : ∀ i, uniformD (A i)) :
    ∃ C : ℝ, ∃ q : ℕ, 1 ≤ C ∧ (∀ i m, ctrl C (A i m)) ∧
      ∀ i m y, 2 * level q ≤ jac (A i m) y := by
  choose B hB hb using hA
  have h0 (i : ι) : 0 ≤ B i := zero_le_one.trans (hB i)
  let C := 1 + ∑ i, B i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h0 i)
  have leC (i : ι) : B i ≤ C :=
    (Finset.single_le_sum (f:=B) (fun j _ => h0 j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hc (i : ι) (m : ℕ) : ctrl C (A i m) :=
    ⟨(hb i m).1.mono (leC i) (leC i), (hb i m).2.mono (leC i) (leC i)⟩
  obtain ⟨D,hD,hj⟩ := jac_bound d C
  have hd := zero_lt_one.trans_le hD
  obtain ⟨q,hq⟩ := exists_pow_lt_of_lt_one (show 0 < (1/D)/2 by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  refine ⟨C,q,hC,hc,?_⟩
  intro i m y
  have hl : 2 * level q ≤ 1/D := by
    unfold level
    linarith
  refine hl.trans ?_
  have hi : jac (1 : Peak.D d) y = 1 := by
    change (fderiv ℝ (id : E d → E d) y).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  have h := jac_mul (hc i m).inv (hc i m) y
  rw [inv_mul_cancel, hi] at h
  rw [div_le_iff₀ hd, mul_comm]
  exact h.le.trans (mul_le_mul_of_nonneg_right (hj (hc i m).inv (A i m y))
    ((hc i m).det_pos y).le)

end Peak.Layer
