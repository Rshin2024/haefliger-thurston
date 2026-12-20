import FiniteCritical.GridSumLocal

/-! # Quantitative estimates for the Whitney product-sum

The comparison map and local bound may be chosen independently at every
point. The top estimate uses a vanishing top derivative there. The matching
estimate instead uses Taylor jet agreement there.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Type*} {O : Set X} {r M : ℕ} {K b : ℝ}
    {P : Grid I O r M K} {S : I → X → X} {A f : X → X} {x : X}

private theorem scale_factor {d s : ℝ} {i j : ℕ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hs : 0 < s) (hd : 0 ≤ d) (hu : d ≤ 5 * s) (hij : i ≤ j) (hjr : j ≤ r) :
    K / s ^ i * (b * d ^ (r - (j-i))) ≤ K * 5 ^ r * b * d ^ (r-j) := by
  have hpow : (d / s) ^ i ≤ (5:ℝ) ^ r :=
    (pow_le_pow_left₀ (div_nonneg hd hs.le) ((div_le_iff₀ hs).mpr hu) i).trans
      (pow_le_pow_right₀ (by norm_num) (hij.trans hjr))
  calc
    _ = K * (d / s) ^ i * b * d ^ (r-j) := by
      rw [show r - (j-i) = r-j+i by omega, pow_add, div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hK) hb) (pow_nonneg hd _)

namespace Regular

variable (R : Regular P)
include R

/-- Leibniz estimate for just one partition piece at the comparison point. -/
theorem piece_bound (q : I) (hq : q ∈ P.active x) (hf : ContDiff ℝ r f)
    (hb : 0 ≤ b)
    (hlocal : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ b * depth O x ^ (r-j))
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (P.block q f) x‖ ≤
      (2:ℝ)^r * K * 5^r * b * depth O x ^ (r-j) := by
  have hk := zero_lt_one.trans_le P.constant
  have hd := depth_nonneg O x
  have hs := P.positive q
  have hu := R.upper q x ((P.membership x q).mp hq)
  refine (norm_iteratedFDeriv_smul_le (P.regular q) hf x
    (n := j) (by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        (K * 5 ^ r * b * depth O x ^ (r-j)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply le_trans _ (scale_factor hk.le hb hs hd hu hij hj)
      exact mul_le_mul (P.scaled q x i (hij.trans hj))
        (hlocal _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)
    _ = 2^j * (K * 5^r * b * depth O x ^ (r-j)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2^r * (K * 5^r * b * depth O x ^ (r-j)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = _ := by ring

variable [Nontrivial X]

/-- Uniform local error for the full partition. Only the bounds for the
active cells at x are required. The comparison field A is held fixed while
taking all derivatives. -/
theorem blend_bound (hS : ∀ q, ContDiff ℝ r (S q)) (hA : ContDiff ℝ r A)
    (hx : x ∈ O) (hb : 0 ≤ b)
    (hlocal : ∀ q ∈ P.active x, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (S q - A) x‖ ≤ b * depth O x ^ (r-j))
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (blend P S - A) x‖ ≤
      blendCost r M K * b * depth O x ^ (r-j) := by
  rw [R.blend_sub_jet hS hA hx j hj]
  have hK := zero_lt_one.trans_le P.constant
  have hd := depth_nonneg O x
  let B := (2:ℝ)^r * K * 5^r * b * depth O x ^ (r-j)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _q ∈ P.active x, B := Finset.sum_le_sum fun q hq =>
      R.piece_bound q hq ((hS q).sub hA) hb (hlocal q hq) j hj
    _ = ((P.active x).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M:ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.count x)) hB
    _ = _ := by unfold B blendCost; ring

/-- The degree r-1 comparison case. -/
theorem blend_top (hS : ∀ q, ContDiff ℝ r (S q)) (hA : ContDiff ℝ r A)
    (hx : x ∈ O) (hb : 0 ≤ b) (htop : iteratedFDeriv ℝ r A x = 0)
    (hlocal : ∀ q ∈ P.active x, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (S q - A) x‖ ≤ b * depth O x ^ (r-j)) :
    ‖iteratedFDeriv ℝ r (blend P S) x‖ ≤ blendCost r M K * b := by
  have h := R.blend_bound hS hA hx hb hlocal r le_rfl
  rw [iteratedFDeriv_sub_apply (R.blend_at hS hx) hA.contDiffAt, htop,
    sub_zero, Nat.sub_self, pow_zero, mul_one] at h
  exact h

/-- The degree r Taylor comparison case, in the direction f minus its
Whitney approximation used to extend the error by zero. -/
theorem blend_match (hS : ∀ q, ContDiff ℝ r (S q)) (hf : ContDiff ℝ r f)
    (hA : ContDiff ℝ r A) (hx : x ∈ O) (hb : 0 ≤ b)
    (hjet : ∀ j ≤ r, iteratedFDeriv ℝ j A x = iteratedFDeriv ℝ j f x)
    (hlocal : ∀ q ∈ P.active x, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (S q - A) x‖ ≤ b * depth O x ^ (r-j))
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (f - blend P S) x‖ ≤
      blendCost r M K * b * depth O x ^ (r-j) := by
  have h := R.blend_bound hS hA hx hb hlocal j hj
  have hP : ContDiffAt ℝ j (blend P S) x := (R.blend_at hS hx).of_le (by exact_mod_cast hj)
  have hF : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have hA' : ContDiffAt ℝ j A x := (hA.of_le (by exact_mod_cast hj)).contDiffAt
  rw [iteratedFDeriv_sub_apply hP hA', hjet j hj] at h
  rw [iteratedFDeriv_sub_apply hF hP, norm_sub_rev]
  exact h

end Regular
end Critical.GridBuild
