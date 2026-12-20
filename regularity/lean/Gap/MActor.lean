import Gap.MBase
import Gap.Targets

/-! # The relative determinant-one matrices and their cancellation -/
noncomputable section
namespace Gap

variable {I : Type} {M : I → Mat ℤ} {p : ℕ} {δ : ℝ}

def actor (p : ℕ) (M : I → Mat ℤ) (o i : I) : Mat ℝ :=
  ((M i).adj * M o).normalize p

theorem actor_adj (p : ℕ) (M : I → Mat ℤ) (o i : I) :
    (actor p M o i).adj = actor p M i o := by
  rw [actor, Mat.adj_normalize, Mat.adj_mul_rev, Mat.adj_adj]
  rfl

variable [Fintype I]

theorem actor_det (h : Letters p M δ) (o i : I) : (actor p M o i).det = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.prime.ne_zero
  rw [actor,Mat.det_normalize,Mat.det_mul,Mat.det_adj,h.det,h.det]
  push_cast
  rw [← sq, div_self (pow_ne_zero _ hp)]

theorem actor_near (h : Letters p M δ) (o i : I) : (actor p M o i).Near δ :=
  h.left i o

theorem actor_mul (h : Letters p M δ) (o i j : I) :
    actor p M o i * (actor p M o j).adj = actor p M j i := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.prime.ne_zero
  rw [actor_adj]
  unfold actor
  rw [← Mat.normalize_mul,← mul_assoc,mul_assoc (M i).adj (M o),
    Mat.mul_adj,h.det,Mat.mul_scale,mul_one,Mat.scale_mul]
  ext <;> simp [mul_div_mul_left _ _ hp]

end Gap
