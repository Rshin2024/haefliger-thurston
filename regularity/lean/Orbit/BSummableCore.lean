import Orbit.BBase
import Mathlib.Tactic.Linarith

/-! Absolute summability of the tensor determinant on square-summable columns. -/
noncomputable section
namespace HTOrbit.B
open scoped Classical

variable {d : Shape} {Q : Type}

theorem summable_sq_sub {f g : Q → ℝ}
    (hf : Summable (fun x => (f x)^2)) (hg : Summable (fun x => (g x)^2)) :
    Summable (fun x => (f x - g x)^2) := by
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) ?_ ((hf.add hg).mul_left 2)
  intro x
  nlinarith [sq_nonneg (f x + g x)]

private theorem summable_abs_pow {f : Q → ℝ} (hf : Summable (fun x => (f x)^2))
    {n : ℕ} (hn : 2 ≤ n) : Summable (fun x => |f x| ^ n) := by
  let C := 1 + ∑' x, (f x)^2
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (abs_nonneg _) _) ?_
    (hf.mul_right (C^(n-2)))
  intro x
  have hc : |f x| ≤ C := by
    have he : (f x)^2 ≤ ∑' y, (f y)^2 :=
      hf.le_tsum x (fun y _ => sq_nonneg _)
    unfold C
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  calc
    |f x|^n = |f x|^2 * |f x|^(n-2) := by rw [← pow_add, Nat.add_sub_of_le hn]
    _ ≤ (f x)^2 * C^(n-2) := by
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hc _) (sq_nonneg _)

private theorem norm_prod_le (u : I d → ℝ) :
    ‖∏ i, u i‖ ≤ ∑ i, |u i| ^ d.n := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    Finset.univ_nonempty
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ _i : I d, |u j| := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hm
    _ = |u j| ^ d.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.single_le_sum (f := fun i => |u i| ^ d.n)
      (fun _ _ => pow_nonneg (abs_nonneg _) _) hj

theorem detCup_summable (v : Q → I d → Tensor d)
    (hv : ∀ i j, Summable (fun x => (v x i j)^2)) :
    Summable (fun x => detCup (d := d) (v x)) := by
  unfold detCup
  refine summable_sum fun α _ => Summable.mul_left _ ?_
  refine Summable.of_norm_bounded (summable_sum fun i (_ : i ∈ Finset.univ) =>
    summable_abs_pow (hv i (α i)) d.two) fun x => ?_
  exact norm_prod_le (d := d) fun i => v x i (α i)

end HTOrbit.B
