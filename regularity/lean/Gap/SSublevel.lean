import Gap.SBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform length bound on the two monotone pieces of a quadratic sublevel set. -/

namespace Gap.S
open MeasureTheory

theorem region_meas (A : Mat ℝ) (N X : ℝ) : MeasurableSet (region A N X) := by
  have hq : Continuous (quad A) := by unfold quad; fun_prop
  exact (isClosed_le continuous_id.abs (continuous_const (y := (6 : ℝ)))).measurableSet.inter
    (isClosed_le hq.abs (continuous_const (y := 7 * X / N))).measurableSet

private theorem width_measure {s : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r) : volume.real s ≤ r := by
  have h := (Real.volume_le_diam s).trans (Metric.ediam_le_of_forall_dist_le hw)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr)

private theorem region_width {N X : ℝ} {A : Mat ℝ} {x y : ℝ}
    (hδ : 0 ≤ 7 * X / N) (hne : A.a ≠ A.d)
    (hx : x ∈ region A N X) (hy : y ∈ region A N X)
    (hxy : 0 ≤ (A.a - A.d - 2*A.c*x) * (A.a - A.d - 2*A.c*y)) :
    dist x y ≤ 8 * Real.sqrt ((7*X/N) / |A.a-A.d|) := by
  let m := A.a - A.d - A.c*(x+y)
  have hlin : |A.c * (x-y)| ≤ |m| := by
    apply abs_le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    unfold m
    linarith only [hxy]
  have hp : |x+y| ≤ 12 :=
    (abs_add_le x y).trans ((add_le_add hx.1 hy.1).trans (by norm_num))
  have hm : |x-y| ≤ 12 :=
    (abs_sub x y).trans ((add_le_add hx.1 hy.1).trans (by norm_num))
  have hb : |A.a-A.d| ≤ |m| + |A.c * (x+y)| := by
    simpa only [m, sub_add_cancel] using abs_add_le m (A.c * (x+y))
  have h1 : |A.a-A.d| * |x-y| ≤ 24 * |m| := by
    calc
      _ ≤ (|m| + |A.c * (x+y)|) * |x-y| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |m| * |x-y| + |A.c * (x-y)| * |x+y| := by rw [abs_mul, abs_mul]; ring
      _ ≤ |m| * 12 + |m| * 12 :=
        add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
          (mul_le_mul hlin hp (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have h2 : |m| * |x-y| ≤ 2 * (7 * X / N) := by
    rw [← abs_mul, show m * (x-y) = quad A x - quad A y by unfold quad m; ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add hx.2 hy.2)
  have hpos : 0 < |A.a-A.d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Real.dist_eq]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg hδ hpos.le), ← mul_div_assoc,
    le_div_iff₀ hpos, ← sq_abs (x-y)]
  linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg (x-y)), h2, hδ]

theorem region_measure {N X : ℝ} {A : Mat ℝ} (hn : 1 ≤ N) (hX : 1 ≤ X)
    (hne : A.a ≠ A.d) :
    volume.real (region A N X) ≤ 16 * Real.sqrt ((7*X/N) / |A.a-A.d|) := by
  let l (x : ℝ) := A.a - A.d - 2*A.c*x
  let U := {x | x ∈ region A N X ∧ 0 ≤ l x}
  let V := {x | x ∈ region A N X ∧ l x ≤ 0}
  have hδ : 0 ≤ 7 * X / N := by positivity
  have hsplit : region A N X = U ∪ V := by
    ext x
    exact ⟨fun hx => (le_total 0 (l x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩),
      fun h => h.elim (fun hx => hx.1) (fun hx => hx.1)⟩
  rw [hsplit]
  have hU : volume.real U ≤ 8 * Real.sqrt ((7*X/N) / |A.a-A.d|) :=
    width_measure (by positivity) fun _ hx _ hy =>
      region_width hδ hne hx.1 hy.1 (mul_nonneg hx.2 hy.2)
  have hV : volume.real V ≤ 8 * Real.sqrt ((7*X/N) / |A.a-A.d|) :=
    width_measure (by positivity) fun _ hx _ hy =>
      region_width hδ hne hx.1 hy.1 (mul_nonneg_of_nonpos_of_nonpos hx.2 hy.2)
  exact (measureReal_union_le U V).trans ((add_le_add hU hV).trans (by linarith))

end Gap.S
