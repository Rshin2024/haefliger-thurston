import CollarL2

/-! Sobolev bounds for fixed scalar changes of radius. -/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}


def linearPrice (I : Type) [Fintype I] (n : ℕ) :=
  2 * (sumCost I n * (2:ℝ)^(n+Module.finrank ℝ (Space I)))

lemma linearPrice_nn (I : Type) [Fintype I] (n : ℕ) : 0 ≤ linearPrice I n :=
  mul_nonneg (by norm_num) (mul_nonneg (sumCost_nn _ _) (by positivity))

omit [DecidableEq I] in
lemma linear_jets (e : Space I ≃L[ℝ] Space I) (b : ‖e.toContinuousLinearMap‖ ≤ 2)
    (i : ℕ) (hi : 1 ≤ i) (x : Space I) : ‖iteratedFDeriv ℝ i e x‖ ≤ 2^i := by
  cases i with
  | zero => omega
  | succ i =>
    have d : fderiv ℝ e = fun _ => e.toContinuousLinearMap := by
      funext y
      exact e.toContinuousLinearMap.fderiv
    rw [← norm_iteratedFDeriv_fderiv,d]
    by_cases h : i = 0
    · rw [h,norm_iteratedFDeriv_zero,pow_one]
      exact b
    · rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
      positivity

lemma scale_pull (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (e : Space I ≃L[ℝ] Space I) (b₁ : ‖e.toContinuousLinearMap‖ ≤ 2)
    (b₂ : ‖e.symm.toContinuousLinearMap‖ ≤ 2) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 2) (n : ℕ) :
    total μ n (r • (f ∘ e)) ≤ linearPrice I n * total μ n f := by
  have v := total_pull μ (T:=e.toHomeomorph) hf hk e.contDiff e.symm.contDiff
    (by norm_num : 1 ≤ (2:ℝ)) (n:=n)
    (fun x => by rw [← norm_iteratedFDeriv_one]; simpa using linear_jets e.symm b₂ 1 le_rfl x)
    (fun i hi _ => linear_jets e b₁ i hi)
  rw [total_scale μ (hf.comp e.contDiff) hr,linearPrice,mul_assoc]
  exact mul_le_mul hr' v (total_nn ..) (by norm_num)

lemma H_enlarge (r : Radius) (g : Diff (Space I)) (n : ℕ) :
    H μ n (enlarge _ r g) ≤ linearPrice I n * H μ n g := by
  have e : move (enlarge _ r g) = r.val • (move g ∘ (zoom (Space I) r).symm) :=
    linear_move _ _
  rw [H,e]
  exact scale_pull μ (smooth_move g) (move_compact g) _
    ((back_le _ r).trans (by norm_num)) (zoom_le _ r)
    (radius_strict _).le (radius_le _) n

lemma H_shrink (r : Radius) (g : Diff (Space I)) (n : ℕ) :
    H μ n (shrink _ r g) ≤ linearPrice I n * H μ n g := by
  have e : move (shrink _ r g) = r.val⁻¹ • (move g ∘ zoom (Space I) r) :=
    linear_move _ _
  rw [H,e]
  exact scale_pull μ (smooth_move g) (move_compact g) _
    (zoom_le _ r) ((back_le _ r).trans (by norm_num))
    (inv_nonneg.mpr (radius_strict _).le) ((inv_le_one_of_one_le₀ (radius_ge r)).trans
      (by norm_num)) n

def supPrice (R : ℝ) (n : ℕ) :=
  Real.sqrt (μ.real (closedBall (0:Space I) R)) * Real.sqrt (Fintype.card (Fin n → I))

omit [DecidableEq I] [μ.IsAddHaarMeasure] in
lemma supPrice_nn (R : ℝ) (n : ℕ) : 0 ≤ supPrice μ R n := by unfold supPrice; positivity

lemma sup_order (R : ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ closedBall (0:Space I) R, f x = 0)
    (h : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    orderNorm μ n f ≤ supPrice μ R n * M := by
  rw [supPrice,mul_assoc]
  exact order_of_sup μ (isCompact_closedBall _ _) hs fun x =>
    (op_to_array hf n x).trans (mul_le_mul_of_nonneg_left (h x) (Real.sqrt_nonneg _))

def supTotal (R : ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), supPrice μ R i

omit [DecidableEq I] [μ.IsAddHaarMeasure] in
lemma supTotal_nn (R : ℝ) (n : ℕ) : 0 ≤ supTotal μ R n :=
  Finset.sum_nonneg (fun _ _ => supPrice_nn ..)

lemma sup_total (R : ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ closedBall (0:Space I) R, f x = 0)
    (h : Size f n M) : total μ n f ≤ supTotal μ R n * M := by
  rw [total,supTotal,Finset.sum_mul]
  exact Finset.sum_le_sum (fun _ hi => sup_order μ R hf hs
    (fun x => h x _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))

lemma H_of_gauge {R : ℝ} (h : Inside g.val R) (n : ℕ) :
    H μ n g ≤ supTotal μ R n * gauge g n :=
  sup_total μ _ (smooth_move g) (fun _ hx => sub_eq_zero.mpr ((Inside.fixes (u:=g) h) _ hx))
    (gauge_size g n)

end HaefligerThurston.Collar.Sobolev
