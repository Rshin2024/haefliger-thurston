import EvaluationMixed
/-!
# Time-one pullback estimate for a genuine flow on Euclidean space

The hypotheses on Φ are precisely smoothness, initial condition and ODE.
We use the negative generating field, as in the manuscript. Neither a
BCH identity nor any approximation of the flow is assumed.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Field (ι : Type) [Fintype ι] := ι → Fun ι
def vector (X : Field ι) (x : Space ι) := ∑ i, value x (X i) • unit i

lemma vector_smooth (X : Field ι) : ContDiff ℝ ∞ (vector X) := by
  apply ContDiff.sum
  intro i _
  exact (smooth (X i)).smul contDiff_const

lemma action_value (X : Field ι) (f : Fun ι) (x : Space ι) :
    fderiv ℝ f.val x (vector X x) = value x (act (Smooth.chart ι) X f) := by
  simp only [vector, act, map_sum, map_smul, smul_eq_mul, map_mul]
  rfl

structure Flow (z : ℝ) (X : Field ι) where
  map : ℝ → Space ι → Space ι
  regular : ContDiff ℝ ∞ (Function.uncurry map)
  start : ∀ x, map 0 x = x
  velocity : ∀ s x, HasDerivAt (fun t => map t x) ((-z) • vector X (map s x)) s

variable {z : ℝ} {X : Field ι}
namespace Flow
variable (Φ : Flow z X)

lemma slice (s : ℝ) : ContDiff ℝ ∞ (Φ.map s) :=
  Φ.regular.comp (contDiff_const.prodMk contDiff_id)

def pull (f : Fun ι) (s : ℝ) : Fun ι :=
  ⟨f.val ∘ Φ.map s, (smooth f).comp (Φ.slice s)⟩

lemma pull_smooth (f : Fun ι) : ContDiff ℝ ∞ (joint (Φ.pull f)) :=
  (smooth f).comp Φ.regular

@[simp] lemma pull_start (f : Fun ι) : Φ.pull f 0 = f := by
  apply Subtype.ext; funext x
  exact congrArg f.val (Φ.start x)

lemma pull_velocity (f : Fun ι) (s : ℝ) (x : Space ι) :
    HasDerivAt (fun t => value x (Φ.pull f t))
      (-z * value x (Φ.pull (act (Smooth.chart ι) X f) s)) s := by
  have h := (diff f (Φ.map s x)).hasFDerivAt.comp_hasDerivAt s (Φ.velocity s x)
  apply h.congr_deriv
  rw [map_smul, action_value]
  rfl

lemma pull_mixed (f : Fun ι) (l : List ι) (s : ℝ) (x : Space ι) :
    HasDerivAt (fun t => value x (wordMap (Smooth.chart ι) l (Φ.pull f t)))
      (-z * value x (wordMap (Smooth.chart ι) l (Φ.pull (act (Smooth.chart ι) X f) s))) s := by
  let G := fun t => K ι (-z) * Φ.pull (act (Smooth.chart ι) X f) t
  have hg : ContDiff ℝ ∞ (joint G) :=
    contDiff_const.mul (Φ.pull_smooth (act (Smooth.chart ι) X f))
  have e := mixed_derivative (Φ.pull_smooth f) hg (Φ.pull_velocity f) l s x
  apply e.congr_deriv
  rw [show G s = _ from rfl]
  unfold G
  rw [word_mul (K_flat _), map_mul, value_K]

lemma taylor_value (z : ℝ) (X : Field ι) (n : ℕ) (l : List ι) (x : Space ι) (f : Fun ι) :
    value x (wordMap (Smooth.chart ι) l (taylor (Smooth.chart ι) (K ι z) n X f)) =
      approx z (fun k => value x (wordMap (Smooth.chart ι) l (op (Smooth.chart ι) X k f))) n 1 := by
  simp only [taylor, approx, map_sum, word_mul ((K_flat z).pow _), map_smul,
    map_mul, map_pow, value_K, one_mul, Rat.smul_def]

/-- The sole remainder input is a bound on one differentiated pullback
of the iterated operator, along the actual flow. -/
theorem taylor_bound (n : ℕ) (l : List ι) (x : Space ι) (f : Fun ι) (B : ℝ)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, |value x (wordMap (Smooth.chart ι) l
      (Φ.pull (op (Smooth.chart ι) X n f) s))| ≤ B) :
    |value x (wordMap (Smooth.chart ι) l
      (Φ.pull f 1 - taylor (Smooth.chart ι) (K ι z) n X f))| ≤ |z|^n * B := by
  let g := fun k s => value x (wordMap (Smooth.chart ι) l
    (Φ.pull (op (Smooth.chart ι) X k f) s))
  have hd (k : ℕ) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (g k) (-z * g (k+1) s) s := by
    unfold g; rw [op_succ]
    exact Φ.pull_mixed _ _ _ _
  have h := time_remainder g hd n hb 1 ⟨zero_le_one, le_rfl⟩
  rw [map_sub, map_sub, taylor_value]
  simpa only [g, op_zero, pull_start] using h

/-- Coordinate form, valid at every derivative order and every amplitude. -/
theorem coordinate_bound (n : ℕ) (l : List ι) (x : Space ι) (i : ι) (B : ℝ)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, |value x (wordMap (Smooth.chart ι) l
      (Φ.pull (op (Smooth.chart ι) X (n+1) (X i)) s))| ≤ B) :
    |value x (wordMap (Smooth.chart ι) l
      (Φ.pull ((Smooth.chart ι).coord i) 1 -
      ((Smooth.chart ι).coord i + K ι z * disp (Smooth.chart ι) (K ι z) n X i)))|
      ≤ |z|^(n+2) * B := by
  rw [← coordinate]
  apply Φ.taylor_bound
  rw [op_succ_right, act_coord]
  exact hb

end Flow
end HaefligerThurston.Evaluation
