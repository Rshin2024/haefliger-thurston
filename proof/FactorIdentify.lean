import FactorPullback

/-!
# Agreement of concrete jets with Mathlib's iterated Fréchet derivative
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open scoped ContDiff

variable (I : Type*) [Fintype I] [DecidableEq I]

def arrayOp (r : ℕ) : (Space I [×r]→L[ℝ] Space I) →L[ℝ] Level I r :=
  {
    toFun B := WithLp.toLp 2 (fun u => B (axes u))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin r → I => Space I)).comp
      (continuous_pi fun t => continuous_eval_const (axes t))
  }

variable {I}

lemma components_eq {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    components I f r = arrayOp I r ∘ iteratedFDeriv ℝ r f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext x
    have hd := (hf.differentiable_iteratedFDeriv (m := r) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)) x).hasFDerivAt
    have hh := ((arrayOp I r).hasFDerivAt.comp x hd).fderiv
    rw [components, ih, Function.comp_apply, hh]
    apply PiLp.ext
    intro t
    change fderiv ℝ (iteratedFDeriv ℝ r f) x (axis I (t 0)) (axes (Fin.tail t)) =
      iteratedFDeriv ℝ (r+1) f x (axes t)
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma components_apply {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) {r : ℕ}
    (x : Space I) (t : Fin r → I) :
    components I f r x t = iteratedFDeriv ℝ r f x (axes t) := by
  rw [components_eq hf]
  rfl

lemma pullback_bound {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) {r : ℕ}
    (x : Space I) (A : Space I →L[ℝ] Space I) :
    ‖evalArray (iteratedFDeriv ℝ r f x) A‖ ≤ ‖A‖^r * ‖components I f r x‖ := by
  rw [components_eq hf]
  exact evalArray_bound (iteratedFDeriv ℝ r f x) A

end HaefligerThurston.Factor.Coordinates
