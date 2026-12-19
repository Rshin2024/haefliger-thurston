import MotionCharts

/-! A commuting permutation has an honest quotient permutation and
its inverse is the quotient of the inverse. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

namespace Charts
variable (q : Charts I E F) {i : I} {g : Equiv.Perm E}

def commutes (q : Charts I E F) (i : I) (g : Equiv.Perm E) :=
  ∀ z t, g (z+q.axis i t) = g z + q.axis i t

variable {q}

lemma commutes.inverse (e : q.commutes i g) : q.commutes i g.symm := by
  intro x t
  apply g.injective
  rw [e,g.apply_symm_apply,g.apply_symm_apply]

lemma commutes.restrict (e : q.commutes i g) (x : E) :
    q.leave i (g (q.enter i (q.leave i x))) = q.leave i (g x) := by
  have d := congrArg (q.leave i) (e (q.enter i (q.leave i x)) (q.normal i x))
  rw [q.split,q.leaves] at d
  exact d.symm

def quotient (e : q.commutes i g) : Equiv.Perm F where
  toFun x := q.leave i (g (q.enter i x))
  invFun x := q.leave i (g.symm (q.enter i x))
  left_inv x := by
    change q.leave i (g.symm (q.enter i (q.leave i (g (q.enter i x))))) = x
    rw [e.inverse.restrict,Equiv.symm_apply_apply,q.recovers]
  right_inv x := by
    change q.leave i (g (q.enter i (q.leave i (g.symm (q.enter i x))))) = x
    rw [e.restrict,Equiv.apply_symm_apply,q.recovers]

variable (q)
def pre (i : I) : (ℝ × F) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ F).prod ((q.enter i).comp (proj F))

lemma pre_norm (i : I) : ‖q.pre i‖ ≤ q.C := by
  apply ContinuousLinearMap.opNorm_le_bound _ q.nn
  intro x
  change ‖(x.1,q.enter i x.2)‖≤_
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) q.ample))
    (((q.enter i).le_of_opNorm_le (q.enter_norm i) x.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le x) q.nn))

lemma moderate {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : I → X →L[ℝ] Y} (a : Weight I) (v : ∀ i, ‖L i‖ ≤ q.C) :
    Moderate a.val (fun i => ‖L i‖) :=
  ⟨fun _ => norm_nonneg _,(Assembly.Rates.Cost.constant _ _ q.nn).smaller v⟩

end Charts
end HaefligerThurston.Motion
