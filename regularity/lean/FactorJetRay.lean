import FactorJets
import FactorRay

/-!
# Iterating the weighted estimate on derivative jets
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open Ray

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}

def ray (h : sections D B) (k : ℕ) (x v : X) (t : ℝ) := h.val k (x+t • v)

def slope (h : sections D B) (k : ℕ) (x v : X) (t : ℝ) :=
  D k (h.val (k+1) (x+t • v)) v

lemma ray_deriv (h : sections D B) (k : ℕ) (x v : X) (t : ℝ) :
    HasDerivAt (ray h k x v) (slope h k x v t) t := by
  have hp : HasDerivAt (fun u : ℝ => x+u • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  exact (derivative h k _).comp_hasDerivAt t hp

lemma ray_cont (h : sections D B) (k : ℕ) (x v : X) : Continuous (ray h k x v) :=
  continuous_iff_continuousAt.mpr fun t => (ray_deriv h k x v t).continuousAt

lemma slope_cont (h : sections D B) (k : ℕ) (x v : X) : Continuous (slope h k x v) := by
  unfold slope
  fun_prop

lemma ray_end (h : sections D B) (k : ℕ) {x v : X} (he : x+v ∉ B) : ray h k x v 1 = 0 := by
  rw [ray, one_smul]
  exact supported h k _ he

lemma energy_slope (h : sections D B) (m k : ℕ) (x : X) {v : X} {R : ℝ} (hv : ‖v‖ ≤ R) :
    energy m (slope h k x v) ≤ (‖D k‖ * R)^2 * energy m (ray h (k+1) x v) := by
  apply energy_mono _ (slope_cont ..) (ray_cont ..)
  intro t
  change ‖D k (ray h (k+1) x v t) v‖ ≤ _
  apply ((D k _).le_opNorm _).trans
  rw [mul_right_comm ‖D k‖]
  exact mul_le_mul ((D k).le_opNorm _) hv (norm_nonneg _) (by positivity)

variable (D)

def rayCost (R : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 4 * (‖D k‖ * R)^2
  | m+1 => rayCost R k m * (4 * (‖D (k + (m+1))‖ * R)^2)

lemma rayCost_nn (R : ℝ) (k m : ℕ) : 0 ≤ rayCost D R k m := by
  induction m with
  | zero => rw [rayCost]; positivity
  | succ m ih => rw [rayCost]; positivity

variable {D}

theorem ray_bound (h : sections D B) (k m : ℕ) {x v : X} {R : ℝ}
    (hv : ‖v‖ ≤ R) (he : x+v ∉ B) :
    ‖h.val k x‖^2 ≤ rayCost D R k m * energy m (ray h (k+(m+1)) x v) := by
  induction m with
  | zero =>
    have h0 := initial (ray_deriv h k x v) (slope_cont ..) (ray_end h k he)
    have hx : ray h k x v 0 = h.val k x := by simp [ray]
    rw [hx] at h0
    rw [rayCost,mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left (energy_slope h 0 k x hv) (by norm_num))
  | succ m ih =>
    have h1 := weighted m (ray_deriv h (k+(m+1)) x v) (slope_cont ..)
      (ray_end h _ he)
    have h2 := energy_slope h (m+1) (k+(m+1)) x hv
    rw [rayCost, mul_assoc, mul_assoc 4]
    apply ih.trans
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
      (rayCost_nn ..)

end HaefligerThurston.Factor.Jets
